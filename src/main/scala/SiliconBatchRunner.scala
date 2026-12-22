// Warm-JVM batch runner for Viper / Silicon (eliminates cold-JVM startup tax
// and reports separate parse_ms, engine_ms, prover_io_ms, smt_ms, total_ms per file).
package viper.silicon

import java.io.{BufferedWriter, FileWriter}
import java.nio.file.{Files, Paths}
import scala.collection.mutable
import viper.silicon.decider.{QueryProfiler, SolverOpt, SolverOptStats}
import viper.silicon.state.terms.FlyweightPoolRegistry
import viper.silver.reporter.NoopReporter
import viper.silver.verifier.{
  Failure => SilFailure,
  Success => SilSuccess,
  TimeoutOccurred => SilTimeoutOccurred
}

object SiliconBatchRunner {

  private final case class FileEntry(group: String, name: String, path: String)

  private def esc(s: String): String =
    s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", " ").replace("\r", " ")

  private def createAndStartSilicon(
    prover: String,
    solverExe: String,
    assertionMode: String,
    timeoutSec: Int
  ): Silicon = {
    val args = mutable.ArrayBuffer[String](
      "--numberOfParallelVerifiers", "1",
      "--assertionMode", assertionMode,
      "--timeout", timeoutSec.toString
    )
    prover.toLowerCase match {
      case "z3" =>
        args ++= Seq("--prover", "Z3", "--z3Exe", solverExe)
      case "cvc5" =>
        args ++= Seq("--prover", "cvc5", "--cvc5Exe", solverExe)
      case other =>
        throw new IllegalArgumentException(s"Unsupported prover: $other")
    }
    args += Silicon.dummyInputFilename

    val silicon = new Silicon(NoopReporter, Nil)
    silicon.parseCommandLine(args.toSeq)
    silicon.start()
    silicon
  }

  private def runSingle(
    silicon: Silicon,
    entry: FileEntry
  ): (String, Int, Double, Double, Double, Double, Double, Double, Boolean, String) = {
    SolverOptStats.resetAll()
    FlyweightPoolRegistry.clearAll()

    val fe = new SiliconFrontend(NoopReporter)
    fe.setVerifier(silicon)
    fe.init(silicon)

    var status = "CRASH"
    var errs = -1
    var needRestart = false
    var errMsg = ""

    val t0 = System.nanoTime()
    var t1 = t0
    var t2 = t0

    try {
      fe.reset(Paths.get(entry.path))
      fe.runTo(fe.ConsistencyCheck)
      t1 = System.nanoTime()

      if (fe.errors.nonEmpty) {
        t2 = t1
        status = "PARSE_ERR"
        errs = fe.errors.length
        errMsg = fe.errors.headOption.map(_.readableMessage).getOrElse("")
      } else {
        fe.runOnly(fe.Verification)
        fe.finish()
        t2 = System.nanoTime()

        val res = fe.result
        res match {
          case SilSuccess =>
            status = "PASS"
            errs = 0
          case SilFailure(errors) =>
            val isTimeout = errors.exists(_.isInstanceOf[SilTimeoutOccurred])
            if (isTimeout) {
              status = "TIMEOUT"
              errs = -1
              needRestart = true
            } else {
              status = "FAIL"
              errs = errors.length
            }
        }
      }
    } catch {
      case e: Throwable =>
        t2 = System.nanoTime()
        if (t1 == t0) t1 = t2
        status = "CRASH"
        errs = -1
        needRestart = true
        errMsg = s"${e.getClass.getSimpleName}: ${Option(e.getMessage).getOrElse("")}"
    }

    val parseMs = (t1 - t0).toDouble / 1e6
    val verifMs = (t2 - t1).toDouble / 1e6
    val totalMs = (t2 - t0).toDouble / 1e6
    val smtMs = SolverOptStats.smtTimeNs.get().toDouble / 1e6
    val proverIoMs = SolverOptStats.proverIoNs.get().toDouble / 1e6
    val proverResetMs = SolverOptStats.proverResetNs.get().toDouble / 1e6

    (status, errs, parseMs, verifMs, smtMs, proverIoMs, proverResetMs, totalMs, needRestart, errMsg)
  }

  def main(args: Array[String]): Unit = {
    var prover = "Z3"
    var z3Exe = ""
    var cvc5Exe = ""
    var assertionMode = "pp"
    var timeoutSec = 20
    var warmupCount = 2
    var filesPath = ""
    var outPath = ""

    var i = 0
    while (i < args.length) {
      args(i) match {
        case "--prover" => prover = args(i + 1); i += 2
        case "--z3Exe" => z3Exe = args(i + 1); i += 2
        case "--cvc5Exe" => cvc5Exe = args(i + 1); i += 2
        case "--assertionMode" => assertionMode = args(i + 1); i += 2
        case "--timeout" => timeoutSec = args(i + 1).toInt; i += 2
        case "--warmup" => warmupCount = args(i + 1).toInt; i += 2
        case "--files" => filesPath = args(i + 1); i += 2
        case "--out" => outPath = args(i + 1); i += 2
        case other =>
          System.err.println(s"Unknown argument: $other")
          sys.exit(2)
      }
    }

    val solverExe = if (prover.equalsIgnoreCase("z3")) z3Exe else cvc5Exe
    require(solverExe.nonEmpty, s"Missing solver exe for prover $prover")
    require(filesPath.nonEmpty, "Missing --files")
    require(outPath.nonEmpty, "Missing --out")

    val lines = Files.readAllLines(Paths.get(filesPath))
    val entries = mutable.ArrayBuffer[FileEntry]()
    val it = lines.iterator()
    while (it.hasNext) {
      val line = it.next().trim
      if (line.nonEmpty && !line.startsWith("#")) {
        val parts = line.split("\t")
        if (parts.length >= 3) {
          entries += FileEntry(parts(0), parts(1), parts(2))
        } else {
          val p = Paths.get(line)
          entries += FileEntry("all", p.getFileName.toString, line)
        }
      }
    }

    var silicon = createAndStartSilicon(prover, solverExe, assertionMode, timeoutSec)
    val bw = new BufferedWriter(new FileWriter(outPath))

    try {
      // Warmup JIT inside the same JVM using the smallest files by byte size so warmup is fast
      val nWarm = math.min(warmupCount, entries.length)
      val warmEntries = entries.sortBy { e =>
        try Files.size(Paths.get(e.path)) catch { case _: Throwable => Long.MaxValue }
      }.take(nWarm)
      var w = 0
      while (w < warmEntries.length) {
        val (_, _, _, _, _, _, _, _, needRestart, _) = runSingle(silicon, warmEntries(w))
        if (needRestart) {
          try silicon.stop() catch { case _: Throwable => () }
          silicon = createAndStartSilicon(prover, solverExe, assertionMode, timeoutSec)
        }
        w += 1
      }

      if (SolverOpt.profileQueries) {
        QueryProfiler.reset()
      }

      // Measured batch run
      var idx = 0
      while (idx < entries.length) {
        val entry = entries(idx)
        val (status, errs, parseMs, verifMs, smtMs, proverIoMs, proverResetMs, totalMs, needRestart, errMsg) =
          runSingle(silicon, entry)

        val engineMs = math.max(0.0, verifMs - smtMs)
        val pureEngineMs = math.max(0.0, verifMs - smtMs - proverIoMs - proverResetMs)

        val rec =
          s"""{"group":"${esc(entry.group)}","name":"${esc(entry.name)}","path":"${esc(entry.path)}",""" +
          s""""solver":"${prover.toLowerCase}","assertion_mode":"$assertionMode",""" +
          s""""status":"$status","verification_errors":$errs,""" +
          s""""parse_ms":${f"$parseMs%.3f"},"verif_ms":${f"$verifMs%.3f"},"smt_ms":${f"$smtMs%.3f"},""" +
          s""""prover_io_ms":${f"$proverIoMs%.3f"},"prover_reset_ms":${f"$proverResetMs%.3f"},""" +
          s""""engine_ms":${f"$engineMs%.3f"},"pure_engine_ms":${f"$pureEngineMs%.3f"},"total_ms":${f"$totalMs%.3f"},""" +
          s""""check_calls":${SolverOptStats.checkCalls.get()},"assert_calls":${SolverOptStats.assertCalls.get()},""" +
          s""""prover_check_calls":${SolverOptStats.proverCheckCalls.get()},"smoke_checks":${SolverOptStats.smokeChecks.get()},""" +
          s""""known_true_hits":${SolverOptStats.knownTrueHits.get()},"analysis_hits":${SolverOptStats.analysisHits.get()},""" +
          s""""interval_hits":${SolverOptStats.intervalHits.get()},"eq_hits":${SolverOptStats.eqHits.get()},""" +
          s""""perm_hits":${SolverOptStats.permHits.get()},"coi_hits":${SolverOptStats.coiHits.get()},""" +
          s""""coi_monotone_exact_sat_hits":${SolverOptStats.coiMonotoneExactSatHits.get()},"coi_monotone_unknown_hits":${SolverOptStats.coiMonotoneUnknownHits.get()},""" +
          s""""cex_hits":${SolverOptStats.cexHits.get()},"cex_exact_sat_hits":${SolverOptStats.cexExactSatHits.get()},"cex_unknown_derived_hits":${SolverOptStats.cexUnknownDerivedHits.get()},""" +
          s""""cache_hits":${SolverOptStats.cacheHits.get()},"cache_exact_hits":${SolverOptStats.cacheExactHits.get()},""" +
          s""""cache_alpha_hits":${SolverOptStats.cacheAlphaHits.get()},"cache_scope_hits":${SolverOptStats.cacheScopeHits.get()},""" +
          s""""cache_sat_hits":${SolverOptStats.cacheSatHits.get()},"cache_unsat_hits":${SolverOptStats.cacheUnsatHits.get()},"cache_unknown_hits":${SolverOptStats.cacheUnknownHits.get()},""" +
          s""""cache_misses":${SolverOptStats.cacheMisses.get()},""" +
          s""""smt_calls":${SolverOptStats.smtCalls.get()},"smt_assert_calls":${SolverOptStats.smtAssertCalls.get()},""" +
          s""""smt_smoke_calls":${SolverOptStats.smtSmokeCalls.get()},"smt_saturate_calls":${SolverOptStats.smtSaturateCalls.get()},""" +
          s""""smt_sat_calls":${SolverOptStats.smtSatCalls.get()},"smt_unknown_calls":${SolverOptStats.smtUnknownCalls.get()},""" +
          s""""simp_rewrites":${SolverOptStats.simpRewrites.get()},"canon_swaps":${SolverOptStats.canonSwaps.get()},""" +
          s""""seq_rewrites":${SolverOptStats.seqRewrites.get()}""" +
          (if (errMsg.nonEmpty) s""","error":"${esc(errMsg)}"""" else "") +
          "}\n"

        bw.write(rec)
        bw.flush()

        if (needRestart) {
          try silicon.stop() catch { case _: Throwable => () }
          silicon = createAndStartSilicon(prover, solverExe, assertionMode, timeoutSec)
        }
        idx += 1
      }

      if (SolverOpt.profileQueries) {
        SolverOpt.profileFile.foreach(QueryProfiler.dumpToFile)
      }
    } finally {
      try bw.close() catch { case _: Throwable => () }
      try silicon.stop() catch { case _: Throwable => () }
    }
  }
}
