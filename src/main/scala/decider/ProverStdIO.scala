// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

package viper.silicon.decider

import java.io._
import java.nio.file.Path
import java.util.concurrent.TimeUnit
import com.typesafe.scalalogging.LazyLogging
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.common.config.Version
import viper.silicon.interfaces.decider._
import viper.silicon.reporting.{ExternalToolError, ProverInteractionFailed}
import viper.silicon.state.IdentifierFactory
import viper.silicon.state.terms._
import viper.silicon.verifier.Verifier
import viper.silicon.{Config, Map, toMap}
import viper.silver.reporter.{ConfigurationConfirmation, InternalWarningMessage, QuantifierInstantiationsMessage, Reporter}
import viper.silver.verifier.{Model, DefaultDependency => SilDefaultDependency}

import scala.collection.mutable

abstract class ProverStdIO(uniqueId: String,
                    termConverter: TermToSMTLib2Converter,
                    identifierFactory: IdentifierFactory,
                    reporter: Reporter)
    extends Prover
       with LazyLogging {

  /* protected */ var pushPopScopeDepth = 0
  protected var lastTimeout: Int = -1
  protected var logfileWriter: PrintWriter = _
  protected var prover: Process = _
  protected var proverShutdownHook: Thread = _
  protected var input: BufferedReader = _
  protected var output: PrintWriter = _
  protected var allDecls: Seq[Decl] = Seq()
  protected var allEmits: Seq[String] = Seq()
  protected var proverLabelId: Int = 0

  var proverPath: Path = _
  var lastReasonUnknown : String = _
  var lastModel : String = _

  def exeEnvironmentalVariable: String
  def dependencies: Seq[SilDefaultDependency]
  def startUpArgs: Seq[String]

  protected def setTimeout(timeout: Option[Int]): Unit
  protected def getProverPath: Path

  @inline
  private def readLineFromInput(): String = {
    val line = input.readLine()

    if (line == null) {
      throw ProverInteractionFailed(uniqueId, s"Interaction with prover yielded null. This might indicate that the prover crashed.")
    }

    line
  }

  def version(): Version = {
    val versionPattern = """\(?\s*:version\s+"(.*?)(?:\s*-.*?)?"\)?""".r
    var line = ""

    writeLine("(get-info :version)")

    line = readLineFromInput()
    comment(line)

    line match {
      case versionPattern(v) => Version(v)
      case _ => throw ProverInteractionFailed(uniqueId, s"Unexpected output of prover while getting version: $line")
    }
  }

  def start(): Unit = {
    start(Verifier.config.proverArgs)
  }

  def start(userArgsString: Option[String]): Unit = {
    // Calling `start()` multiple times in a row would leak memory and prover processes.
    if (proverShutdownHook != null) {
      throw new AssertionError("stop() should be called between any pair of start() calls")
    }
    pushPopScopeDepth = 0
    lastTimeout = -1
    logfileWriter = if (!Verifier.config.outputProverLog) null else viper.silver.utility.Common.PrintWriter(Verifier.config.proverLogFile(uniqueId).toFile)
    proverPath = getProverPath
    prover = createProverInstance(userArgsString)
    input = new BufferedReader(new InputStreamReader(prover.getInputStream))
    output = new PrintWriter(new BufferedWriter(new OutputStreamWriter(prover.getOutputStream)), true)
    // Register a shutdown hook to stop prover when the JVM gracefully terminates.
    // Note that if the JVM abruptly terminates (e.g. because of a SIGKILL)
    // this hook will not be executed and the prover process will be left running.
    proverShutdownHook = new Thread {
      override def run(): Unit = {
        if (prover.isAlive) {
          prover.destroyForcibly()
        }
      }
    }
    Runtime.getRuntime.addShutdownHook(proverShutdownHook)
  }

  protected def createProverInstance(userArgsString: Option[String]): Process = {
    // One can pass some options. This allows to check whether they have been received.
    val msg = s"Starting prover at location '$proverPath'"
    reporter report ConfigurationConfirmation(msg)
    logger debug msg

    val proverFile = proverPath.toFile

    if (!proverFile.isFile)
      throw ExternalToolError("Prover", s"Cannot run prover at location '$proverFile': not a file.")

    if (!proverFile.canExecute)
      throw ExternalToolError("Prover", s"Cannot run prover at location '$proverFile': file is not executable.")

    val userProvidedArgs: Array[String] = userArgsString match {
      case None =>
        Array()

      case Some(args) =>
        // One can pass some options. This allows to check whether they have been received.
        val msg = s"Additional command-line arguments are $args"
        reporter report ConfigurationConfirmation(msg)
        logger debug msg
        args.split(' ').map(_.trim)
    }

    val builder = new ProcessBuilder(proverPath.toFile.getPath +: startUpArgs ++: userProvidedArgs :_*)
    builder.redirectErrorStream(true)

    builder.start()
  }

  private var _axiomEpoch: Long = 0L
  override def axiomEpoch: Long = _axiomEpoch

  protected var _lastCheckResult: Result = Unknown
  override def lastCheckResult: Result = _lastCheckResult

  protected var _lastCheckTimedOut: Boolean = false
  override def lastCheckTimedOut: Boolean = _lastCheckTimedOut

  private var _onSatCallback: () => Unit = null
  override def setOnSatCallback(cb: () => Unit): Unit = { _onSatCallback = cb }

  private var _onAxiomListener: Term => Unit = null
  override def setOnAxiomListener(cb: Term => Unit): Unit = { _onAxiomListener = cb }

  override def getValuesRaw(smtTerms: Seq[String]): Option[String] = {
    if (smtTerms.isEmpty) return None
    val t0 = System.nanoTime()
    try {
      val cmd = smtTerms.mkString("(get-value (", " ", "))")
      writeLine(cmd)
      writeLine("(echo \"__VIPER_GV_END__\")")
      val sb = new java.lang.StringBuilder(256)
      var isError = false
      var linesRead = 0
      var done = false
      while (!done && linesRead < 1024) {
        val line = readLineFromInput()
        linesRead += 1
        val tr = line.trim
        if (tr == "__VIPER_GV_END__" || tr == "\"__VIPER_GV_END__\"") {
          done = true
        } else {
          if (tr.startsWith("(error") || tr.startsWith("unsupported") || tr.startsWith("Could not evaluate")) {
            isError = true
          } else {
            sb.append(line).append(' ')
          }
        }
      }
      SolverOptStats.proverIoNs.addAndGet(System.nanoTime() - t0)
      if (!isError && done && sb.length() > 0) Some(sb.toString) else None
    } catch {
      case _: Throwable =>
        SolverOptStats.proverIoNs.addAndGet(System.nanoTime() - t0)
        None
    }
  }

  override def assumeAxioms(terms: InsertionOrderedSet[Term], description: String): Unit = {
    _axiomEpoch += 1L
    if (_onAxiomListener != null) terms.foreach(_onAxiomListener)
    super.assumeAxioms(terms, description)
  }

  def reset(): Unit = {
    _axiomEpoch += 1L
    val t0 = System.nanoTime()
    stop()
    start()
    SolverOptStats.proverResetNs.addAndGet(System.nanoTime() - t0)
  }

  /* The statement input.close() does not always terminate (e.g. if there is data left to be read).
   * It therefore makes sense to first kill the prover process because then the channel is closed from
   * the other side first, resulting in the close() method to terminate.
   */
  def stop(): Unit = {
    this.synchronized {
      if (logfileWriter != null) {
        logfileWriter.flush()
      }
      if (output != null) {
        output.flush()
      }
      if (prover != null) {
        prover.destroyForcibly()
        prover.waitFor(10, TimeUnit.SECONDS) /* Makes the current thread wait until the process has been shut down */
      }

      if (logfileWriter != null) {
        logfileWriter.close()
      }
      if (input != null) {
        input.close()
      }
      if (output != null) {
        output.close()
      }

      if (proverShutdownHook != null) {
        // Deregister the shutdown hook, otherwise the prover process that has been stopped cannot be garbage collected.
        // Explanation: https://blog.creekorful.org/2020/03/classloader-and-memory-leaks/
        // Bug report: https://github.com/viperproject/silicon/issues/579
        Runtime.getRuntime.removeShutdownHook(proverShutdownHook)
        proverShutdownHook = null
      }
      allDecls = Seq()
      allEmits = Seq()
      preambleAssumptions = Seq()
    }
  }

  def push(n: Int = 1, timeout: Option[Int] = None): Unit = {
    val t0 = System.nanoTime()
    setTimeout(timeout)
    pushPopScopeDepth += n
    val cmd = (if (n == 1) "(push)" else "(push " + n + ")") + " ; " + pushPopScopeDepth
    writeLine(cmd)
    readSuccess()
    SolverOptStats.proverIoNs.addAndGet(System.nanoTime() - t0)
  }

  def pop(n: Int = 1): Unit = {
    val t0 = System.nanoTime()
    val cmd = (if (n == 1) "(pop)" else "(pop " + n + ")") + " ; " + pushPopScopeDepth
    pushPopScopeDepth -= n
    writeLine(cmd)
    readSuccess()
    SolverOptStats.proverIoNs.addAndGet(System.nanoTime() - t0)
  }

  def emit(content: String): Unit = {
    val t0 = System.nanoTime()
    if (content.contains("(assert")) {
      _axiomEpoch += 1L
    }
    if (debugMode) {
      allEmits :+= content
    }
    writeLine(content)
    readSuccess()
    SolverOptStats.proverIoNs.addAndGet(System.nanoTime() - t0)
  }

  def getAllEmits() : Seq[String] = allEmits

  override def setOption(name: String, value: String): String = {
    writeLine(s"(get-option :${name})")
    val oldVal = readLine()
    if (oldVal == "unsupported")
      throw ProverInteractionFailed(uniqueId, s"Prover does not support option $name")
    emit(s"(set-option :$name $value)")
    oldVal
  }

//  private val quantificationLogger = bookkeeper.logfiles("quantification-problems")

  def assume(term: Term): Unit = {
    if (pushPopScopeDepth == 0 && _onAxiomListener != null) _onAxiomListener(term)
    assumeInternal(termConverter.convert(term), None)
  }

  def nextProverLabel(): String = {
    val label = "prover_" + proverLabelId
    proverLabelId += 1
    label
  }

  protected def assumeInternal(term: String, label: Option[String]): Unit = {
//    bookkeeper.assumptionCounter += 1

    writeAssert(term, label.orElse(Option.when(Verifier.config.enableUnsatCores())(nextProverLabel())))
  }

  private def writeAssert(term: String, name: Option[String]): Unit = {
    val t0 = System.nanoTime()
    name match {
      case Some(n) => writeLine("(assert (! " + term + " :named " + n + "))")
      case None => writeLine("(assert " + term + ")")
    }

    readSuccess()
    SolverOptStats.proverIoNs.addAndGet(System.nanoTime() - t0)
  }

  def assert(goal: Term, timeout: Option[Int] = None): Boolean =
    assertInternal(termConverter.convert(goal), timeout, None)

  protected def assertInternal(goal: String, timeout: Option[Int], label: Option[String]): Boolean = {
//    bookkeeper.assertionCounter += 1

    val (result, duration) = Verifier.config.assertionMode() match {
      case Config.AssertionMode.SoftConstraints => assertUsingSoftConstraints(goal, timeout)
      case Config.AssertionMode.PushPop => assertUsingPushPop(goal, timeout, label)
    }

    comment(s"${viper.silver.reporter.format.formatMillisReadably(duration)}")
    comment("(get-info :all-statistics)")

    result
  }

  protected def assertUsingPushPop(goal: String, timeout: Option[Int], label: Option[String]): (Boolean, Long) = {
    push()
    setTimeout(timeout)

    writeAssert("(not " + goal + ")", label.orElse(Option.when(Verifier.config.enableUnsatCores())(nextProverLabel())))

    val startNs = System.nanoTime()
    val startTime = System.currentTimeMillis()
    writeLine("(check-sat)")
    val result = readUnsat()
    val endTime = System.currentTimeMillis()
    val elapsedMs = endTime - startTime
    _lastCheckTimedOut = _lastCheckResult == Unknown && timeout.exists(tMs => tMs > 0 && elapsedMs >= math.max(1, tMs / 2))
    SolverOptStats.recordSmtAssert(System.nanoTime() - startNs)

    if (!result) {
      if ((_lastCheckResult == Sat || (!SolverOpt.noUnknownReuse && _lastCheckResult == Unknown && !_lastCheckTimedOut)) && _onSatCallback != null) {
        _onSatCallback()
      }
      retrieveAndSaveModel()
      retrieveReasonUnknown()
    } else {
      onUnsat()
    }

    pop()

    (result, elapsedMs)
  }

  /**
   * Invoked right after the prover reported unsat for an assertion checked via push/pop or for a check.
   */
  protected def onUnsat(): Unit = {
    if (Verifier.config.enableUnsatCores()) {
      writeLine("(get-unsat-core)")
      readLine()
    }
  }

  def saturate(data: Option[Config.ProverStateSaturationTimeout]): Unit = {
    data match {
      case Some(Config.ProverStateSaturationTimeout(timeout, comment)) => saturate(timeout, comment)
      case None => /* Don't do anything */
    }
  }

  def saturate(timeout: Int, comment: String): Unit = {
    this.comment(s"State saturation: $comment")
    setTimeout(Some(timeout))
    val startNs = System.nanoTime()
    writeLine("(check-sat)")
    readLine()
    SolverOptStats.recordSmtSaturate(System.nanoTime() - startNs)
  }

  protected def retrieveAndSaveModel(): Unit = {
    if (Verifier.config.counterexample.toOption.isDefined) {
      writeLine("(get-model)")

      var model = readModel("\n").trim()
      if (model.startsWith("\"")) {
        model = model.replaceAll("\"", "")
      }
      lastModel = model
    }
  }

  protected def retrieveReasonUnknown(): Unit = {
    if (Verifier.config.reportReasonUnknown()) {
      writeLine("(get-info :reason-unknown)")
      var result = readLine()
      if (result.startsWith("(:reason-unknown \""))
        result = result.substring(18, result.length - 2)
      lastReasonUnknown = result
    }
  }

  override def hasModel(): Boolean = {
    lastModel != null
  }

  override def isModelValid(): Boolean = {
    lastModel != null && !lastModel.contains("model is not available")
  }

  protected def softConstraintCheckCmd(guardApp: Term): String = s"(check-sat $guardApp)"

  protected def assertUsingSoftConstraints(goal: String, timeout: Option[Int]): (Boolean, Long) = {
    setTimeout(timeout)

    val guard = fresh("grd", Nil, sorts.Bool)
    val guardApp = App(guard, Nil)

    writeLine(s"(assert (=> $guardApp (not $goal)))")
    readSuccess()

    val startNs = System.nanoTime()
    val startTime = System.currentTimeMillis()
    writeLine(softConstraintCheckCmd(guardApp))
    val result = readUnsat()
    val endTime = System.currentTimeMillis()
    SolverOptStats.recordSmtAssert(System.nanoTime() - startNs)

    if (!result) {
      retrieveAndSaveModel()
    }

    (result, endTime - startTime)
  }

  def check(timeout: Option[Int] = None): Result = {
    setTimeout(timeout)

    val startNs = System.nanoTime()
    val startTime = System.currentTimeMillis()
    writeLine("(check-sat)")

    val result = readLine() match {
      case "sat" => _lastCheckResult = Sat; SolverOptStats.smtSatCalls.incrementAndGet(); Sat
      case "unsat" => _lastCheckResult = Unsat; Unsat
      case "unknown" => _lastCheckResult = Unknown; SolverOptStats.smtUnknownCalls.incrementAndGet(); Unknown
    }
    val elapsedMs = System.currentTimeMillis() - startTime
    _lastCheckTimedOut = result == Unknown && timeout.exists(tMs => tMs > 0 && elapsedMs >= math.max(1, tMs / 2))
    SolverOptStats.recordSmtSmoke(System.nanoTime() - startNs)

    if ((result == Sat || (!SolverOpt.noUnknownReuse && result == Unknown && !_lastCheckTimedOut)) && _onSatCallback != null) {
      _onSatCallback()
    }

    if (result == Unsat)
      onUnsat()

    result
  }

  def statistics(): Map[String, String] = {
    var repeat = true
    var line = ""
    var stats = scala.collection.immutable.SortedMap[String, String]()
    val entryPattern = """\(?\s*:([A-za-z\-]+)\s+((?:\d+\.)?\d+)\)?""".r

    writeLine("(get-info :all-statistics)")

    do {
      line = readLineFromInput()
      comment(line)

      /* Check that the first line starts with "(:". */
      if (line.isEmpty && !line.startsWith("(:"))
        throw ProverInteractionFailed(uniqueId, s"Unexpected output of prover while reading statistics: $line")

      line match {
        case entryPattern(entryName, entryNumber) =>
          stats = stats + (entryName -> entryNumber)
        case _ =>
      }

      repeat = !line.endsWith(")")
    } while (repeat)

    toMap(stats)
  }

  def comment(str: => String): Unit = {
    if (logfileWriter != null) {
      val sanitisedStr =
        str.replaceAll("\r", "")
           .replaceAll("\n", "\n; ")

      logToFile("; " + sanitisedStr)
    }
  }

  def fresh(name: String, argSorts: Seq[Sort], resultSort: Sort): Fun = {
    val id = identifierFactory.fresh(name)
    val fun = Fun(id, argSorts, resultSort)
    val decl = FunctionDecl(fun)

    emit(termConverter.convert(decl))

    fun
  }

  def declare(decl: Decl): Unit = {
    val str = termConverter.convert(decl)
    if (debugMode)
      allDecls = allDecls :+ decl
    emit(str)
  }

//  def resetAssertionCounter() { bookkeeper.assertionCounter = 0 }
//  def resetAssumptionCounter() { bookkeeper.assumptionCounter = 0 }

//  def resetCounters() {
//    resetAssertionCounter()
//    resetAssumptionCounter()
//  }

  /* TODO: Handle multi-line output, e.g. multiple error messages. */

  protected def readSuccess(): Unit = {
    val answer = readLine()

    if (answer != "success")
      throw ProverInteractionFailed(uniqueId, s"Unexpected output of prover. Expected 'success' but found: $answer")
  }

  protected def readUnsat(): Boolean = readLine() match {
    case "unsat" => _lastCheckResult = Unsat; true
    case "sat" => _lastCheckResult = Sat; SolverOptStats.smtSatCalls.incrementAndGet(); false
    case "unknown" => _lastCheckResult = Unknown; SolverOptStats.smtUnknownCalls.incrementAndGet(); false

    case result =>
      throw ProverInteractionFailed(uniqueId, s"Unexpected output of prover while trying to refute an assertion: $result")
  }

  protected def readModel(separator: String): String = {
    try {
      var endFound = false
      val result = new mutable.StringBuilder
      var firstTime = true
      while (!endFound) {
        val nextLine = readLineFromInput()
        if (nextLine.trim().endsWith("\"") || (firstTime && !nextLine.startsWith("\""))) {
          endFound = true
        }
        result.append(separator).append(nextLine)
        firstTime = false
      }
      result.result()
    } catch {
      case e: Exception =>
        println("Error reading model: " + e)
        ""
    }
  }

  protected def readLine(): String = {
    var repeat = true
    var result = ""

    while (repeat) {
      result = readLineFromInput()
      if (result.toLowerCase != "success") comment(result)

      val warning = result.startsWith("WARNING")
      if (warning) {
        val msg = s"Prover warning: $result"
        reporter report InternalWarningMessage(msg)
        logger warn msg
      }

      // When `smt.qi.profile` is `true`, Z3 periodically reports the quantifier instantiations using the format
      // `[quantifier_instances] "<quantifier_id>" : <instances> : <maximum generation> : <maximum cost>`.
      // See: https://github.com/Z3Prover/z3/issues/4522
      val qiProfile = result.startsWith("[quantifier_instances]")
      if (qiProfile) {
        val qi_info = result.stripPrefix("[quantifier_instances]").split(":").map(_.trim)
        if (qi_info.length != 4) {
          val msg = s"Invalid quantifier instances line from prover: $result"
          reporter report InternalWarningMessage(msg)
          logger warn msg
        } else {
          reporter report QuantifierInstantiationsMessage(qi_info(0), qi_info(1).toInt, qi_info(2).toInt, qi_info(3).toInt)
          logger info result
        }
      }

      repeat = warning || qiProfile
    }

    result
  }

  protected def logToFile(str: String): Unit = {
    if (logfileWriter != null) {
      logfileWriter.println(str)
    }
  }

  protected def writeLine(out: String): Unit = {
    logToFile(out)
    output.println(out)
  }

  override def getModel(): Model = Model(lastModel)

  override def getReasonUnknown(): String = lastReasonUnknown

  override def clearLastAssert(): Unit = {
    lastReasonUnknown = null
    lastModel = null
  }

  def getAllDecls(): Seq[Decl] = allDecls
}
