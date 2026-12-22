// Solver-layer instrumentation and trigger-safe optimisations (Phase 2C)
package viper.silicon.decider

import java.io.{BufferedWriter, FileWriter}
import java.util.concurrent.atomic.AtomicLong
import scala.collection.immutable
import scala.collection.mutable
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.state.terms._
import viper.silver.utility.Common.Rational

object SolverOpt {
  private def envBool(name: String): Boolean = {
    val v = sys.env.get(name)
    v.exists(s => s == "1" || s.equalsIgnoreCase("true"))
  }

  val rawTerms: Boolean = envBool("VIPER_OPT_RAW_TERMS")
  val flyweight: Boolean = envBool("VIPER_OPT_FLYWEIGHT")
  val simp: Boolean = envBool("VIPER_OPT_SIMP")
  val canon: Boolean = envBool("VIPER_OPT_CANON")
  val seqGuarded: Boolean = envBool("VIPER_OPT_SEQ_GUARDED")
  val seqUnguarded: Boolean = envBool("VIPER_OPT_SEQ_UNGUARDED")
  @inline def seqAny: Boolean = seqGuarded || seqUnguarded
  val interval: Boolean = envBool("VIPER_OPT_INTERVAL")
  val eq: Boolean = envBool("VIPER_OPT_EQ")
  val perm: Boolean = envBool("VIPER_OPT_PERM")
  val groundCoi: Boolean = envBool("VIPER_OPT_GROUND_COI")
  val cex: Boolean = envBool("VIPER_OPT_CEX")
  val alphaCache: Boolean = envBool("VIPER_OPT_ALPHA_CACHE")
  val cache: Boolean = envBool("VIPER_OPT_CACHE")
  @inline def anyCache: Boolean = cache || alphaCache
  val noUnknownReuse: Boolean = envBool("VIPER_OPT_NO_UNKNOWN_REUSE")
  val statsFile: Option[String] = sys.env.get("VIPER_STATS_FILE").filter(_.nonEmpty)
  val profileQueries: Boolean = envBool("VIPER_PROFILE_QUERIES")
  val profileFile: Option[String] = sys.env.get("VIPER_PROFILE_FILE").filter(_.nonEmpty)

  private val quantifierDepth = new ThreadLocal[Int] {
    override def initialValue(): Int = 0
  }

  @inline def inQuantifier: Boolean = quantifierDepth.get() > 0

  @inline def withQuantifierScope[A](body: => A): A = {
    val d = quantifierDepth.get()
    quantifierDepth.set(d + 1)
    try body
    finally quantifierDepth.set(d)
  }
}

object SolverOptStats {
  val checkCalls = new AtomicLong(0L)
  val assertCalls = new AtomicLong(0L)
  val proverCheckCalls = new AtomicLong(0L)
  val smokeChecks = new AtomicLong(0L)

  val knownTrueHits = new AtomicLong(0L)
  val analysisHits = new AtomicLong(0L)
  val intervalHits = new AtomicLong(0L)
  val eqHits = new AtomicLong(0L)
  val permHits = new AtomicLong(0L)
  val coiHits = new AtomicLong(0L)
  val coiMonotoneExactSatHits = new AtomicLong(0L)
  val coiMonotoneUnknownHits = new AtomicLong(0L)
  val cexHits = new AtomicLong(0L)
  val cexExactSatHits = new AtomicLong(0L)
  val cexUnknownDerivedHits = new AtomicLong(0L)
  val cacheHits = new AtomicLong(0L)
  val cacheExactHits = new AtomicLong(0L)
  val cacheAlphaHits = new AtomicLong(0L)
  val cacheScopeHits = new AtomicLong(0L)
  val cacheSatHits = new AtomicLong(0L)
  val cacheUnsatHits = new AtomicLong(0L)
  val cacheUnknownHits = new AtomicLong(0L)
  val cacheMisses = new AtomicLong(0L)

  val smtCalls = new AtomicLong(0L)
  val smtAssertCalls = new AtomicLong(0L)
  val smtSmokeCalls = new AtomicLong(0L)
  val smtSaturateCalls = new AtomicLong(0L)
  val smtSatCalls = new AtomicLong(0L)
  val smtUnknownCalls = new AtomicLong(0L)
  val smtTimeNs = new AtomicLong(0L)
  val proverIoNs = new AtomicLong(0L)
  val proverResetNs = new AtomicLong(0L)

  val simpRewrites = new AtomicLong(0L)
  val canonSwaps = new AtomicLong(0L)
  val seqRewrites = new AtomicLong(0L)

  @volatile var lastElapsedMs: Long = 0L
  @volatile var lastErrors: Int = -1

  def resetAll(): Unit = {
    checkCalls.set(0L)
    assertCalls.set(0L)
    proverCheckCalls.set(0L)
    smokeChecks.set(0L)
    knownTrueHits.set(0L)
    analysisHits.set(0L)
    intervalHits.set(0L)
    eqHits.set(0L)
    permHits.set(0L)
    coiHits.set(0L)
    coiMonotoneExactSatHits.set(0L)
    coiMonotoneUnknownHits.set(0L)
    cexHits.set(0L)
    cexExactSatHits.set(0L)
    cexUnknownDerivedHits.set(0L)
    cacheHits.set(0L)
    cacheExactHits.set(0L)
    cacheAlphaHits.set(0L)
    cacheScopeHits.set(0L)
    cacheSatHits.set(0L)
    cacheUnsatHits.set(0L)
    cacheUnknownHits.set(0L)
    cacheMisses.set(0L)
    smtCalls.set(0L)
    smtAssertCalls.set(0L)
    smtSmokeCalls.set(0L)
    smtSaturateCalls.set(0L)
    smtSatCalls.set(0L)
    smtUnknownCalls.set(0L)
    smtTimeNs.set(0L)
    proverIoNs.set(0L)
    proverResetNs.set(0L)
    simpRewrites.set(0L)
    canonSwaps.set(0L)
    seqRewrites.set(0L)
    lastElapsedMs = 0L
    lastErrors = -1
  }

  def recordSmtAssert(elapsedNs: Long): Unit = {
    smtCalls.incrementAndGet()
    smtAssertCalls.incrementAndGet()
    smtTimeNs.addAndGet(elapsedNs)
  }

  def recordSmtSmoke(elapsedNs: Long): Unit = {
    smtCalls.incrementAndGet()
    smtSmokeCalls.incrementAndGet()
    smtTimeNs.addAndGet(elapsedNs)
  }

  def recordSmtSaturate(elapsedNs: Long): Unit = {
    smtSaturateCalls.incrementAndGet()
    smtTimeNs.addAndGet(elapsedNs)
  }

  def dumpIfRequested(totalTimeMs: Long, errors: Int): Unit = {
    SolverOpt.statsFile.foreach { path =>
      val smtTimeS = smtTimeNs.get().toDouble / 1e9
      val totalTimeS = totalTimeMs.toDouble / 1000.0
      val json =
        s"""{
           |  "check_calls": ${checkCalls.get()},
           |  "assert_calls": ${assertCalls.get()},
           |  "prover_check_calls": ${proverCheckCalls.get()},
           |  "smoke_checks": ${smokeChecks.get()},
           |  "known_true_hits": ${knownTrueHits.get()},
           |  "analysis_hits": ${analysisHits.get()},
           |  "interval_hits": ${intervalHits.get()},
           |  "eq_hits": ${eqHits.get()},
           |  "perm_hits": ${permHits.get()},
           |  "coi_hits": ${coiHits.get()},
           |  "coi_monotone_exact_sat_hits": ${coiMonotoneExactSatHits.get()},
           |  "coi_monotone_unknown_hits": ${coiMonotoneUnknownHits.get()},
           |  "cex_hits": ${cexHits.get()},
           |  "cex_exact_sat_hits": ${cexExactSatHits.get()},
           |  "cex_unknown_derived_hits": ${cexUnknownDerivedHits.get()},
           |  "cache_hits": ${cacheHits.get()},
           |  "cache_exact_hits": ${cacheExactHits.get()},
           |  "cache_alpha_hits": ${cacheAlphaHits.get()},
           |  "cache_scope_hits": ${cacheScopeHits.get()},
           |  "cache_sat_hits": ${cacheSatHits.get()},
           |  "cache_unsat_hits": ${cacheUnsatHits.get()},
           |  "cache_unknown_hits": ${cacheUnknownHits.get()},
           |  "cache_misses": ${cacheMisses.get()},
           |  "smt_calls": ${smtCalls.get()},
           |  "smt_assert_calls": ${smtAssertCalls.get()},
           |  "smt_smoke_calls": ${smtSmokeCalls.get()},
           |  "smt_saturate_calls": ${smtSaturateCalls.get()},
           |  "smt_time_s": ${f"$smtTimeS%.6f"},
           |  "total_time_s": ${f"$totalTimeS%.6f"},
           |  "verification_errors": $errors,
           |  "simp_rewrites": ${simpRewrites.get()},
           |  "canon_swaps": ${canonSwaps.get()},
           |  "seq_rewrites": ${seqRewrites.get()},
           |  "flags": {
           |    "raw_terms": ${SolverOpt.rawTerms},
           |    "flyweight": ${SolverOpt.flyweight},
           |    "simp": ${SolverOpt.simp},
           |    "canon": ${SolverOpt.canon},
           |    "seq_guarded": ${SolverOpt.seqGuarded},
           |    "seq_unguarded": ${SolverOpt.seqUnguarded},
           |    "interval": ${SolverOpt.interval},
           |    "eq": ${SolverOpt.eq},
           |    "cache": ${SolverOpt.cache},
           |    "alpha_cache": ${SolverOpt.alphaCache},
           |    "no_unknown_reuse": ${SolverOpt.noUnknownReuse}
           |  }
           |}
           |""".stripMargin
      try {
        val bw = new BufferedWriter(new FileWriter(path))
        try bw.write(json)
        finally bw.close()
      } catch {
        case _: Throwable => ()
      }
    }
  }
}

object TermOptHelpers {
  def isPureArithOrBool(t: Term, depth: Int = 0): Boolean = {
    if (depth > 16) false
    else t match {
      case _: Literal | _: Var => true
      case Plus(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Minus(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Times(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Div(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Mod(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case PermPlus(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case PermMinus(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case PermTimes(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case IntPermTimes(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case PermNegation(a) => isPureArithOrBool(a, depth + 1)
      case Not(a) => isPureArithOrBool(a, depth + 1)
      case Less(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case AtMost(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Greater(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case AtLeast(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case PermLess(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case PermAtMost(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case BuiltinEquals(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Iff(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Implies(a, b) => isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case Ite(c, a, b) =>
        isPureArithOrBool(c, depth + 1) && isPureArithOrBool(a, depth + 1) && isPureArithOrBool(b, depth + 1)
      case and: And => and.ts.forall(isPureArithOrBool(_, depth + 1))
      case or: Or => or.ts.forall(isPureArithOrBool(_, depth + 1))
      case _ => false
    }
  }

  @inline def hasTriggerableApp(t: Term): Boolean = !isPureArithOrBool(t, 0)

  @inline def euclidMod(n: BigInt, d: BigInt): BigInt = {
    val r = n % d
    if (r < 0) r + d.abs else r
  }

  @inline def euclidDiv(n: BigInt, d: BigInt): BigInt = {
    val r = euclidMod(n, d)
    (n - r) / d
  }

  /** Total structural ordering placing Literals LAST (alpha-invariant constant-right). */
  def termOrder(a: Term, b: Term): Int = termOrderDepth(a, b, 0)

  private def kindRank(t: Term): Int = t match {
    case _: Var => 1
    case _: App => 2
    case _: Literal => 99 // Literals always on the right!
    case _ => 10
  }

  private def termOrderDepth(a: Term, b: Term, depth: Int): Int = {
    if (a.eq(b) || a == b) return 0
    val ra = kindRank(a)
    val rb = kindRank(b)
    if (ra != rb) return Integer.compare(ra, rb)
    if (depth > 8) return Integer.compare(a.hashCode(), b.hashCode())

    (a, b) match {
      case (v1: Var, v2: Var) => v1.id.name.compareTo(v2.id.name)
      case (IntLiteral(n1), IntLiteral(n2)) => n1.compare(n2)
      case (p1: PermLiteral, p2: PermLiteral) => p1.literal.compare(p2.literal)
      case (b1: BooleanLiteral, b2: BooleanLiteral) => java.lang.Boolean.compare(b1.value, b2.value)
      case (a1: App, a2: App) =>
        val c = a1.applicable.id.name.compareTo(a2.applicable.id.name)
        if (c != 0) c else compareSeq(a1.args, a2.args, depth + 1)
      case (u1: UnaryOp[Term @unchecked], u2: UnaryOp[Term @unchecked]) if u1.getClass == u2.getClass =>
        termOrderDepth(u1.p, u2.p, depth + 1)
      case (b1: BinaryOp[Term @unchecked], b2: BinaryOp[Term @unchecked]) if b1.getClass == b2.getClass =>
        val c = termOrderDepth(b1.p0, b2.p0, depth + 1)
        if (c != 0) c else termOrderDepth(b1.p1, b2.p1, depth + 1)
      case _ =>
        val cn = a.getClass.getName.compareTo(b.getClass.getName)
        if (cn != 0) cn else compareSeq(a.subterms, b.subterms, depth + 1)
    }
  }

  private def compareSeq(xs: Seq[Term], ys: Seq[Term], depth: Int): Int = {
    val lenC = Integer.compare(xs.length, ys.length)
    if (lenC != 0) return lenC
    val it1 = xs.iterator
    val it2 = ys.iterator
    while (it1.hasNext && it2.hasNext) {
      val c = termOrderDepth(it1.next(), it2.next(), depth)
      if (c != 0) return c
    }
    0
  }
}

/* ============================================================================
 * S4a: Lightweight Scoped Int + Perm Interval & Difference-Bound Domain
 * ============================================================================ */

final case class IntInterval(
  lo: Option[BigInt],
  hi: Option[BigInt],
  holes: Set[BigInt] = Set.empty
) {
  def isEmpty: Boolean = (lo, hi) match {
    case (Some(l), Some(h)) => l > h
    case _ => false
  }

  def isTop: Boolean = lo.isEmpty && hi.isEmpty && holes.isEmpty

  def tighten(): IntInterval = {
    var l = lo
    var h = hi
    var hs = holes
    if (hs.nonEmpty) {
      var changed = true
      while (changed) {
        changed = false
        l match {
          case Some(lv) if hs.contains(lv) =>
            l = Some(lv + 1)
            hs = hs - lv
            changed = true
          case _ => ()
        }
        h match {
          case Some(hv) if hs.contains(hv) =>
            h = Some(hv - 1)
            hs = hs - hv
            changed = true
          case _ => ()
        }
      }
      hs = hs.filter(v => l.forall(_ <= v) && h.forall(v <= _))
    }
    IntInterval(l, h, hs)
  }

  def meet(other: IntInterval): IntInterval = {
    val newLo = (lo, other.lo) match {
      case (Some(a), Some(b)) => Some(a.max(b))
      case (Some(a), None) => Some(a)
      case (None, Some(b)) => Some(b)
      case (None, None) => None
    }
    val newHi = (hi, other.hi) match {
      case (Some(a), Some(b)) => Some(a.min(b))
      case (Some(a), None) => Some(a)
      case (None, Some(b)) => Some(b)
      case (None, None) => None
    }
    val newHoles =
      if (holes.size + other.holes.size <= 16) holes ++ other.holes
      else if (holes.size <= 16) holes
      else Set.empty[BigInt]
    IntInterval(newLo, newHi, newHoles).tighten()
  }

  def join(other: IntInterval): IntInterval = {
    val newLo = (lo, other.lo) match {
      case (Some(a), Some(b)) => Some(a.min(b))
      case _ => None
    }
    val newHi = (hi, other.hi) match {
      case (Some(a), Some(b)) => Some(a.max(b))
      case _ => None
    }
    val newHoles = holes.intersect(other.holes)
    IntInterval(newLo, newHi, newHoles)
  }

  def contains(v: BigInt): Boolean =
    lo.forall(_ <= v) && hi.forall(v <= _) && !holes.contains(v)

  def add(other: IntInterval): IntInterval = {
    val l = for (a <- lo; b <- other.lo) yield a + b
    val h = for (a <- hi; b <- other.hi) yield a + b
    val hs = (other.lo, other.hi) match {
      case (Some(ol), Some(oh)) if ol == oh && holes.nonEmpty => holes.map(_ + ol)
      case _ => (lo, hi) match {
        case (Some(tl), Some(th)) if tl == th && other.holes.nonEmpty => other.holes.map(_ + tl)
        case _ => Set.empty[BigInt]
      }
    }
    IntInterval(l, h, hs)
  }

  def sub(other: IntInterval): IntInterval = {
    val l = for (a <- lo; b <- other.hi) yield a - b
    val h = for (a <- hi; b <- other.lo) yield a - b
    val hs = (other.lo, other.hi) match {
      case (Some(ol), Some(oh)) if ol == oh && holes.nonEmpty => holes.map(_ - ol)
      case _ => Set.empty[BigInt]
    }
    IntInterval(l, h, hs)
  }

  def scale(c: BigInt): IntInterval = {
    if (c == 0) IntInterval.point(0)
    else if (c > 0) IntInterval(lo.map(_ * c), hi.map(_ * c))
    else IntInterval(hi.map(_ * c), lo.map(_ * c))
  }
}

object IntInterval {
  val Top: IntInterval = IntInterval(None, None)
  def point(n: BigInt): IntInterval = IntInterval(Some(n), Some(n))
  def ge(n: BigInt): IntInterval = IntInterval(Some(n), None)
  def le(n: BigInt): IntInterval = IntInterval(None, Some(n))
  def neq(n: BigInt): IntInterval = IntInterval(None, None, Set(n))
}

final case class PermInterval(
  lo: Option[Rational],
  loStrict: Boolean,
  hi: Option[Rational],
  hiStrict: Boolean
) {
  def isEmpty: Boolean = (lo, hi) match {
    case (Some(l), Some(h)) => l > h || (l == h && (loStrict || hiStrict))
    case _ => false
  }

  def meet(other: PermInterval): PermInterval = {
    val (nl, nls) = (lo, other.lo) match {
      case (Some(a), Some(b)) =>
        if (a > b) (Some(a), loStrict)
        else if (b > a) (Some(b), other.loStrict)
        else (Some(a), loStrict || other.loStrict)
      case (Some(a), None) => (Some(a), loStrict)
      case (None, Some(b)) => (Some(b), other.loStrict)
      case (None, None) => (None, false)
    }
    val (nh, nhs) = (hi, other.hi) match {
      case (Some(a), Some(b)) =>
        if (a < b) (Some(a), hiStrict)
        else if (b < a) (Some(b), other.hiStrict)
        else (Some(a), hiStrict || other.hiStrict)
      case (Some(a), None) => (Some(a), hiStrict)
      case (None, Some(b)) => (Some(b), other.hiStrict)
      case (None, None) => (None, false)
    }
    PermInterval(nl, nls, nh, nhs)
  }

  def join(other: PermInterval): PermInterval = {
    val (nl, nls) = (lo, other.lo) match {
      case (Some(a), Some(b)) =>
        if (a < b) (Some(a), loStrict)
        else if (b < a) (Some(b), other.loStrict)
        else (Some(a), loStrict && other.loStrict)
      case _ => (None, false)
    }
    val (nh, nhs) = (hi, other.hi) match {
      case (Some(a), Some(b)) =>
        if (a > b) (Some(a), hiStrict)
        else if (b > a) (Some(b), other.hiStrict)
        else (Some(a), hiStrict && other.hiStrict)
      case _ => (None, false)
    }
    PermInterval(nl, nls, nh, nhs)
  }

  def add(other: PermInterval): PermInterval = {
    val nl = for (a <- lo; b <- other.lo) yield a + b
    val nh = for (a <- hi; b <- other.hi) yield a + b
    PermInterval(nl, loStrict || other.loStrict, nh, hiStrict || other.hiStrict)
  }

  def sub(other: PermInterval): PermInterval = {
    val nl = for (a <- lo; b <- other.hi) yield a - b
    val nh = for (a <- hi; b <- other.lo) yield a - b
    PermInterval(nl, loStrict || other.hiStrict, nh, hiStrict || other.loStrict)
  }

  def scaleNonNeg(r: Rational): PermInterval = {
    if (r == Rational.zero) PermInterval.point(Rational.zero)
    else if (r > Rational.zero) PermInterval(lo.map(_ * r), loStrict, hi.map(_ * r), hiStrict)
    else PermInterval(hi.map(_ * r), hiStrict, lo.map(_ * r), loStrict)
  }
}

object PermInterval {
  val Top: PermInterval = PermInterval(None, loStrict = false, None, hiStrict = false)
  def point(r: Rational): PermInterval = PermInterval(Some(r), loStrict = false, Some(r), hiStrict = false)
  def ge(r: Rational): PermInterval = PermInterval(Some(r), loStrict = false, None, hiStrict = false)
  def gt(r: Rational): PermInterval = PermInterval(Some(r), loStrict = true, None, hiStrict = false)
  def le(r: Rational): PermInterval = PermInterval(None, loStrict = false, Some(r), hiStrict = false)
  def lt(r: Rational): PermInterval = PermInterval(None, loStrict = false, Some(r), hiStrict = true)
}

final class IntervalDomain {
  private final case class State(
    ints: Map[Term, IntInterval],
    perms: Map[Term, PermInterval],
    // diffBounds((a, b)) = c means a - b <= c
    diffs: Map[(Term, Term), BigInt],
    // sumBounds((a, b)) = (lo, hi) means lo <= a + b <= hi
    sums: List[(Term, Term, Option[BigInt], Option[BigInt])],
    // exactShifts(a) = (b, k) means a == b + k
    shifts: Map[Term, (Term, BigInt)],
    contradictory: Boolean
  )

  private val emptyState = State(Map.empty, Map.empty, Map.empty, Nil, Map.empty, contradictory = false)
  private var cur: State = emptyState
  private var stack: List[State] = Nil

  def reset(): Unit = {
    cur = emptyState
    stack = Nil
  }

  def pushScope(): Unit = {
    stack = cur :: stack
  }

  def popScope(): Unit = {
    stack match {
      case h :: t =>
        cur = h
        stack = t
      case Nil =>
        cur = emptyState
    }
  }

  def isContradictory: Boolean = cur.contradictory

  private def tightenInt(t: Term, iv: IntInterval, propDepth: Int = 0): Unit = {
    if (cur.contradictory) return
    val prev = cur.ints.getOrElse(t, IntInterval.Top)
    val merged = prev.meet(iv)
    if (merged.isEmpty) {
      cur = cur.copy(contradictory = true)
    } else if (merged != prev) {
      cur = cur.copy(ints = cur.ints.updated(t, merged))
      if (propDepth < 2 && cur.sums.nonEmpty) {
        val sumsSnap = cur.sums
        sumsSnap.foreach { case (x, y, slo, shi) =>
          if (!cur.contradictory) {
            if (x == t) {
              (shi, merged.lo) match { case (Some(h), Some(xl)) => tightenInt(y, IntInterval.le(h - xl), propDepth + 1); case _ => () }
              (slo, merged.hi) match { case (Some(l), Some(xh)) => tightenInt(y, IntInterval.ge(l - xh), propDepth + 1); case _ => () }
            } else if (y == t) {
              (shi, merged.lo) match { case (Some(h), Some(yl)) => tightenInt(x, IntInterval.le(h - yl), propDepth + 1); case _ => () }
              (slo, merged.hi) match { case (Some(l), Some(yh)) => tightenInt(x, IntInterval.ge(l - yh), propDepth + 1); case _ => () }
            }
          }
        }
      }
    }
  }

  private def tightenPerm(t: Term, iv: PermInterval): Unit = {
    if (cur.contradictory) return
    val prev = cur.perms.getOrElse(t, PermInterval.Top)
    val merged = prev.meet(iv)
    if (merged.isEmpty) {
      cur = cur.copy(contradictory = true)
    } else if (merged != prev) {
      cur = cur.copy(perms = cur.perms.updated(t, merged))
    }
  }

  private def addDiff(a: Term, b: Term, c: BigInt): Unit = {
    if (cur.contradictory || cur.diffs.size > 512) return
    if (a == b) {
      if (c < 0) cur = cur.copy(contradictory = true)
      return
    }
    val key = (a, b)
    val updated = cur.diffs.get(key) match {
      case Some(old) if old <= c => return
      case _ => c
    }
    // Check direct opposite (b, a): if b - a <= d and a - b <= updated then 0 <= updated + d
    cur.diffs.get((b, a)) match {
      case Some(d) if updated + d < 0 =>
        cur = cur.copy(contradictory = true)
        return
      case _ => ()
    }
    cur = cur.copy(diffs = cur.diffs.updated(key, updated))
    // Propagate bounds using intervals: a <= b + c and b >= a - c
    val ia = cur.ints.getOrElse(a, IntInterval.Top)
    val ib = cur.ints.getOrElse(b, IntInterval.Top)
    ib.hi.foreach(hb => tightenInt(a, IntInterval.le(hb + updated)))
    ia.lo.foreach(la => tightenInt(b, IntInterval.ge(la - updated)))
  }

  def assume(term: Term): Unit = {
    if (cur.contradictory) return
    assumeRec(term, 0)
  }

  private def assumeRec(term: Term, depth: Int): Unit = {
    if (cur.contradictory || depth > 8) return
    term match {
      case False => cur = cur.copy(contradictory = true)
      case True => ()
      case and: And => and.ts.foreach(assumeRec(_, depth + 1))

      // Int comparisons
      case Less(a, b) if a.sort == sorts.Int => assumeIntLe(a, b, BigInt(-1))
      case AtMost(a, b) if a.sort == sorts.Int => assumeIntLe(a, b, BigInt(0))
      case Greater(a, b) if a.sort == sorts.Int => assumeIntLe(b, a, BigInt(-1))
      case AtLeast(a, b) if a.sort == sorts.Int => assumeIntLe(b, a, BigInt(0))
      case Not(Less(a, b)) if a.sort == sorts.Int => assumeIntLe(b, a, BigInt(0))
      case Not(AtMost(a, b)) if a.sort == sorts.Int => assumeIntLe(b, a, BigInt(-1))
      case Not(Greater(a, b)) if a.sort == sorts.Int => assumeIntLe(a, b, BigInt(0))
      case Not(AtLeast(a, b)) if a.sort == sorts.Int => assumeIntLe(a, b, BigInt(-1))

      case Equals(a, b) if a.sort == sorts.Int =>
        assumeIntEq(a, b)
      case Not(Equals(a, IntLiteral(c))) if a.sort == sorts.Int =>
        tightenInt(a, IntInterval.neq(c))
      case Not(Equals(IntLiteral(c), a)) if a.sort == sorts.Int =>
        tightenInt(a, IntInterval.neq(c))

      // Perm comparisons
      case PermLess(a, b) => assumePermLt(a, b)
      case PermAtMost(a, b) => assumePermLe(a, b)
      case Less(a, b) if a.sort == sorts.Perm => assumePermLt(a, b)
      case AtMost(a, b) if a.sort == sorts.Perm => assumePermLe(a, b)
      case Greater(a, b) if a.sort == sorts.Perm => assumePermLt(b, a)
      case AtLeast(a, b) if a.sort == sorts.Perm => assumePermLe(b, a)
      case Not(PermLess(a, b)) => assumePermLe(b, a)
      case Not(PermAtMost(a, b)) => assumePermLt(b, a)
      case Equals(a, pl: PermLiteral) if a.sort == sorts.Perm =>
        tightenPerm(a, PermInterval.point(pl.literal))
      case Equals(pl: PermLiteral, a) if a.sort == sorts.Perm =>
        tightenPerm(a, PermInterval.point(pl.literal))
      case IsValidPermVal(p) =>
        tightenPerm(p, PermInterval.ge(Rational.zero))
      case IsReadPermVar(v) =>
        tightenPerm(v, PermInterval.gt(Rational.zero))

      case _ => ()
    }
  }

  /** Assumes a - b <= c (so a <= b + c). */
  private def assumeIntLe(a: Term, b: Term, c: BigInt): Unit = {
    (a, b) match {
      case (IntLiteral(n1), IntLiteral(n2)) =>
        if (n1 - n2 > c) cur = cur.copy(contradictory = true)
      case (t, IntLiteral(n)) =>
        tightenIntLinear(t, IntInterval.le(n + c))
      case (IntLiteral(n), t) =>
        tightenIntLinear(t, IntInterval.ge(n - c))
      case (Plus(x, IntLiteral(k)), y) =>
        addDiff(x, y, c - k)
      case (Plus(IntLiteral(k), x), y) =>
        addDiff(x, y, c - k)
      case (x, Plus(y, IntLiteral(k))) =>
        addDiff(x, y, c + k)
      case (x, Plus(IntLiteral(k), y)) =>
        addDiff(x, y, c + k)
      case (Minus(x, IntLiteral(k)), y) =>
        addDiff(x, y, c + k)
      case (x, Minus(y, IntLiteral(k))) =>
        addDiff(x, y, c - k)
      case (x, y) =>
        addDiff(x, y, c)
    }
  }

  private def tightenIntLinear(t: Term, iv: IntInterval): Unit = {
    tightenInt(t, iv)
    t match {
      case Plus(x, IntLiteral(k)) =>
        tightenInt(x, IntInterval(iv.lo.map(_ - k), iv.hi.map(_ - k)))
      case Plus(IntLiteral(k), x) =>
        tightenInt(x, IntInterval(iv.lo.map(_ - k), iv.hi.map(_ - k)))
      case Minus(x, IntLiteral(k)) =>
        tightenInt(x, IntInterval(iv.lo.map(_ + k), iv.hi.map(_ + k)))
      case Minus(IntLiteral(k), x) =>
        tightenInt(x, IntInterval(iv.hi.map(k - _), iv.lo.map(k - _)))
      case Plus(x, y) =>
        if (cur.sums.length < 32 && (iv.lo.isDefined || iv.hi.isDefined)) {
          cur = cur.copy(sums = (x, y, iv.lo, iv.hi) :: cur.sums)
        }
        // If x + y <= hi and y.lo known => x <= hi - y.lo, etc.
        val ix = evalInt(x)
        val iy = evalInt(y)
        (iv.hi, iy.lo) match {
          case (Some(h), Some(yl)) => tightenInt(x, IntInterval.le(h - yl))
          case _ => ()
        }
        (iv.hi, ix.lo) match {
          case (Some(h), Some(xl)) => tightenInt(y, IntInterval.le(h - xl))
          case _ => ()
        }
        (iv.lo, iy.hi) match {
          case (Some(l), Some(yh)) => tightenInt(x, IntInterval.ge(l - yh))
          case _ => ()
        }
        (iv.lo, ix.hi) match {
          case (Some(l), Some(xh)) => tightenInt(y, IntInterval.ge(l - xh))
          case _ => ()
        }
      case _ => ()
    }
  }

  private def assumeIntEq(a: Term, b: Term): Unit = (a, b) match {
    case (IntLiteral(n1), IntLiteral(n2)) =>
      if (n1 != n2) cur = cur.copy(contradictory = true)
    case (t, IntLiteral(n)) =>
      tightenIntLinear(t, IntInterval.point(n))
    case (IntLiteral(n), t) =>
      tightenIntLinear(t, IntInterval.point(n))
    case (x, Plus(y, IntLiteral(k))) =>
      addDiff(x, y, k)
      addDiff(y, x, -k)
      if (cur.shifts.size < 128 && !cur.shifts.contains(x) && x != y) {
        cur = cur.copy(shifts = cur.shifts.updated(x, (y, k)))
      }
      val iy = evalInt(y)
      tightenInt(x, iy.add(IntInterval.point(k)))
      val ix = evalInt(x)
      tightenInt(y, ix.sub(IntInterval.point(k)))
    case (Plus(y, IntLiteral(k)), x) =>
      assumeIntEq(x, Plus(y, IntLiteral(k)))
    case (x, Minus(y, IntLiteral(k))) =>
      addDiff(x, y, -k)
      addDiff(y, x, k)
      if (cur.shifts.size < 128 && !cur.shifts.contains(x) && x != y) {
        cur = cur.copy(shifts = cur.shifts.updated(x, (y, -k)))
      }
      val iy = evalInt(y)
      tightenInt(x, iy.sub(IntInterval.point(k)))
      val ix = evalInt(x)
      tightenInt(y, ix.add(IntInterval.point(k)))
    case (Minus(y, IntLiteral(k)), x) =>
      assumeIntEq(x, Minus(y, IntLiteral(k)))
    case (x, y) =>
      addDiff(x, y, BigInt(0))
      addDiff(y, x, BigInt(0))
      if (cur.shifts.size < 128 && !cur.shifts.contains(x) && x != y) {
        cur = cur.copy(shifts = cur.shifts.updated(x, (y, BigInt(0))))
      }
      val merged = evalInt(x).meet(evalInt(y))
      tightenInt(x, merged)
      tightenInt(y, merged)
  }

  private def assumePermLt(a: Term, b: Term): Unit = (a, b) match {
    case (p1: PermLiteral, p2: PermLiteral) =>
      if (!(p1.literal < p2.literal)) cur = cur.copy(contradictory = true)
    case (t, pl: PermLiteral) => tightenPerm(t, PermInterval.lt(pl.literal))
    case (pl: PermLiteral, t) => tightenPerm(t, PermInterval.gt(pl.literal))
    case _ =>
      val ia = evalPerm(a)
      val ib = evalPerm(b)
      ib.hi.foreach(h => tightenPerm(a, PermInterval.lt(h)))
      ia.lo.foreach(l => tightenPerm(b, PermInterval.gt(l)))
  }

  private def assumePermLe(a: Term, b: Term): Unit = (a, b) match {
    case (p1: PermLiteral, p2: PermLiteral) =>
      if (!(p1.literal <= p2.literal)) cur = cur.copy(contradictory = true)
    case (t, pl: PermLiteral) => tightenPerm(t, PermInterval.le(pl.literal))
    case (pl: PermLiteral, t) => tightenPerm(t, PermInterval.ge(pl.literal))
    case _ =>
      val ia = evalPerm(a)
      val ib = evalPerm(b)
      ib.hi.foreach(h => tightenPerm(a, PermInterval(None, loStrict = false, Some(h), ib.hiStrict)))
      ia.lo.foreach(l => tightenPerm(b, PermInterval(Some(l), ia.loStrict, None, hiStrict = false)))
  }

  def evalInt(t: Term, depth: Int = 0): IntInterval = {
    val direct = cur.ints.get(t)
    if (depth > 8) return direct.getOrElse(IntInterval.Top)
    val shifted = cur.shifts.get(t).map { case (base, k) =>
      evalInt(base, depth + 1).add(IntInterval.point(k))
    }
    val computed = t match {
      case IntLiteral(n) => IntInterval.point(n)
      case Plus(a, b) => evalInt(a, depth + 1).add(evalInt(b, depth + 1))
      case Minus(a, b) => evalInt(a, depth + 1).sub(evalInt(b, depth + 1))
      case Times(IntLiteral(c), b) => evalInt(b, depth + 1).scale(c)
      case Times(a, IntLiteral(c)) => evalInt(a, depth + 1).scale(c)
      case Div(a, IntLiteral(c)) if c > 0 =>
        val ia = evalInt(a, depth + 1)
        ia.lo match {
          case Some(l) if l >= 0 =>
            IntInterval(Some(l / c), ia.hi.map(_ / c))
          case _ => IntInterval.Top
        }
      case Mod(a, IntLiteral(c)) if c > 0 =>
        val ia = evalInt(a, depth + 1)
        val upper = ia.hi match {
          case Some(h) if ia.lo.exists(_ >= 0) => h.min(c - 1)
          case _ => c - 1
        }
        IntInterval(Some(BigInt(0)), Some(upper))
      case Ite(cond, a, b) =>
        if (entails(cond, depth + 1)) evalInt(a, depth + 1)
        else if (contradicts(cond, depth + 1)) evalInt(b, depth + 1)
        else evalInt(a, depth + 1).join(evalInt(b, depth + 1))
      case _ => IntInterval.Top
    }
    val withDirect = direct match {
      case Some(d) => d.meet(computed)
      case None => computed
    }
    shifted match {
      case Some(s) => withDirect.meet(s)
      case None => withDirect
    }
  }

  def evalPerm(t: Term, depth: Int = 0): PermInterval = {
    val direct = cur.perms.get(t)
    if (depth > 8) return direct.getOrElse(PermInterval.Top)
    val computed = t match {
      case pl: PermLiteral => PermInterval.point(pl.literal)
      case PermPlus(a, b) => evalPerm(a, depth + 1).add(evalPerm(b, depth + 1))
      case PermMinus(a, b) => evalPerm(a, depth + 1).sub(evalPerm(b, depth + 1))
      case PermTimes(pl: PermLiteral, b) => evalPerm(b, depth + 1).scaleNonNeg(pl.literal)
      case PermTimes(a, pl: PermLiteral) => evalPerm(a, depth + 1).scaleNonNeg(pl.literal)
      case PermTimes(a, b) =>
        val ia = evalPerm(a, depth + 1)
        val ib = evalPerm(b, depth + 1)
        if (ia.lo.exists(_ > Rational.zero) && ib.lo.exists(_ > Rational.zero))
          PermInterval(Some(ia.lo.get * ib.lo.get), ia.loStrict || ib.loStrict, None, hiStrict = false)
        else if (ia.lo.exists(_ >= Rational.zero) && ib.lo.exists(_ >= Rational.zero))
          PermInterval(Some(Rational.zero), ia.loStrict && ib.loStrict && ia.lo.contains(Rational.zero) && ib.lo.contains(Rational.zero), None, hiStrict = false)
        else PermInterval.Top
      case IntPermTimes(IntLiteral(c), b) =>
        evalPerm(b, depth + 1).scaleNonNeg(Rational(c, BigInt(1)))
      case PermNegation(a) =>
        evalPerm(a, depth + 1).scaleNonNeg(Rational(BigInt(-1), BigInt(1)))
      case PermMin(a, b) =>
        val ia = evalPerm(a, depth + 1)
        val ib = evalPerm(b, depth + 1)
        val nl = (ia.lo, ib.lo) match {
          case (Some(l1), Some(l2)) =>
            if (l1 < l2) (Some(l1), ia.loStrict)
            else if (l2 < l1) (Some(l2), ib.loStrict)
            else (Some(l1), ia.loStrict && ib.loStrict)
          case _ => (None, false)
        }
        val nh = (ia.hi, ib.hi) match {
          case (Some(h1), Some(h2)) =>
            if (h1 < h2) (Some(h1), ia.hiStrict)
            else if (h2 < h1) (Some(h2), ib.hiStrict)
            else (Some(h1), ia.hiStrict || ib.hiStrict)
          case (Some(h1), None) => (Some(h1), ia.hiStrict)
          case (None, Some(h2)) => (Some(h2), ib.hiStrict)
          case _ => (None, false)
        }
        PermInterval(nl._1, nl._2, nh._1, nh._2)
      case FractionPerm(IntLiteral(n), IntLiteral(d)) if d != 0 =>
        PermInterval.point(Rational(n, d))
      case Ite(cond, a, b) =>
        if (entails(cond, depth + 1)) evalPerm(a, depth + 1)
        else if (contradicts(cond, depth + 1)) evalPerm(b, depth + 1)
        else evalPerm(a, depth + 1).join(evalPerm(b, depth + 1))
      case _ => PermInterval.Top
    }
    direct match {
      case Some(d) => d.meet(computed)
      case None => computed
    }
  }

  /** Checks if a - b <= c is entailed by diffBounds (direct or 1-hop) or intervals. */
  private def entailsIntLe(a: Term, b: Term, c: BigInt, depth: Int): Boolean = {
    if (a == b) return c >= 0
    // Check direct diff bound
    cur.diffs.get((a, b)) match {
      case Some(d) if d <= c => return true
      case _ => ()
    }
    // Check normalized offset: (x + k) - y <= c  <=>  x - y <= c - k
    (a, b) match {
      case (Plus(x, IntLiteral(k)), y) if x == y => return k <= c
      case (x, Plus(y, IntLiteral(k))) if x == y => return -k <= c
      case (Minus(x, IntLiteral(k)), y) if x == y => return -k <= c
      case (x, Minus(y, IntLiteral(k))) if x == y => return k <= c
      case (Plus(x, IntLiteral(k)), y) =>
        if (cur.diffs.get((x, y)).exists(_ <= c - k)) return true
      case (x, Plus(y, IntLiteral(k))) =>
        if (cur.diffs.get((x, y)).exists(_ <= c + k)) return true
      case _ => ()
    }
    // Check interval arithmetic: a.hi - b.lo <= c  (or evalInt(a - b).hi <= c)
    val ia = evalInt(a, depth + 1)
    val ib = evalInt(b, depth + 1)
    (ia.hi, ib.lo) match {
      case (Some(ha), Some(lb)) if ha - lb <= c => return true
      case _ => ()
    }
    // 1-hop transitivity on diffs: a - m <= d1 && m - b <= d2 with d1 + d2 <= c
    if (cur.diffs.nonEmpty && cur.diffs.size <= 128) {
      val it = cur.diffs.iterator
      while (it.hasNext) {
        val ((x, m), d1) = it.next()
        if (x == a) {
          cur.diffs.get((m, b)) match {
            case Some(d2) if d1 + d2 <= c => return true
            case _ => ()
          }
        }
      }
    }
    false
  }

  private def entailsPermLt(a: Term, b: Term, depth: Int): Boolean = {
    val ia = evalPerm(a, depth + 1)
    val ib = evalPerm(b, depth + 1)
    (ia.hi, ib.lo) match {
      case (Some(ha), Some(lb)) => ha < lb || (ha == lb && (ia.hiStrict || ib.loStrict))
      case _ => false
    }
  }

  private def entailsPermLe(a: Term, b: Term, depth: Int): Boolean = {
    if (a == b) return true
    val ia = evalPerm(a, depth + 1)
    val ib = evalPerm(b, depth + 1)
    (ia.hi, ib.lo) match {
      case (Some(ha), Some(lb)) => ha <= lb
      case _ => false
    }
  }

  def entails(t: Term, depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (depth > 8) return false
    t match {
      case True => true
      case False => false
      case and: And => and.ts.forall(entails(_, depth + 1))
      case or: Or => or.ts.exists(entails(_, depth + 1))
      case Implies(a, b) => contradicts(a, depth + 1) || entails(b, depth + 1)
      case Not(inner) => contradicts(inner, depth + 1)

      // Int comparisons
      case Less(a, b) if a.sort == sorts.Int => entailsIntLe(a, b, BigInt(-1), depth)
      case AtMost(a, b) if a.sort == sorts.Int => entailsIntLe(a, b, BigInt(0), depth)
      case Greater(a, b) if a.sort == sorts.Int => entailsIntLe(b, a, BigInt(-1), depth)
      case AtLeast(a, b) if a.sort == sorts.Int => entailsIntLe(b, a, BigInt(0), depth)
      case Equals(a, b) if a.sort == sorts.Int =>
        entailsIntLe(a, b, BigInt(0), depth) && entailsIntLe(b, a, BigInt(0), depth)

      // Perm comparisons
      case PermLess(a, b) => entailsPermLt(a, b, depth)
      case PermAtMost(a, b) => entailsPermLe(a, b, depth)
      case Less(a, b) if a.sort == sorts.Perm => entailsPermLt(a, b, depth)
      case AtMost(a, b) if a.sort == sorts.Perm => entailsPermLe(a, b, depth)
      case Greater(a, b) if a.sort == sorts.Perm => entailsPermLt(b, a, depth)
      case AtLeast(a, b) if a.sort == sorts.Perm => entailsPermLe(b, a, depth)
      case Equals(a, b) if a.sort == sorts.Perm =>
        entailsPermLe(a, b, depth) && entailsPermLe(b, a, depth)
      case IsValidPermVal(p) => entailsPermLe(NoPerm, p, depth)
      case IsReadPermVar(v) => entailsPermLt(NoPerm, v, depth)

      case _ => false
    }
  }

  def contradicts(t: Term, depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (depth > 8) return false
    t match {
      case False => true
      case True => false
      case Not(inner) => entails(inner, depth + 1)
      case and: And => and.ts.exists(contradicts(_, depth + 1))
      case or: Or => or.ts.forall(contradicts(_, depth + 1))
      case Less(a, b) if a.sort == sorts.Int => entailsIntLe(b, a, BigInt(0), depth)
      case AtMost(a, b) if a.sort == sorts.Int => entailsIntLe(b, a, BigInt(-1), depth)
      case Greater(a, b) if a.sort == sorts.Int => entailsIntLe(a, b, BigInt(0), depth)
      case AtLeast(a, b) if a.sort == sorts.Int => entailsIntLe(a, b, BigInt(-1), depth)
      case Equals(a, b) if a.sort == sorts.Int =>
        if (entailsIntLe(a, b, BigInt(-1), depth) || entailsIntLe(b, a, BigInt(-1), depth)) true
        else (evalInt(a, depth + 1), evalInt(b, depth + 1)) match {
          case (ia, IntInterval(Some(lo), Some(hi), _)) if lo == hi => !ia.contains(lo)
          case (IntInterval(Some(lo), Some(hi), _), ib) if lo == hi => !ib.contains(lo)
          case _ => false
        }
      case PermLess(a, b) => entailsPermLe(b, a, depth)
      case PermAtMost(a, b) => entailsPermLt(b, a, depth)
      case Equals(a, b) if a.sort == sorts.Perm =>
        entailsPermLt(a, b, depth) || entailsPermLt(b, a, depth)
      case _ => false
    }
  }
}

/* ============================================================================
 * S4b: Lightweight Scoped Equality Union-Find + Disequality Domain
 * ============================================================================ */

final class EqualityDomain {
  private final case class State(
    parent: Map[Term, Term],
    diseqs: Set[(Term, Term)],
    knownTrue: Set[Term],
    knownFalse: Set[Term],
    contradictory: Boolean
  )

  private val emptyState = State(Map.empty, Set.empty, Set.empty, Set.empty, contradictory = false)
  private var cur: State = emptyState
  private var stack: List[State] = Nil

  def reset(): Unit = {
    cur = emptyState
    stack = Nil
  }

  def pushScope(): Unit = {
    stack = cur :: stack
  }

  def popScope(): Unit = {
    stack match {
      case h :: t =>
        cur = h
        stack = t
      case Nil =>
        cur = emptyState
    }
  }

  def isContradictory: Boolean = cur.contradictory

  private def find(t: Term): Term = {
    var x = t
    var steps = 0
    while (steps < 32) {
      cur.parent.get(x) match {
        case Some(p) if p != x =>
          x = p
          steps += 1
        case _ =>
          return x
      }
    }
    x
  }

  private def isDistinctLiterals(a: Term, b: Term): Boolean = (a, b) match {
    case (IntLiteral(n1), IntLiteral(n2)) => n1 != n2
    case (p1: PermLiteral, p2: PermLiteral) => p1.literal != p2.literal
    case (b1: BooleanLiteral, b2: BooleanLiteral) => b1.value != b2.value
    case _ => false
  }

  private def normPair(a: Term, b: Term): (Term, Term) =
    if (TermOptHelpers.termOrder(a, b) <= 0) (a, b) else (b, a)

  private def union(a: Term, b: Term): Unit = {
    if (cur.contradictory) return
    val ra = find(a)
    val rb = find(b)
    if (ra == rb) return
    if (isDistinctLiterals(ra, rb)) {
      cur = cur.copy(contradictory = true)
      return
    }
    if (cur.diseqs.contains(normPair(ra, rb))) {
      cur = cur.copy(contradictory = true)
      return
    }
    // Prefer Literal as root, then Var, then smaller term
    val (root, child) = (ra, rb) match {
      case (_: Literal, _) => (ra, rb)
      case (_, _: Literal) => (rb, ra)
      case (_: Var, _: Var) =>
        if (TermOptHelpers.termOrder(ra, rb) <= 0) (ra, rb) else (rb, ra)
      case (_: Var, _) => (ra, rb)
      case (_, _: Var) => (rb, ra)
      case _ =>
        if (TermOptHelpers.termOrder(ra, rb) <= 0) (ra, rb) else (rb, ra)
    }
    val newParent = cur.parent.updated(child, root)
    // Remap diseqs touching child
    var newDiseqs = cur.diseqs
    if (newDiseqs.nonEmpty) {
      val builder = Set.newBuilder[(Term, Term)]
      var clash = false
      val it = newDiseqs.iterator
      while (it.hasNext && !clash) {
        val (u, v) = it.next()
        val u2 = if (u == child) root else u
        val v2 = if (v == child) root else v
        if (u2 == v2) clash = true
        else builder += normPair(u2, v2)
      }
      if (clash) {
        cur = cur.copy(contradictory = true)
        return
      }
      newDiseqs = builder.result()
    }
    cur = cur.copy(parent = newParent, diseqs = newDiseqs)
  }

  private def addDiseq(a: Term, b: Term): Unit = {
    if (cur.contradictory) return
    val ra = find(a)
    val rb = find(b)
    if (ra == rb) {
      cur = cur.copy(contradictory = true)
    } else if (!isDistinctLiterals(ra, rb) && cur.diseqs.size < 512) {
      cur = cur.copy(diseqs = cur.diseqs + normPair(ra, rb))
    }
  }

  def assume(term: Term): Unit = {
    if (cur.contradictory) return
    assumeRec(term, 0)
  }

  private def assumeRec(term: Term, depth: Int): Unit = {
    if (cur.contradictory || depth > 8) return
    term match {
      case True => ()
      case False => cur = cur.copy(contradictory = true)
      case and: And => and.ts.foreach(assumeRec(_, depth + 1))
      case BuiltinEquals(a, b) =>
        union(a, b)
        if (a.sort == sorts.Bool) {
          if (b == True) assumeRec(a, depth + 1)
          else if (a == True) assumeRec(b, depth + 1)
          else if (b == False) assumeRec(Not(a), depth + 1)
          else if (a == False) assumeRec(Not(b), depth + 1)
        }
      case CustomEquals(a, b) =>
        union(a, b)
      case Not(BuiltinEquals(a, b)) =>
        addDiseq(a, b)
      case Not(CustomEquals(a, b)) =>
        addDiseq(a, b)
      case Not(inner) =>
        if (cur.knownTrue.contains(inner)) cur = cur.copy(contradictory = true)
        else cur = cur.copy(knownFalse = cur.knownFalse + inner)
        union(inner, False)
      case other if other.sort == sorts.Bool =>
        if (cur.knownFalse.contains(other)) cur = cur.copy(contradictory = true)
        else cur = cur.copy(knownTrue = cur.knownTrue + other)
        union(other, True)
      case _ => ()
    }
  }

  /** Replace subterms with their union-find representatives (1-level congruence). */
  private def normalize(t: Term, depth: Int): Term = {
    val r = find(t)
    if (depth > 4) return r
    r match {
      case _: Literal | _: Var => r
      case Plus(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(Plus(a2, b2))
      case Minus(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(Minus(a2, b2))
      case Times(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(Times(a2, b2))
      case PermPlus(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(PermPlus(a2, b2))
      case PermMinus(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(PermMinus(a2, b2))
      case PermTimes(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(PermTimes(a2, b2))
      case Less(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(Less(a2, b2))
      case AtMost(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(AtMost(a2, b2))
      case Greater(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(Greater(a2, b2))
      case AtLeast(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(AtLeast(a2, b2))
      case PermLess(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(PermLess(a2, b2))
      case PermAtMost(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(PermAtMost(a2, b2))
      case Equals(a, b) =>
        val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
        if (a2.eq(a) && b2.eq(b)) r else find(Equals(a2, b2))
      case Not(a) =>
        val a2 = normalize(a, depth + 1)
        if (a2.eq(a)) r else find(Not(a2))
      case Ite(c, a, b) =>
        val c2 = normalize(c, depth + 1)
        if (c2 == True) normalize(a, depth + 1)
        else if (c2 == False) normalize(b, depth + 1)
        else {
          val a2 = normalize(a, depth + 1); val b2 = normalize(b, depth + 1)
          if (c2.eq(c) && a2.eq(a) && b2.eq(b)) r else find(Ite(c2, a2, b2))
        }
      case app: App =>
        var changed = false
        val newArgs = app.args.map { arg =>
          val n = normalize(arg, depth + 1)
          if (!n.eq(arg)) changed = true
          n
        }
        if (!changed) r else find(App(app.applicable, newArgs))
      case _ => r
    }
  }

  def normalizeTerm(t: Term): Term = if (cur.parent.isEmpty) t else normalize(t, 0)

  def contradicts(t: Term, depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (depth > 8) return false
    if (cur.knownFalse.contains(t) || find(t) == False) return true
    t match {
      case False => true
      case True => false
      case Not(inner) => cur.knownTrue.contains(inner) || find(inner) == True
      case and: And => and.ts.exists(contradicts(_, depth + 1))
      case or: Or => or.ts.forall(contradicts(_, depth + 1))
      case BuiltinEquals(a, b) =>
        val ra = normalize(a, 0); val rb = normalize(b, 0)
        isDistinctLiterals(ra, rb) || cur.diseqs.contains(normPair(ra, rb))
      case CustomEquals(a, b) =>
        val ra = normalize(a, 0); val rb = normalize(b, 0)
        isDistinctLiterals(ra, rb) || cur.diseqs.contains(normPair(ra, rb))
      case Not(BuiltinEquals(a, b)) =>
        val ra = find(a); val rb = find(b)
        ra == rb || normalize(a, 0) == normalize(b, 0)
      case Not(CustomEquals(a, b)) =>
        val ra = find(a); val rb = find(b)
        ra == rb || normalize(a, 0) == normalize(b, 0)
      case _ =>
        if (cur.parent.isEmpty) false
        else {
          val n = normalize(t, 0)
          n == False || cur.knownFalse.contains(n)
        }
    }
  }

  def entails(t: Term, pcsAssumptions: InsertionOrderedSet[Term], depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (depth > 8) return false
    if (cur.knownTrue.contains(t) || find(t) == True) return true
    t match {
      case True => true
      case False => false
      case and: And => and.ts.forall(entails(_, pcsAssumptions, depth + 1))
      case or: Or => or.ts.exists(entails(_, pcsAssumptions, depth + 1))
      case Implies(a, b) =>
        cur.knownFalse.contains(a) || find(a) == False || entails(b, pcsAssumptions, depth + 1)
      case BuiltinEquals(a, b) =>
        val ra = find(a); val rb = find(b)
        ra == rb || normalize(a, 0) == normalize(b, 0)
      case CustomEquals(a, b) =>
        val ra = find(a); val rb = find(b)
        ra == rb || normalize(a, 0) == normalize(b, 0)
      case Not(BuiltinEquals(a, b)) =>
        val ra = normalize(a, 0); val rb = normalize(b, 0)
        isDistinctLiterals(ra, rb) || cur.diseqs.contains(normPair(ra, rb))
      case Not(CustomEquals(a, b)) =>
        val ra = normalize(a, 0); val rb = normalize(b, 0)
        isDistinctLiterals(ra, rb) || cur.diseqs.contains(normPair(ra, rb))
      case Not(inner) =>
        cur.knownFalse.contains(inner) || find(inner) == False || {
          val n = normalize(inner, 0)
          n == False || cur.knownFalse.contains(n)
        }
      case _ =>
        if (cur.parent.isEmpty) false
        else {
          val n = normalize(t, 0)
          n == True || cur.knownTrue.contains(n) || pcsAssumptions.contains(n)
        }
    }
  }
}

/* ============================================================================
 * S7 / S7α: Sound Scoped + Exact-PC + Optional Alpha-Renamed Query Cache
 * ============================================================================ */

final class QueryCache {
  private final case class CacheEntry(result: Boolean, fromCheck: Boolean, exactSat: Boolean)

  private final class ExactKey(
    val epoch: Long,
    val pcHash: Long,
    val pcSet: immutable.HashSet[Term],
    val goal: Term
  ) {
    override val hashCode: Int = {
      var h = (epoch ^ (epoch >>> 32)).toInt
      h = 31 * h + (pcHash ^ (pcHash >>> 32)).toInt
      h = 31 * h + goal.hashCode()
      h
    }
    override def equals(other: Any): Boolean = other match {
      case k: ExactKey =>
        this.epoch == k.epoch && this.pcHash == k.pcHash && this.goal == k.goal && this.pcSet == k.pcSet
      case _ => false
    }
  }

  private final case class AlphaKey(epoch: Long, goalStr: String, pcStrs: Vector[String])

  private val MaxExactEntries = 32768
  private val MaxAlphaEntries = 16384
  private val MaxAlphaPcSize = 48

  // Scoped monotone proven-true set (if proven true in an ancestor scope, still true in any child scope!)
  private var provenTrueStack: List[mutable.HashSet[Term]] = List(mutable.HashSet.empty)
  private var provenTrueEpoch: Long = -1L

  // Incremental exact PC representation synced with pushScope/popScope/assume
  private var pcXorHash: Long = 0L
  private var pcSet: immutable.HashSet[Term] = immutable.HashSet.empty
  private var pcStack: List[(Long, immutable.HashSet[Term])] = Nil

  private val exactMap = new mutable.HashMap[ExactKey, CacheEntry]()
  private val alphaMap = new mutable.HashMap[AlphaKey, CacheEntry]()
  private var lastMissedAlphaKey: Option[(Term, Long, Long, AlphaKey)] = None

  private def mixHash(h: Int): Long = {
    var x = h.toLong
    x ^= (x >>> 33)
    x *= 0xff51afd7ed558ccdL
    x ^= (x >>> 33)
    x
  }

  def reset(): Unit = {
    provenTrueStack = List(mutable.HashSet.empty)
    provenTrueEpoch = -1L
    pcXorHash = 0L
    pcSet = immutable.HashSet.empty
    pcStack = Nil
    exactMap.clear()
    alphaMap.clear()
    lastMissedAlphaKey = None
  }

  def rebuildFrom(assumptions: Iterable[Term]): Unit = {
    provenTrueStack = List(mutable.HashSet.empty)
    pcXorHash = 0L
    pcSet = immutable.HashSet.empty
    pcStack = Nil
    assumptions.foreach(addAssumption)
  }

  def pushScope(): Unit = {
    pcStack = (pcXorHash, pcSet) :: pcStack
    provenTrueStack = mutable.HashSet.empty[Term] :: provenTrueStack
  }

  def popScope(): Unit = {
    pcStack match {
      case (h, s) :: tail =>
        pcXorHash = h
        pcSet = s
        pcStack = tail
      case Nil =>
        pcXorHash = 0L
        pcSet = immutable.HashSet.empty
    }
    provenTrueStack match {
      case _ :: tail if tail.nonEmpty => provenTrueStack = tail
      case _ => provenTrueStack = List(mutable.HashSet.empty)
    }
  }

  def addAssumption(t: Term): Unit = {
    if (!pcSet.contains(t)) {
      pcSet = pcSet + t
      pcXorHash ^= mixHash(t.hashCode())
    }
  }

  private def ensureEpoch(epoch: Long): Unit = {
    if (provenTrueEpoch != epoch) {
      provenTrueEpoch = epoch
      provenTrueStack.foreach(_.clear())
    }
  }

  private def canServe(entry: CacheEntry, isCheck: Boolean, needsModel: Boolean): Boolean = {
    if (entry.result) true
    else if (SolverOpt.noUnknownReuse && !entry.exactSat) false
    else !needsModel && (!entry.fromCheck || isCheck)
  }

  /** Returns Some((result, hitKind, exactSat)) where hitKind is 0=scope, 1=exact, 2=alpha; or None on miss. */
  def lookup(goal: Term, epoch: Long, isCheck: Boolean, needsModel: Boolean): Option[(Boolean, Int, Boolean)] = {
    ensureEpoch(epoch)
    if (SolverOpt.cache) {
      // 1. Monotone ancestor scope proven-true lookup (O(depth))
      var cur = provenTrueStack
      while (cur.nonEmpty) {
        if (cur.head.contains(goal)) {
          return Some((true, 0, false))
        }
        cur = cur.tail
      }

      // 2. Exact full-PC cache lookup (O(1))
      val ek = new ExactKey(epoch, pcXorHash, pcSet, goal)
      exactMap.get(ek) match {
        case Some(entry) if canServe(entry, isCheck, needsModel) =>
          if (entry.result) provenTrueStack.head += goal
          return Some((entry.result, 1, entry.exactSat))
        case _ => ()
      }
    }

    // 3. Optional alpha-renamed full-PC cache lookup
    if (SolverOpt.alphaCache && pcSet.size <= MaxAlphaPcSize) {
      computeAlphaKey(goal, epoch) match {
        case Some(ak) =>
          alphaMap.get(ak) match {
            case Some(entry) if canServe(entry, isCheck, needsModel) =>
              if (SolverOpt.cache && entry.result) provenTrueStack.head += goal
              lastMissedAlphaKey = None
              return Some((entry.result, 2, entry.exactSat))
            case _ =>
              lastMissedAlphaKey = Some((goal, epoch, pcXorHash, ak))
          }
        case None =>
          lastMissedAlphaKey = None
      }
    } else {
      lastMissedAlphaKey = None
    }

    None
  }

  def store(goal: Term, epoch: Long, result: Boolean, isCheck: Boolean, exactSat: Boolean = false): Unit = {
    if (!result && !exactSat && SolverOpt.noUnknownReuse) return
    ensureEpoch(epoch)
    if (SolverOpt.cache) {
      if (result) {
        provenTrueStack.head += goal
      }
      if (exactMap.size >= MaxExactEntries) {
        exactMap.clear()
      }
      val ek = new ExactKey(epoch, pcXorHash, pcSet, goal)
      val prev = exactMap.get(ek)
      // Never overwrite a stronger entry (result=true, or fromCheck=false) with a weaker fromCheck=true false entry
      val shouldWrite = prev match {
        case None => true
        case Some(p) =>
          result || (!p.result && ((!isCheck && p.fromCheck) || (exactSat && !p.exactSat && (!isCheck || p.fromCheck))))
      }
      if (shouldWrite) {
        exactMap.put(ek, CacheEntry(result, fromCheck = isCheck, exactSat = exactSat))
      }
    }

    if (SolverOpt.alphaCache && pcSet.size <= MaxAlphaPcSize) {
      if (alphaMap.size >= MaxAlphaEntries) {
        alphaMap.clear()
      }
      val akOpt = lastMissedAlphaKey match {
        case Some((g, ep, ph, k)) if g == goal && ep == epoch && ph == pcXorHash => Some(k)
        case _ => computeAlphaKey(goal, epoch)
      }
      lastMissedAlphaKey = None
      akOpt.foreach { ak =>
        val prevA = alphaMap.get(ak)
        val shouldWriteA = prevA match {
          case None => true
          case Some(p) =>
            result || (!p.result && ((!isCheck && p.fromCheck) || (exactSat && !p.exactSat && (!isCheck || p.fromCheck))))
        }
        if (shouldWriteA) {
          alphaMap.put(ak, CacheEntry(result, fromCheck = isCheck, exactSat = exactSat))
        }
      }
    }
  }

  private def computeAlphaKey(goal: Term, epoch: Long): Option[AlphaKey] = {
    val freeMap = new mutable.HashMap[Var, Int]()
    var nextFreeId = 0
    var ok = true

    def renderTop(t: Term, bindNew: Boolean, sb: java.lang.StringBuilder): Unit = {
      // Bound variables live on a lexical scope stack with monotonic IDs per top-level term,
      // so nested Forall/Exists shadowing never collides and PC iteration order stays canonical.
      val boundScopes = new mutable.ArrayBuffer[mutable.HashMap[Var, Int]]()
      var nextBoundId = 0

      def lookupBound(v: Var): Int = {
        var i = boundScopes.length - 1
        while (i >= 0) {
          boundScopes(i).get(v) match {
            case Some(id) => return id
            case None => i -= 1
          }
        }
        -1
      }

      def renderSeq(ts: Seq[Term]): Unit = {
        val it = ts.iterator
        while (it.hasNext && ok) {
          render(it.next())
          if (it.hasNext) sb.append(',')
        }
      }

      def render(node: Term): Unit = {
        if (!ok) return
        node match {
          case v: Var =>
            val bid = lookupBound(v)
            if (bid >= 0) {
              sb.append("$B").append(bid).append(':').append(v.sort.id.name)
            } else {
              freeMap.get(v) match {
                case Some(id) =>
                  sb.append("$F").append(id).append(':').append(v.sort.id.name)
                  if (v.isWildcard) sb.append('W')
                case None =>
                  if (bindNew) {
                    val id = nextFreeId
                    nextFreeId += 1
                    freeMap.put(v, id)
                    sb.append("$F").append(id).append(':').append(v.sort.id.name)
                    if (v.isWildcard) sb.append('W')
                  } else {
                    sb.append("?(").append(v.sort.id.name).append(if (v.isWildcard) "W)" else ")")
                  }
              }
            }
          case IntLiteral(n) => sb.append('#').append(n.toString)
          case pl: PermLiteral => sb.append('P').append(pl.literal.toString)
          case True => sb.append('T')
          case False => sb.append('F')
          case Null => sb.append('N')
          case Unit => sb.append('_')
          case ZeroMask => sb.append("ZM")
          case PredZeroMask => sb.append("PZM")
          case sn: SeqNil => sb.append("SeqNil(").append(sn.elementsSort.id.name).append(')')
          case es: EmptySet => sb.append("EmptySet(").append(es.elementsSort.id.name).append(')')
          case em: EmptyMultiset => sb.append("EmptyMSet(").append(em.elementsSort.id.name).append(')')
          case em: EmptyMap =>
            sb.append("EmptyMap(").append(em.keySort.id.name).append(',').append(em.valueSort.id.name).append(')')
          case sw: SortWrapper =>
            sb.append("SW(").append(sw.to.id.name).append(',')
            render(sw.t)
            sb.append(')')
          case d: Distinct =>
            sb.append("Distinct(")
            val names = d.ts.map(_.id.name).toSeq.sorted
            val it = names.iterator
            while (it.hasNext) {
              sb.append(it.next())
              if (it.hasNext) sb.append(',')
            }
            sb.append(')')
          case l: Lookup =>
            sb.append("Lookup(").append(l.field).append(',')
            render(l.fvf); sb.append(','); render(l.at); sb.append(')')
          case pl: PermLookup =>
            sb.append("PermLookup(").append(pl.field).append(',')
            render(pl.pm); sb.append(','); render(pl.at); sb.append(')')
          case ft: FieldTrigger =>
            sb.append("FieldTrigger(").append(ft.field).append(',')
            render(ft.fvf); sb.append(','); render(ft.at); sb.append(')')
          case dom: Domain =>
            sb.append("Domain(").append(dom.field).append(',')
            render(dom.fvf); sb.append(')')
          case pl: PredicateLookup =>
            sb.append("PredLookup(").append(pl.predname).append(',')
            render(pl.psf)
            if (pl.args.nonEmpty) { sb.append(','); renderSeq(pl.args) }
            sb.append(')')
          case ppl: PredicatePermLookup =>
            sb.append("PredPermLookup(").append(ppl.predname).append(',')
            render(ppl.pm)
            if (ppl.args.nonEmpty) { sb.append(','); renderSeq(ppl.args) }
            sb.append(')')
          case pt: PredicateTrigger =>
            sb.append("PredTrigger(").append(pt.predname).append(',')
            render(pt.psf)
            if (pt.args.nonEmpty) { sb.append(','); renderSeq(pt.args) }
            sb.append(')')
          case pd: PredicateDomain =>
            sb.append("PredDomain(").append(pd.predname).append(',')
            render(pd.psf); sb.append(')')
          case app: App =>
            sb.append('A').append(app.applicable.id.name).append(':').append(app.sort.id.name).append('(')
            renderSeq(app.args)
            sb.append(')')
          case q: Quantification =>
            sb.append('Q').append(q.q.fullName).append('[')
            val scope = new mutable.HashMap[Var, Int]()
            var first = true
            q.vars.foreach { v =>
              if (!first) sb.append(',')
              first = false
              val bid = nextBoundId
              nextBoundId += 1
              scope.put(v, bid)
              sb.append(bid).append(':').append(v.sort.id.name)
            }
            boundScopes += scope
            sb.append("](")
            render(q.body)
            if (q.triggers.nonEmpty) {
              sb.append("|T[")
              val tit = q.triggers.iterator
              while (tit.hasNext && ok) {
                sb.append('{')
                renderSeq(tit.next().p)
                sb.append('}')
                if (tit.hasNext) sb.append(',')
              }
              sb.append(']')
            }
            sb.append(')')
            boundScopes.remove(boundScopes.length - 1)
          case _: BinaryOp[_] | _: UnaryOp[_] | _: Ite | _: And | _: Or |
               _: FractionPerm | _: IsValidPermVal | _: IsReadPermVar |
               _: SeqRanged | _: SeqSingleton | _: SeqUpdate | _: MapUpdate |
               _: SingletonSet | _: SingletonMultiset | _: MagicWandSnapshot |
               _: HeapLookup | _: HeapUpdate | _: IdenticalOnKnownLocations |
               _: GoodMask | _: MaskSum | _: MaskDiff | _: MaskAdd |
               _: MergeHeaps | _: HeapsOverlap =>
            sb.append(node.getClass.getSimpleName).append(':').append(node.sort.id.name).append('(')
            renderSeq(node.subterms)
            sb.append(')')
          case _ =>
            ok = false
        }
      }

      render(t)
    }

    // 1. Canonicalise goal first, binding its variables in DFS order
    val gsb = new java.lang.StringBuilder(64)
    renderTop(goal, bindNew = true, gsb)
    if (!ok) return None
    val goalStr = gsb.toString

    // 2. Sort PC assumptions by their skeleton (using already-bound goal vars, "?" for unbound)
    val withSkel = pcSet.toArray.map { a =>
      val ssb = new java.lang.StringBuilder(48)
      renderTop(a, bindNew = false, ssb)
      (ssb.toString, a)
    }
    if (!ok) return None
    java.util.Arrays.sort(withSkel, new java.util.Comparator[(String, Term)] {
      override def compare(x: (String, Term), y: (String, Term)): Int = x._1.compareTo(y._1)
    })

    // 3. Render sorted PC assumptions while binding remaining variables deterministically
    val pcBuilder = Vector.newBuilder[String]
    var i = 0
    while (i < withSkel.length) {
      val asb = new java.lang.StringBuilder(48)
      renderTop(withSkel(i)._2, bindNew = true, asb)
      if (!ok) return None
      pcBuilder += asb.toString
      i += 1
    }

    Some(AlphaKey(epoch, goalStr, pcBuilder.result()))
  }
}

/* ============================================================================
 * Optional Query-Shape Profiler (only active when VIPER_PROFILE_QUERIES=1)
 * ============================================================================ */

object QueryProfiler {
  final class CatStats {
    var total: Long = 0L
    var unsat: Long = 0L
    var sat: Long = 0L
    var checkCount: Long = 0L
    var assertCount: Long = 0L
    var timeNs: Long = 0L
    var unsatTimeNs: Long = 0L
    var satTimeNs: Long = 0L
    var groundCount: Long = 0L
    var pcLe48Count: Long = 0L
    var pcGt48Count: Long = 0L
  }

  private val cats = new mutable.HashMap[String, CatStats]()
  private val samples = new mutable.ArrayBuffer[(Long, String, Boolean, Boolean, Int, String)]()
  private var smokeCount: Long = 0L
  private var smokeUnsat: Long = 0L
  private var smokeTimeNs: Long = 0L

  def reset(): Unit = this.synchronized {
    cats.clear()
    samples.clear()
    smokeCount = 0L
    smokeUnsat = 0L
    smokeTimeNs = 0L
  }

  private def containsQuant(t: Term, depth: Int = 0): Boolean = {
    if (depth > 8) false
    else t match {
      case _: Quantification => true
      case _: Literal | _: Var => false
      case _ => t.subterms.exists(containsQuant(_, depth + 1))
    }
  }

  private def containsKind(t: Term, depth: Int = 0): String = {
    if (depth > 8) return ""
    t match {
      case _: SeqTerm | _: SeqLength | _: SeqAt | _: SeqIn | _: SeqInTrigger => "seq"
      case _: SetTerm | _: SetIn | _: SetCardinality | _: SetSubset | _: SetDisjoint => "set"
      case _: MapTerm | _: MapLookup | _: MapCardinality | _: MapDomain | _: MapRange => "map"
      case _: MultisetTerm | _: MultisetCount | _: MultisetCardinality | _: MultisetSubset => "mset"
      case _: Quantification => "quant"
      case _: Literal | _: Var => ""
      case _ =>
        val it = t.subterms.iterator
        while (it.hasNext) {
          val k = containsKind(it.next(), depth + 1)
          if (k.nonEmpty) return k
        }
        ""
    }
  }

  def classify(t: Term): String = t match {
    case _: PermLess | _: PermAtMost | _: IsValidPermVal | _: IsReadPermVar => "perm_cmp"
    case Less(a, _) if a.sort == sorts.Perm => "perm_cmp"
    case AtMost(a, _) if a.sort == sorts.Perm => "perm_cmp"
    case Greater(a, _) if a.sort == sorts.Perm => "perm_cmp"
    case AtLeast(a, _) if a.sort == sorts.Perm => "perm_cmp"
    case Not(_: PermLess | _: PermAtMost) => "perm_cmp"
    case Equals(a, _) if a.sort == sorts.Perm => "perm_eq"
    case Not(Equals(a, _)) if a.sort == sorts.Perm => "perm_eq"
    case _: Quantification => "quant"
    case _ =>
      val deep = containsKind(t, 0)
      if (deep.nonEmpty) deep
      else t match {
        case Less(a, _) if a.sort == sorts.Int => "int_cmp"
        case AtMost(a, _) if a.sort == sorts.Int => "int_cmp"
        case Greater(a, _) if a.sort == sorts.Int => "int_cmp"
        case AtLeast(a, _) if a.sort == sorts.Int => "int_cmp"
        case Not(Less(a, _)) if a.sort == sorts.Int => "int_cmp"
        case Not(AtMost(a, _)) if a.sort == sorts.Int => "int_cmp"
        case Not(Greater(a, _)) if a.sort == sorts.Int => "int_cmp"
        case Not(AtLeast(a, _)) if a.sort == sorts.Int => "int_cmp"
        case Equals(a, _) if a.sort == sorts.Int => "int_eq"
        case Not(Equals(a, _)) if a.sort == sorts.Int => "int_eq"
        case Equals(a, _) if a.sort == sorts.Ref => "ref_eq"
        case Not(Equals(a, _)) if a.sort == sorts.Ref => "ref_eq"
        case _: App | Not(_: App) => "app_pred"
        case Equals(_, _) | Not(Equals(_, _)) => "other_eq"
        case _: And | _: Or | _: Implies | _: Iff | _: Ite | _: Not => "bool_comb"
        case _ => "other"
      }
  }

  def recordQuery(goal: Term, isCheck: Boolean, result: Boolean, elapsedNs: Long, pcSize: Int): Unit = this.synchronized {
    val cat = classify(goal)
    val cs = cats.getOrElseUpdate(cat, new CatStats())
    cs.total += 1
    if (result) { cs.unsat += 1; cs.unsatTimeNs += elapsedNs }
    else { cs.sat += 1; cs.satTimeNs += elapsedNs }
    if (isCheck) cs.checkCount += 1 else cs.assertCount += 1
    cs.timeNs += elapsedNs
    if (!containsQuant(goal)) cs.groundCount += 1
    if (pcSize <= 48) cs.pcLe48Count += 1 else cs.pcGt48Count += 1
    if (samples.length < 4000) {
      val s = goal.toString
      val trimmed = if (s.length > 160) s.substring(0, 160) + "..." else s
      samples += ((elapsedNs, cat, isCheck, result, pcSize, trimmed))
    }
  }

  def recordSmoke(result: Boolean, elapsedNs: Long): Unit = this.synchronized {
    smokeCount += 1
    if (result) smokeUnsat += 1
    smokeTimeNs += elapsedNs
  }

  private def esc(s: String): String =
    s.replace("\\", "\\\\").replace("\"", "\\\"").replace("\n", " ").replace("\r", " ")

  def dumpToFile(path: String): Unit = this.synchronized {
    val sb = new java.lang.StringBuilder(4096)
    sb.append("{\n  \"smoke\": {\"count\": ").append(smokeCount)
      .append(", \"unsat\": ").append(smokeUnsat)
      .append(", \"time_ms\": ").append(f"${smokeTimeNs / 1e6}%.3f").append("},\n")
    sb.append("  \"categories\": {\n")
    val entries = cats.toSeq.sortBy(-_._2.timeNs)
    entries.zipWithIndex.foreach { case ((k, v), idx) =>
      sb.append(s"""    "$k": {"total": ${v.total}, "unsat": ${v.unsat}, "sat": ${v.sat}, "check": ${v.checkCount}, "assert": ${v.assertCount}, "ground": ${v.groundCount}, "pc_le48": ${v.pcLe48Count}, "pc_gt48": ${v.pcGt48Count}, "time_ms": ${f"${v.timeNs / 1e6}%.3f"}, "unsat_ms": ${f"${v.unsatTimeNs / 1e6}%.3f"}, "sat_ms": ${f"${v.satTimeNs / 1e6}%.3f"}}""")
      if (idx + 1 < entries.length) sb.append(",")
      sb.append("\n")
    }
    sb.append("  },\n  \"top_slowest\": [\n")
    val top = samples.sortBy(-_._1).take(60)
    top.zipWithIndex.foreach { case ((ns, cat, isCheck, res, pcSz, txt), idx) =>
      sb.append(s"""    {"ms": ${f"${ns / 1e6}%.3f"}, "cat": "$cat", "is_check": $isCheck, "result": $res, "pc_size": $pcSz, "goal": "${esc(txt)}"}""")
      if (idx + 1 < top.length) sb.append(",")
      sb.append("\n")
    }
    sb.append("  ],\n  \"perm_samples\": [\n")
    val perms = samples.filter(_._2.startsWith("perm_")).sortBy(-_._1).take(40)
    perms.zipWithIndex.foreach { case ((ns, cat, isCheck, res, pcSz, txt), idx) =>
      sb.append(s"""    {"ms": ${f"${ns / 1e6}%.3f"}, "cat": "$cat", "is_check": $isCheck, "result": $res, "pc_size": $pcSz, "goal": "${esc(txt)}"}""")
      if (idx + 1 < perms.length) sb.append(",")
      sb.append("\n")
    }
    sb.append("  ]\n}\n")
    val bw = new BufferedWriter(new FileWriter(path))
    try bw.write(sb.toString)
    finally bw.close()
  }
}
