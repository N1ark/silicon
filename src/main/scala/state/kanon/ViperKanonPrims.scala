// Host primitives and Scala extractors bridging Kanon-generated rules to Silicon's Term hierarchy.
package viper.silicon.state.terms

import viper.silicon.decider.{SolverOpt, SolverOptStats, TermOptHelpers}

object ViperKanonPrims {
  val v_true: Term = True
  val v_false: Term = False

  @inline def sort_by_tag(l: List[Term]): List[Term] =
    l.sortWith((a, b) => TermOptHelpers.termOrder(a, b) < 0)

  @inline def canonTagLe(a: Term, b: Term): Boolean = {
    if (SolverOpt.canon && !SolverOpt.inQuantifier &&
        !TermOptHelpers.hasTriggerableApp(a) && !TermOptHelpers.hasTriggerableApp(b) &&
        TermOptHelpers.termOrder(a, b) > 0) {
      SolverOptStats.canonSwaps.incrementAndGet()
      false
    } else true
  }

  /** Total SMT-LIB Euclidean modulo (matches Zarith Z.erem / Lean Int.emod):
    * for y != 0, 0 <= emod(x, y) < |y|; for y == 0, emod(x, 0) = x. */
  @inline def emod(x: BigInt, y: BigInt): BigInt = {
    if (y == 0) x
    else {
      val ay = y.abs
      val r = x % ay
      if (r < 0) r + ay else r
    }
  }

  /** Total SMT-LIB Euclidean division (matches Zarith Z.ediv / Lean Int.ediv):
    * for y != 0, ediv(x, y) * y + emod(x, y) = x; for y == 0, ediv(x, 0) = 0. */
  @inline def ediv(x: BigInt, y: BigInt): BigInt = {
    if (y == 0) BigInt(0)
    else (x - emod(x, y)) / y
  }

  /** Total truncating division toward zero (matches Zarith Z.div / Lean Int.tdiv). */
  @inline def tdiv(x: BigInt, y: BigInt): BigInt = {
    if (y == 0) BigInt(0)
    else x / y
  }
}

object KanonAnd2 {
  def apply(a: Term, b: Term): Term = And(a, b)
  def unapply(t: Term): Option[(Term, Term)] = t match {
    case And(Seq(a, b)) => Some((a, b))
    case _ => None
  }
}

object KanonOr2 {
  def apply(a: Term, b: Term): Term = Or(a, b)
  def unapply(t: Term): Option[(Term, Term)] = t match {
    case Or(Seq(a, b)) => Some((a, b))
    case _ => None
  }
}

object KanonDistinct {
  def apply(ts: List[Term]): Term =
    Distinct(ts.collect { case s: DomainFun => s }.toSet)
  def unapply(t: Term): Option[List[Term]] = None
}

object KanonVar {
  def unapply(t: Term): Option[String] = t match {
    case v: Var => Some(v.id.name)
    case _ => None
  }
}

object KanonEq {
  def apply(a: Term, b: Term): Term = Equals(a, b)
  def unapply(t: Term): Option[(Term, Term)] = t match {
    case BuiltinEquals(a, b) => Some((a, b))
    case CustomEquals(a, b) => Some((a, b))
    case _ => None
  }
}
