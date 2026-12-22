// Targeted trigger-safe solver-layer domains & caches for Viper / Silicon:
//   1. PermDomain      (VIPER_OPT_PERM=1)       — relational & affine Perm bounds/diffs
//   2. GroundCoiEngine (VIPER_OPT_GROUND_COI=1) — cross-domain subst, O(1) hypothetical Implies/Or discharge,
//                                                  ground modus ponens, and unbounded-PC monotone subset/superset cache
//   3. CexModelCache   (VIPER_OPT_CEX=1)        — sound SAT-monotonicity + lightweight (get-value) model evaluation
package viper.silicon.decider

import scala.collection.immutable
import scala.collection.mutable
import viper.silicon.common.collections.immutable.InsertionOrderedSet
import viper.silicon.state.terms._
import viper.silver.utility.Common.Rational

/* ============================================================================
 * 1. VIPER_OPT_PERM: Relational & Affine Permission (Perm) Domain
 * ============================================================================ */

final case class PermDiff(bound: Rational, strict: Boolean) {
  def isTighterThan(other: PermDiff): Boolean =
    bound < other.bound || (bound == other.bound && strict && !other.strict)
}

final case class PermAffine(const: Rational, coeffs: Map[Term, Rational]) {
  def isConstant: Boolean = coeffs.isEmpty
  def unary_- : PermAffine = PermAffine(-const, coeffs.view.mapValues(-_).toMap)
  def +(other: PermAffine): PermAffine = {
    var m = coeffs
    other.coeffs.foreach { case (k, v) =>
      val nv = m.getOrElse(k, Rational.zero) + v
      if (nv == Rational.zero) m = m - k else m = m.updated(k, nv)
    }
    PermAffine(const + other.const, m)
  }
  def -(other: PermAffine): PermAffine = this + (-other)
  def scale(r: Rational): PermAffine = {
    if (r == Rational.zero) PermAffine.Zero
    else PermAffine(const * r, coeffs.view.mapValues(_ * r).toMap)
  }
}

object PermAffine {
  val Zero: PermAffine = PermAffine(Rational.zero, Map.empty)
  def const(r: Rational): PermAffine = PermAffine(r, Map.empty)
  def atom(t: Term): PermAffine = PermAffine(Rational.zero, Map(t -> Rational.one))

  def fromTerm(t: Term, depth: Int = 0): PermAffine = {
    if (depth > 6) return atom(t)
    t match {
      case pl: PermLiteral => const(pl.literal)
      case FractionPerm(IntLiteral(n), IntLiteral(d)) if d != 0 => const(Rational(n, d))
      case PermPlus(a, b) => fromTerm(a, depth + 1) + fromTerm(b, depth + 1)
      case PermMinus(a, b) => fromTerm(a, depth + 1) - fromTerm(b, depth + 1)
      case PermNegation(a) => -fromTerm(a, depth + 1)
      case PermTimes(pl: PermLiteral, b) => fromTerm(b, depth + 1).scale(pl.literal)
      case PermTimes(a, pl: PermLiteral) => fromTerm(a, depth + 1).scale(pl.literal)
      case IntPermTimes(IntLiteral(c), b) => fromTerm(b, depth + 1).scale(Rational(c, BigInt(1)))
      case PermIntDiv(a, IntLiteral(c)) if c != 0 => fromTerm(a, depth + 1).scale(Rational(BigInt(1), c))
      case _ => atom(t)
    }
  }
}

final class PermDomain {
  private final case class State(
    bounds: Map[Term, PermInterval],
    // diffs((a, b)) = PermDiff(c, strict) means a - b <= c (or < c if strict)
    diffs: Map[(Term, Term), PermDiff],
    // sumUpper holds (x, y, c, strict) meaning x + y <= c (or < c)
    sumUpper: List[(Term, Term, Rational, Boolean)],
    // shifts(a) = (b, k) means a == b + k
    shifts: Map[Term, (Term, Rational)],
    contradictory: Boolean
  )

  private val emptyState = State(Map.empty, Map.empty, Nil, Map.empty, contradictory = false)
  private var cur: State = emptyState
  private var stack: List[State] = Nil
  // Global function-return permission bounds learned from global axioms (e.g. `function read$(): Perm ensures none < result && result < write`)
  private val funBounds = new mutable.HashMap[String, PermInterval]()
  // Optional cross-domain condition oracle (wired by Decider for Ite evaluation)
  private var condEntailsFn: Term => Boolean = _ => false
  private var condContradictsFn: Term => Boolean = _ => false

  def setConditionOracle(entailsFn: Term => Boolean, contradictsFn: Term => Boolean): Unit = {
    condEntailsFn = entailsFn
    condContradictsFn = contradictsFn
  }

  def reset(): Unit = {
    cur = emptyState
    stack = Nil
    funBounds.clear()
  }

  private def tightenFunBound(fname: String, iv: PermInterval): Unit = {
    val prev = funBounds.getOrElse(fname, PermInterval.Top)
    val merged = prev.meet(iv)
    if (!merged.isEmpty) funBounds.put(fname, merged)
  }

  /** Learn universal return-value bounds of Perm-sorted functions from global axioms (depth 0). */
  def learnGlobalAxiom(term: Term): Unit = {
    def isUniversalDistinctVarArgs(args: Seq[Term], qvars: Set[Var]): Boolean = {
      val seen = new mutable.HashSet[Var]()
      var i = 0
      while (i < args.length) {
        args(i) match {
          case v: Var if qvars.contains(v) && seen.add(v) => ()
          case _ => return false
        }
        i += 1
      }
      true
    }

    def extractFromBody(body: Term, qvars: Set[Var], depth: Int): Unit = {
      if (depth > 6) return
      body match {
        case and: And => and.ts.foreach(extractFromBody(_, qvars, depth + 1))
        case PermLess(pl: PermLiteral, app: App) if app.sort == sorts.Perm && isUniversalDistinctVarArgs(app.args, qvars) =>
          tightenFunBound(app.applicable.id.name, PermInterval.gt(pl.literal))
        case PermLess(app: App, pl: PermLiteral) if app.sort == sorts.Perm && isUniversalDistinctVarArgs(app.args, qvars) =>
          tightenFunBound(app.applicable.id.name, PermInterval.lt(pl.literal))
        case PermAtMost(pl: PermLiteral, app: App) if app.sort == sorts.Perm && isUniversalDistinctVarArgs(app.args, qvars) =>
          tightenFunBound(app.applicable.id.name, PermInterval.ge(pl.literal))
        case PermAtMost(app: App, pl: PermLiteral) if app.sort == sorts.Perm && isUniversalDistinctVarArgs(app.args, qvars) =>
          tightenFunBound(app.applicable.id.name, PermInterval.le(pl.literal))
        case _ => ()
      }
    }
    term match {
      case q: Quantification if q.q == Forall && q.vars.distinct.size == q.vars.size =>
        extractFromBody(q.body, q.vars.toSet, 0)
      case _: Quantification => ()
      case _ => extractFromBody(term, Set.empty, 0)
    }
  }

  def pushScope(): Unit = {
    stack = cur :: stack
  }

  def popScope(): Unit = {
    stack match {
      case h :: t => cur = h; stack = t
      case Nil => cur = emptyState
    }
  }

  def isContradictory: Boolean = cur.contradictory

  private def tighten(t: Term, iv: PermInterval, propDepth: Int = 0): Unit = {
    if (cur.contradictory) return
    val prev = cur.bounds.getOrElse(t, PermInterval.Top)
    val merged = prev.meet(iv)
    if (merged.isEmpty) {
      cur = cur.copy(contradictory = true)
    } else if (merged != prev) {
      cur = cur.copy(bounds = cur.bounds.updated(t, merged))
      if (propDepth < 2 && cur.sumUpper.nonEmpty) {
        val snap = cur.sumUpper
        snap.foreach { case (x, y, hi, strict) =>
          if (!cur.contradictory) {
            if (x == t && merged.lo.isDefined) {
              tighten(y, PermInterval(None, loStrict = false, Some(hi - merged.lo.get), strict || merged.loStrict), propDepth + 1)
            } else if (y == t && merged.lo.isDefined) {
              tighten(x, PermInterval(None, loStrict = false, Some(hi - merged.lo.get), strict || merged.loStrict), propDepth + 1)
            }
          }
        }
      }
      // Propagate through shifts: if t == base + k, tighten base
      if (propDepth < 2) {
        cur.shifts.get(t).foreach { case (base, k) =>
          if (!cur.contradictory) {
            val baseIv = PermInterval(merged.lo.map(_ - k), merged.loStrict, merged.hi.map(_ - k), merged.hiStrict)
            tighten(base, baseIv, propDepth + 1)
          }
        }
      }
    }
  }

  private def addDiff(a: Term, b: Term, c: Rational, strict: Boolean): Unit = {
    if (cur.contradictory || cur.diffs.size > 512) return
    if (a == b) {
      if (c < Rational.zero || (c == Rational.zero && strict)) {
        cur = cur.copy(contradictory = true)
      }
      return
    }
    val key = (a, b)
    val nd = PermDiff(c, strict)
    cur.diffs.get(key) match {
      case Some(old) if !nd.isTighterThan(old) => return
      case _ => ()
    }
    // Check direct opposite (b, a): a - b <= c and b - a <= d => 0 <= c + d
    cur.diffs.get((b, a)) match {
      case Some(opp) =>
        val sum = c + opp.bound
        if (sum < Rational.zero || (sum == Rational.zero && (strict || opp.strict))) {
          cur = cur.copy(contradictory = true)
          return
        }
      case None => ()
    }
    cur = cur.copy(diffs = cur.diffs.updated(key, nd))
    // Propagate interval bounds: a <= b + c and b >= a - c
    val ia = evalPerm(a, 0)
    val ib = evalPerm(b, 0)
    ib.hi.foreach(hb => tighten(a, PermInterval(None, loStrict = false, Some(hb + c), strict || ib.hiStrict)))
    ia.lo.foreach(la => tighten(b, PermInterval(Some(la - c), strict || ia.loStrict, None, hiStrict = false)))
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

      case PermLess(a, b) => assumeLe(a, b, strict = true)
      case PermAtMost(a, b) => assumeLe(a, b, strict = false)
      case Less(a, b) if a.sort == sorts.Perm => assumeLe(a, b, strict = true)
      case AtMost(a, b) if a.sort == sorts.Perm => assumeLe(a, b, strict = false)
      case Greater(a, b) if a.sort == sorts.Perm => assumeLe(b, a, strict = true)
      case AtLeast(a, b) if a.sort == sorts.Perm => assumeLe(b, a, strict = false)
      case Not(PermLess(a, b)) => assumeLe(b, a, strict = false)
      case Not(PermAtMost(a, b)) => assumeLe(b, a, strict = true)
      case Not(Less(a, b)) if a.sort == sorts.Perm => assumeLe(b, a, strict = false)
      case Not(AtMost(a, b)) if a.sort == sorts.Perm => assumeLe(b, a, strict = true)

      case Equals(a, b) if a.sort == sorts.Perm => assumeEq(a, b)
      case IsValidPermVal(p) => assumeLe(NoPerm, p, strict = false)
      case IsReadPermVar(v) => assumeLe(NoPerm, v, strict = true)

      case Implies(a, b) if entails(a, 0) => assumeRec(b, depth + 1)

      case _ => ()
    }
  }

  /** Assumes a <= b (or a < b if strict), i.e., (a - b) <= 0. */
  private def assumeLe(a: Term, b: Term, strict: Boolean): Unit = {
    val diff = PermAffine.fromTerm(a) - PermAffine.fromTerm(b)
    assumeAffineLeZero(diff, strict)
  }

  /** Assumes aff <= 0 (or aff < 0 if strict). */
  private def assumeAffineLeZero(aff: PermAffine, strict: Boolean): Unit = {
    if (cur.contradictory) return
    val n = aff.coeffs.size
    if (n == 0) {
      if (aff.const > Rational.zero || (aff.const == Rational.zero && strict)) {
        cur = cur.copy(contradictory = true)
      }
    } else if (n == 1) {
      val (x, k) = aff.coeffs.head
      // k*x + const <= 0  <=>  k*x <= -const
      val rhs = -aff.const / k
      if (k > Rational.zero) {
        tighten(x, PermInterval(None, loStrict = false, Some(rhs), strict))
      } else {
        tighten(x, PermInterval(Some(rhs), strict, None, hiStrict = false))
      }
    } else if (n == 2) {
      val it = aff.coeffs.iterator
      val (x, kx) = it.next()
      val (y, ky) = it.next()
      if (kx == -ky) {
        // kx*(x - y) + const <= 0
        if (kx > Rational.zero) {
          addDiff(x, y, -aff.const / kx, strict)
        } else {
          addDiff(y, x, aff.const / kx, strict)
        }
      } else if (kx > Rational.zero && ky > Rational.zero && kx == ky) {
        // kx*(x + y) + const <= 0  <=>  x + y <= -const / kx
        val hi = -aff.const / kx
        if (cur.sumUpper.length < 48) {
          cur = cur.copy(sumUpper = (x, y, hi, strict) :: cur.sumUpper)
        }
        val ix = evalPerm(x, 0)
        val iy = evalPerm(y, 0)
        iy.lo.foreach(yl => tighten(x, PermInterval(None, loStrict = false, Some(hi - yl), strict || iy.loStrict)))
        ix.lo.foreach(xl => tighten(y, PermInterval(None, loStrict = false, Some(hi - xl), strict || ix.loStrict)))
      }
    }
  }

  private def assumeEq(a: Term, b: Term): Unit = {
    val diff = PermAffine.fromTerm(a) - PermAffine.fromTerm(b)
    assumeAffineLeZero(diff, strict = false)
    assumeAffineLeZero(-diff, strict = false)
    if (diff.coeffs.size == 2 && cur.shifts.size < 128) {
      val it = diff.coeffs.iterator
      val (x, kx) = it.next()
      val (y, ky) = it.next()
      if (kx == -ky && x != y) {
        // kx*(x - y) + const == 0  <=>  x == y - const/kx
        val k = -diff.const / kx
        if (!cur.shifts.contains(x)) {
          cur = cur.copy(shifts = cur.shifts.updated(x, (y, k)))
        }
      }
    }
  }

  def evalPerm(t: Term, depth: Int = 0): PermInterval = {
    val direct = cur.bounds.get(t)
    if (depth > 6) return direct.getOrElse(PermInterval.Top)
    val shifted = cur.shifts.get(t).map { case (base, k) =>
      evalPerm(base, depth + 1).add(PermInterval.point(k))
    }
    val computed = t match {
      case pl: PermLiteral => PermInterval.point(pl.literal)
      case FractionPerm(IntLiteral(n), IntLiteral(d)) if d != 0 => PermInterval.point(Rational(n, d))
      case PermPlus(a, b) => evalPerm(a, depth + 1).add(evalPerm(b, depth + 1))
      case PermMinus(a, b) => evalPerm(a, depth + 1).sub(evalPerm(b, depth + 1))
      case PermNegation(a) => evalPerm(a, depth + 1).scaleNonNeg(Rational(BigInt(-1), BigInt(1)))
      case PermTimes(pl: PermLiteral, b) => evalPerm(b, depth + 1).scaleNonNeg(pl.literal)
      case PermTimes(a, pl: PermLiteral) => evalPerm(a, depth + 1).scaleNonNeg(pl.literal)
      case PermTimes(a, b) =>
        val ia = evalPerm(a, depth + 1)
        val ib = evalPerm(b, depth + 1)
        val aNonNeg = ia.lo.exists(_ >= Rational.zero)
        val bNonNeg = ib.lo.exists(_ >= Rational.zero)
        if (aNonNeg && bNonNeg) {
          val (lo, loS) =
            if (ia.lo.get > Rational.zero && ib.lo.get > Rational.zero)
              (Some(ia.lo.get * ib.lo.get), ia.loStrict || ib.loStrict)
            else if (ia.lo.get == Rational.zero && ib.lo.get == Rational.zero)
              (Some(Rational.zero), ia.loStrict && ib.loStrict)
            else if (ia.lo.get > Rational.zero)
              (Some(Rational.zero), ib.loStrict)
            else
              (Some(Rational.zero), ia.loStrict)
          val (hi, hiS) = (ia.hi, ib.hi) match {
            case (Some(ha), Some(hb)) =>
              val prod = ha * hb
              val strict = (ha > Rational.zero && hb > Rational.zero && (ia.hiStrict || ib.hiStrict)) ||
                (ha == Rational.zero && ia.hiStrict && hb > Rational.zero) ||
                (hb == Rational.zero && ib.hiStrict && ha > Rational.zero)
              (Some(prod), strict)
            case _ => (None, false)
          }
          PermInterval(lo, loS, hi, hiS)
        } else PermInterval.Top
      case IntPermTimes(IntLiteral(c), b) =>
        evalPerm(b, depth + 1).scaleNonNeg(Rational(c, BigInt(1)))
      case PermIntDiv(a, IntLiteral(c)) if c != 0 =>
        evalPerm(a, depth + 1).scaleNonNeg(Rational(BigInt(1), c))
      case PermMin(a, b) =>
        val ia = evalPerm(a, depth + 1)
        val ib = evalPerm(b, depth + 1)
        val (nl, nls) = (ia.lo, ib.lo) match {
          case (Some(l1), Some(l2)) =>
            if (l1 < l2) (Some(l1), ia.loStrict)
            else if (l2 < l1) (Some(l2), ib.loStrict)
            else (Some(l1), ia.loStrict && ib.loStrict)
          case _ => (None, false)
        }
        val (nh, nhs) = (ia.hi, ib.hi) match {
          case (Some(h1), Some(h2)) =>
            if (h1 < h2) (Some(h1), ia.hiStrict)
            else if (h2 < h1) (Some(h2), ib.hiStrict)
            else (Some(h1), ia.hiStrict || ib.hiStrict)
          case (Some(h1), None) => (Some(h1), ia.hiStrict)
          case (None, Some(h2)) => (Some(h2), ib.hiStrict)
          case _ => (None, false)
        }
        PermInterval(nl, nls, nh, nhs)
      case Ite(cond, a, b) =>
        if (entails(cond, depth + 1) || condEntailsFn(cond)) evalPerm(a, depth + 1)
        else if (contradicts(cond, depth + 1) || condContradictsFn(cond)) evalPerm(b, depth + 1)
        else evalPerm(a, depth + 1).join(evalPerm(b, depth + 1))
      case app: App if app.sort == sorts.Perm =>
        funBounds.getOrElse(app.applicable.id.name, PermInterval.Top)
      case _ => PermInterval.Top
    }
    val wDirect = direct match {
      case Some(d) => d.meet(computed)
      case None => computed
    }
    shifted match {
      case Some(s) => wDirect.meet(s)
      case None => wDirect
    }
  }

  /** Checks if a - b <= c (or < c if strict) via direct diffs, 1-hop diffs, or structural PermMin/PermTimes rules. */
  private def entailsDiff(a: Term, b: Term, c: Rational, strict: Boolean, depth: Int): Boolean = {
    if (a == b) return c > Rational.zero || (c == Rational.zero && !strict)
    // Direct diff lookup
    cur.diffs.get((a, b)) match {
      case Some(d) =>
        if (d.bound < c || (d.bound == c && (!strict || d.strict))) return true
      case None => ()
    }
    // Structural PermMin dominance: PermMin(x, y) <= x and PermMin(x, y) <= y
    if (c >= Rational.zero && !strict) {
      a match {
        case PermMin(x, y) if x == b || y == b => return true
        case _ => ()
      }
    }
    // Structural PermMin when comparing PermMin(x, y) with arbitrary b: if x <= b + c or y <= b + c then min(x,y) <= b + c
    if (depth < 4) {
      a match {
        case PermMin(x, y) =>
          if (entailsDiff(x, b, c, strict, depth + 1) || entailsDiff(y, b, c, strict, depth + 1)) return true
        case _ => ()
      }
      b match {
        case PermMin(x, y) =>
          if (entailsDiff(a, x, c, strict, depth + 1) && entailsDiff(a, y, c, strict, depth + 1)) return true
        case _ => ()
      }
    }
    // Structural PermTimes dominance: 0 <= b <= 1 && 0 <= x => x * b <= x
    if (c >= Rational.zero) {
      a match {
        case PermTimes(x, y) if x == b =>
          val ix = evalPerm(x, depth + 1); val iy = evalPerm(y, depth + 1)
          if (!strict && ix.lo.exists(_ >= Rational.zero) && iy.hi.exists(_ <= Rational.one)) return true
          if (strict && ((ix.lo.exists(_ > Rational.zero) || (ix.lo.contains(Rational.zero) && ix.loStrict)) &&
              (iy.hi.exists(_ < Rational.one) || (iy.hi.contains(Rational.one) && iy.hiStrict)))) return true
        case PermTimes(y, x) if x == b =>
          val ix = evalPerm(x, depth + 1); val iy = evalPerm(y, depth + 1)
          if (!strict && ix.lo.exists(_ >= Rational.zero) && iy.hi.exists(_ <= Rational.one)) return true
          if (strict && ((ix.lo.exists(_ > Rational.zero) || (ix.lo.contains(Rational.zero) && ix.loStrict)) &&
              (iy.hi.exists(_ < Rational.one) || (iy.hi.contains(Rational.one) && iy.hiStrict)))) return true
        case _ => ()
      }
    }
    // 1-hop transitivity in diffs: a - m <= d1 && m - b <= d2
    if (cur.diffs.nonEmpty && cur.diffs.size <= 128) {
      val it = cur.diffs.iterator
      while (it.hasNext) {
        val ((u, m), d1) = it.next()
        if (u == a) {
          cur.diffs.get((m, b)) match {
            case Some(d2) =>
              val sBound = d1.bound + d2.bound
              val sStrict = d1.strict || d2.strict
              if (sBound < c || (sBound == c && (!strict || sStrict))) return true
            case None => ()
          }
        }
      }
    }
    false
  }

  /** Evaluates an affine Perm combination via atom intervals. */
  private def evalAffine(aff: PermAffine, depth: Int): PermInterval = {
    var acc = PermInterval.point(aff.const)
    val it = aff.coeffs.iterator
    while (it.hasNext) {
      val (t, k) = it.next()
      acc = acc.add(evalPerm(t, depth + 1).scaleNonNeg(k))
    }
    acc
  }

  /** Domain-aware affine conversion that resolves PermMin(a, b) whenever a <= b or b <= a is entailed! */
  private def toAffineResolved(t: Term, depth: Int = 0): PermAffine = {
    if (depth > 6) return PermAffine.atom(t)
    t match {
      case pl: PermLiteral => PermAffine.const(pl.literal)
      case FractionPerm(IntLiteral(n), IntLiteral(d)) if d != 0 => PermAffine.const(Rational(n, d))
      case PermPlus(a, b) => toAffineResolved(a, depth + 1) + toAffineResolved(b, depth + 1)
      case PermMinus(a, b) => toAffineResolved(a, depth + 1) - toAffineResolved(b, depth + 1)
      case PermNegation(a) => -toAffineResolved(a, depth + 1)
      case PermTimes(pl: PermLiteral, b) => toAffineResolved(b, depth + 1).scale(pl.literal)
      case PermTimes(a, pl: PermLiteral) => toAffineResolved(a, depth + 1).scale(pl.literal)
      case IntPermTimes(IntLiteral(c), b) => toAffineResolved(b, depth + 1).scale(Rational(c, BigInt(1)))
      case PermIntDiv(a, IntLiteral(c)) if c != 0 => toAffineResolved(a, depth + 1).scale(Rational(BigInt(1), c))
      case PermMin(a, b) =>
        // Avoid infinite recursion: check simple interval/diff comparison before recursing
        if (entailsLe(a, b, strict = false, depth + 1)) toAffineResolved(a, depth + 1)
        else if (entailsLe(b, a, strict = false, depth + 1)) toAffineResolved(b, depth + 1)
        else PermAffine.atom(t)
      case Ite(cond, a, b) =>
        if (entails(cond, depth + 1) || condEntailsFn(cond)) toAffineResolved(a, depth + 1)
        else if (contradicts(cond, depth + 1) || condContradictsFn(cond)) toAffineResolved(b, depth + 1)
        else PermAffine.atom(t)
      case _ => PermAffine.atom(t)
    }
  }

  /** Checks if a <= b (or a < b if strict). */
  def entailsLe(a: Term, b: Term, strict: Boolean, depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (a == b) return !strict
    if (depth > 6) return false
    val diff = toAffineResolved(a, depth + 1) - toAffineResolved(b, depth + 1)
    if (diff.coeffs.isEmpty) {
      return diff.const < Rational.zero || (!strict && diff.const == Rational.zero)
    }
    // 2-atom equal-magnitude difference: kx*(x - y) + const <= 0
    if (diff.coeffs.size == 2) {
      val it = diff.coeffs.iterator
      val (x, kx) = it.next()
      val (y, ky) = it.next()
      if (kx == -ky) {
        val ok =
          if (kx > Rational.zero) entailsDiff(x, y, -diff.const / kx, strict, depth)
          else entailsDiff(y, x, diff.const / kx, strict, depth)
        if (ok) return true
      }
    }
    // Direct interval evaluation on normalized affine form (cancels matching terms!)
    val iv = evalAffine(diff, depth)
    iv.hi match {
      case Some(h) =>
        if (h < Rational.zero || (h == Rational.zero && (!strict || iv.hiStrict))) return true
      case None => ()
    }
    // Check direct unexpanded diff (for cases like PermMin(x,y) <= x)
    entailsDiff(a, b, Rational.zero, strict, depth)
  }

  def entails(t: Term, depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (depth > 6) return false
    t match {
      case True => true
      case False => false
      case and: And => and.ts.forall(entails(_, depth + 1))
      case or: Or => or.ts.exists(entails(_, depth + 1))
      case Not(inner) => contradicts(inner, depth + 1)

      case PermLess(a, b) => entailsLe(a, b, strict = true, depth)
      case PermAtMost(a, b) => entailsLe(a, b, strict = false, depth)
      case Less(a, b) if a.sort == sorts.Perm => entailsLe(a, b, strict = true, depth)
      case AtMost(a, b) if a.sort == sorts.Perm => entailsLe(a, b, strict = false, depth)
      case Greater(a, b) if a.sort == sorts.Perm => entailsLe(b, a, strict = true, depth)
      case AtLeast(a, b) if a.sort == sorts.Perm => entailsLe(b, a, strict = false, depth)
      case Equals(a, b) if a.sort == sorts.Perm =>
        entailsLe(a, b, strict = false, depth) && entailsLe(b, a, strict = false, depth)
      case IsValidPermVal(p) => entailsLe(NoPerm, p, strict = false, depth)
      case IsReadPermVar(v) => entailsLe(NoPerm, v, strict = true, depth)

      // Common Silicon permission implication shapes (ChunkSupporter:187, MoreCompleteExhale:277/290)
      case Implies(PermLess(NoPerm, a), PermLess(NoPerm, b)) =>
        entailsLe(NoPerm, b, strict = true, depth + 1) ||
        entailsLe(a, NoPerm, strict = false, depth + 1) ||
        entailsLe(a, b, strict = false, depth + 1)
      case Implies(PermLess(NoPerm, a), Not(Equals(b, NoPerm))) if b.sort == sorts.Perm =>
        entailsLe(NoPerm, b, strict = true, depth + 1) ||
        entailsLe(a, NoPerm, strict = false, depth + 1) ||
        entailsLe(a, b, strict = false, depth + 1)
      case Implies(a, b) =>
        contradicts(a, depth + 1) || entails(b, depth + 1)

      case _ => false
    }
  }

  def contradicts(t: Term, depth: Int = 0): Boolean = {
    if (cur.contradictory) return true
    if (depth > 6) return false
    t match {
      case False => true
      case True => false
      case Not(inner) => entails(inner, depth + 1)
      case and: And => and.ts.exists(contradicts(_, depth + 1))
      case or: Or => or.ts.forall(contradicts(_, depth + 1))
      case PermLess(a, b) => entailsLe(b, a, strict = false, depth)
      case PermAtMost(a, b) => entailsLe(b, a, strict = true, depth)
      case Less(a, b) if a.sort == sorts.Perm => entailsLe(b, a, strict = false, depth)
      case AtMost(a, b) if a.sort == sorts.Perm => entailsLe(b, a, strict = true, depth)
      case Greater(a, b) if a.sort == sorts.Perm => entailsLe(a, b, strict = false, depth)
      case AtLeast(a, b) if a.sort == sorts.Perm => entailsLe(a, b, strict = true, depth)
      case Equals(a, b) if a.sort == sorts.Perm =>
        entailsLe(a, b, strict = true, depth) || entailsLe(b, a, strict = true, depth)
      case IsValidPermVal(p) => entailsLe(p, NoPerm, strict = true, depth)
      case IsReadPermVar(v) => entailsLe(v, NoPerm, strict = false, depth)
      case _ => false
    }
  }
}

/* ============================================================================
 * 2. VIPER_OPT_GROUND_COI: Contextual Hypothetical Discharge, Ground Modus Ponens,
 *    and Unbounded-PC Monotone Subset/Superset Query Cache
 * ============================================================================ */

final class GroundCoiEngine {
  private val MaxImplicationsPerScope = 96
  private val MaxMonotoneGoals = 16384
  private val MaxSetsPerGoal = 4

  private var impls: List[(Term, Term)] = Nil
  private var implStack: List[List[(Term, Term)]] = Nil

  // Incremental exact PC set + 64-bit bloom filter for O(1) subset rejection
  private var pcSet: immutable.HashSet[Term] = immutable.HashSet.empty
  private var pcBloom: Long = 0L
  private var pcStack: List[(immutable.HashSet[Term], Long)] = Nil

  // Upward-monotone UNSAT cache: if S |- goal and S ⊆ curPc, then curPc |- goal (100% sound!)
  private val unsatSets = new mutable.HashMap[(Long, Term), List[(immutable.HashSet[Term], Long)]]()
  // Downward-monotone non-unsat cache (strictly Sat for any query, or non-timeout Unknown strictly for isCheck=true!)
  private val satSets = new mutable.HashMap[(Long, Term), List[(immutable.HashSet[Term], Long, Boolean)]]()

  private def termBit(t: Term): Long = {
    val h = t.hashCode()
    (1L << (h & 63)) | (1L << ((h >>> 6) & 63))
  }

  def reset(): Unit = {
    impls = Nil
    implStack = Nil
    pcSet = immutable.HashSet.empty
    pcBloom = 0L
    pcStack = Nil
    unsatSets.clear()
    satSets.clear()
  }

  def pushScope(): Unit = {
    implStack = impls :: implStack
    pcStack = (pcSet, pcBloom) :: pcStack
  }

  def popScope(): Unit = {
    implStack match {
      case h :: t => impls = h; implStack = t
      case Nil => impls = Nil
    }
    pcStack match {
      case (s, b) :: t => pcSet = s; pcBloom = b; pcStack = t
      case Nil => pcSet = immutable.HashSet.empty; pcBloom = 0L
    }
  }

  private def isGround(t: Term, depth: Int = 0): Boolean = {
    if (depth > 6) false
    else t match {
      case _: Quantification => false
      case _: Literal | _: Var => true
      case _ => t.subterms.forall(isGround(_, depth + 1))
    }
  }

  def addAssumption(t: Term): Unit = {
    if (!pcSet.contains(t)) {
      pcSet = pcSet + t
      pcBloom |= termBit(t)
    }
    t match {
      case Implies(a, b) if impls.length < MaxImplicationsPerScope && isGround(a) =>
        impls = (a, b) :: impls
      case and: And =>
        and.ts.foreach {
          case Implies(a, b) if impls.length < MaxImplicationsPerScope && isGround(a) =>
            impls = (a, b) :: impls
          case _ => ()
        }
      case _ => ()
    }
  }

  /** Monotone subset/superset lookup with 64-bit bloom prefilter (works for ANY pcSize, including pcSize > 48!).
   *  Returns Some((result, exactSat)) where result=true is UNSAT, result=false is Sat (exactSat=true) or Unknown (exactSat=false). */
  def lookupMonotone(goal: Term, epoch: Long, isCheck: Boolean, needsModel: Boolean): Option[(Boolean, Boolean)] = {
    val key = (epoch, goal)
    val curSize = pcSet.size
    val curB = pcBloom
    unsatSets.get(key) match {
      case Some(sets) =>
        var cur = sets
        while (cur.nonEmpty) {
          val (s, sb) = cur.head
          if (s.size <= curSize && (sb & curB) == sb && s.forall(pcSet.contains)) return Some((true, false))
          cur = cur.tail
        }
      case None => ()
    }
    if (!needsModel) {
      satSets.get(key) match {
        case Some(sets) =>
          var cur = sets
          while (cur.nonEmpty) {
            val (s, sb, exactSat) = cur.head
            val allowed = exactSat || (isCheck && !SolverOpt.noUnknownReuse)
            if (allowed && curSize <= s.size && (curB & sb) == curB && pcSet.forall(s.contains))
              return Some((false, exactSat))
            cur = cur.tail
          }
        case None => ()
      }
    }
    None
  }

  def storeUnsat(goal: Term, epoch: Long): Unit = {
    if (unsatSets.size >= MaxMonotoneGoals) unsatSets.clear()
    val key = (epoch, goal)
    val prev = unsatSets.getOrElse(key, Nil)
    val curSize = pcSet.size
    val curB = pcBloom
    if (prev.exists { case (s, sb) => s.size <= curSize && (sb & curB) == sb && s.forall(pcSet.contains) }) return
    val pruned = prev.filterNot { case (s, sb) => curSize <= s.size && (curB & sb) == curB && pcSet.forall(s.contains) }
    unsatSets.put(key, ((pcSet, curB) :: pruned).take(MaxSetsPerGoal))
  }

  /** Store non-unsat result (exactSat=true if solver returned Sat; false if non-timeout Unknown, served only to isCheck=true). */
  def storeSat(goal: Term, epoch: Long, exactSat: Boolean): Unit = {
    if (!exactSat && SolverOpt.noUnknownReuse) return
    if (satSets.size >= MaxMonotoneGoals) satSets.clear()
    val key = (epoch, goal)
    val prev = satSets.getOrElse(key, Nil)
    val curSize = pcSet.size
    val curB = pcBloom
    if (prev.exists { case (s, sb, ex) => (ex || !exactSat) && curSize <= s.size && (curB & sb) == curB && pcSet.forall(s.contains) }) return
    val pruned = prev.filterNot { case (s, sb, ex) => (exactSat || !ex) && s.size <= curSize && (sb & curB) == sb && s.forall(pcSet.contains) }
    satSets.put(key, ((pcSet, curB, exactSat) :: pruned).take(MaxSetsPerGoal))
  }

  /** Checks ground modus ponens against scoped assumed implications. */
  def entailsByModusPonens(goal: Term, cheapEntails: Term => Boolean): Boolean = {
    var cur = impls
    while (cur.nonEmpty) {
      val (lhs, rhs) = cur.head
      val matches = rhs == goal || (rhs match {
        case and: And => and.ts.contains(goal)
        case _ => false
      })
      if (matches && cheapEntails(lhs)) return true
      cur = cur.tail
    }
    false
  }

  /**
   * O(1) hypothetical local discharge for ground Implies(a, b) and Or(d1, d2):
   * pushes ONLY the purely-functional Scala domains (zero prover calls!), assumes `a`,
   * tests `cheapEntails(b)`, and pops! 100% sound and trigger-safe.
   */
  def tryHypotheticalDischarge(
    goal: Term,
    pushLocal: () => Unit,
    popLocal: () => Unit,
    assumeLocal: Term => Unit,
    isLocalContradictory: () => Boolean,
    cheapEntails: Term => Boolean
  ): Boolean = goal match {
    case Implies(a, b) if isGround(a) =>
      pushLocal()
      try {
        assumeLocal(a)
        isLocalContradictory() || cheapEntails(b)
      } finally popLocal()
    case or: Or if or.ts.size == 2 =>
      val a = or.ts.head
      val b = or.ts.tail.head
      if (isGround(a)) {
        pushLocal()
        val ok = try {
          assumeLocal(Not(a))
          isLocalContradictory() || cheapEntails(b)
        } finally popLocal()
        if (ok) return true
      }
      if (isGround(b)) {
        pushLocal()
        try {
          assumeLocal(Not(b))
          isLocalContradictory() || cheapEntails(a)
        } finally popLocal()
      } else false
    case _ => false
  }
}

/* ============================================================================
 * 3. VIPER_OPT_CEX: Sound SAT-Monotonicity + Lightweight Model-Backed CEX Cache
 * ============================================================================ */

final class GroundModel(
  val refs: Map[Term, String],
  val ints: Map[Term, BigInt],
  val bools: Map[Term, Boolean],
  val perms: Map[Term, Rational]
) {
  def evalBool(t: Term, depth: Int = 0): Option[Boolean] = {
    if (depth > 8) return None
    t match {
      case True => Some(true)
      case False => Some(false)
      case v: Var if v.sort == sorts.Bool => bools.get(v)
      case Not(a) => evalBool(a, depth + 1).map(!_)
      case and: And =>
        var allTrue = true
        val it = and.ts.iterator
        while (it.hasNext) {
          evalBool(it.next(), depth + 1) match {
            case Some(false) => return Some(false)
            case Some(true) => ()
            case None => allTrue = false
          }
        }
        if (allTrue) Some(true) else None
      case or: Or =>
        var allFalse = true
        val it = or.ts.iterator
        while (it.hasNext) {
          evalBool(it.next(), depth + 1) match {
            case Some(true) => return Some(true)
            case Some(false) => ()
            case None => allFalse = false
          }
        }
        if (allFalse) Some(false) else None
      case Implies(a, b) =>
        evalBool(a, depth + 1) match {
          case Some(false) => Some(true)
          case Some(true) => evalBool(b, depth + 1)
          case None => evalBool(b, depth + 1).filter(identity)
        }
      case Iff(a, b) =>
        for (va <- evalBool(a, depth + 1); vb <- evalBool(b, depth + 1)) yield va == vb
      case Ite(c, a, b) =>
        evalBool(c, depth + 1).flatMap(cv => if (cv) evalBool(a, depth + 1) else evalBool(b, depth + 1))

      // Int comparisons
      case Less(a, b) if a.sort == sorts.Int =>
        for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va < vb
      case AtMost(a, b) if a.sort == sorts.Int =>
        for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va <= vb
      case Greater(a, b) if a.sort == sorts.Int =>
        for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va > vb
      case AtLeast(a, b) if a.sort == sorts.Int =>
        for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va >= vb

      // Perm comparisons
      case PermLess(a, b) =>
        for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va < vb
      case PermAtMost(a, b) =>
        for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va <= vb
      case Less(a, b) if a.sort == sorts.Perm =>
        for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va < vb
      case AtMost(a, b) if a.sort == sorts.Perm =>
        for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va <= vb
      case IsValidPermVal(p) =>
        evalPerm(p, depth + 1).map(_ >= Rational.zero)
      case IsReadPermVar(v) =>
        evalPerm(v, depth + 1).map(_ > Rational.zero)

      // Equalities across Bool / Int / Perm / Ref
      case Equals(a, b) =>
        if (a == b) Some(true)
        else a.sort match {
          case sorts.Ref =>
            for (va <- evalRef(a, depth + 1); vb <- evalRef(b, depth + 1)) yield va == vb
          case sorts.Int =>
            for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va == vb
          case sorts.Bool =>
            for (va <- evalBool(a, depth + 1); vb <- evalBool(b, depth + 1)) yield va == vb
          case sorts.Perm =>
            for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va == vb
          case _ => None
        }
      case _ => None
    }
  }

  private def evalRef(t: Term, depth: Int): Option[String] = {
    if (depth > 6) return None
    t match {
      case Null => refs.get(Null)
      case v: Var if v.sort == sorts.Ref => refs.get(v)
      case Ite(c, a, b) => evalBool(c, depth + 1).flatMap(cv => if (cv) evalRef(a, depth + 1) else evalRef(b, depth + 1))
      case _ => None
    }
  }

  private def evalInt(t: Term, depth: Int): Option[BigInt] = {
    if (depth > 6) return None
    t match {
      case IntLiteral(n) => Some(n)
      case v: Var if v.sort == sorts.Int => ints.get(v)
      case Plus(a, b) => for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va + vb
      case Minus(a, b) => for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va - vb
      case Times(a, b) => for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1)) yield va * vb
      case Div(a, b) =>
        for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1) if vb != 0) yield TermOptHelpers.euclidDiv(va, vb)
      case Mod(a, b) =>
        for (va <- evalInt(a, depth + 1); vb <- evalInt(b, depth + 1) if vb != 0) yield TermOptHelpers.euclidMod(va, vb)
      case Ite(c, a, b) => evalBool(c, depth + 1).flatMap(cv => if (cv) evalInt(a, depth + 1) else evalInt(b, depth + 1))
      case _ => None
    }
  }

  private def evalPerm(t: Term, depth: Int): Option[Rational] = {
    if (depth > 6) return None
    t match {
      case pl: PermLiteral => Some(pl.literal)
      case v: Var if v.sort == sorts.Perm => perms.get(v)
      case FractionPerm(n, d) =>
        for (vn <- evalInt(n, depth + 1); vd <- evalInt(d, depth + 1) if vd != 0) yield Rational(vn, vd)
      case PermPlus(a, b) => for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va + vb
      case PermMinus(a, b) => for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va - vb
      case PermNegation(a) => evalPerm(a, depth + 1).map(-_)
      case PermTimes(a, b) => for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield va * vb
      case IntPermTimes(a, b) =>
        for (va <- evalInt(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield Rational(va, BigInt(1)) * vb
      case PermIntDiv(a, b) =>
        for (va <- evalPerm(a, depth + 1); vb <- evalInt(b, depth + 1) if vb != 0) yield va / Rational(vb, BigInt(1))
      case PermMin(a, b) =>
        for (va <- evalPerm(a, depth + 1); vb <- evalPerm(b, depth + 1)) yield if (va <= vb) va else vb
      case Ite(c, a, b) => evalBool(c, depth + 1).flatMap(cv => if (cv) evalPerm(a, depth + 1) else evalPerm(b, depth + 1))
      case _ => None
    }
  }
}

final class CexModelCache {
  private final class ScopeFrame(
    var knownExactSat: Boolean,
    var knownFeasible: Boolean,
    var nonUnsatChecks: Int,
    var model: Option[GroundModel],
    var modelIsExactSat: Boolean
  )

  private var epoch: Long = -1L
  private var stack: List[ScopeFrame] = List(new ScopeFrame(false, false, 0, None, false))

  def reset(): Unit = {
    epoch = -1L
    stack = List(new ScopeFrame(false, false, 0, None, false))
  }

  private def ensureEpoch(ep: Long): Unit = {
    if (epoch != ep) {
      epoch = ep
      stack.foreach { f =>
        f.knownExactSat = false
        f.knownFeasible = false
        f.nonUnsatChecks = 0
        f.model = None
        f.modelIsExactSat = false
      }
    }
  }

  def pushScope(): Unit = {
    val top = stack.head
    stack = new ScopeFrame(top.knownExactSat, top.knownFeasible, 0, top.model, top.modelIsExactSat) :: stack
  }

  def popScope(): Unit = {
    stack match {
      case child :: parent :: rest =>
        if (child.knownExactSat) parent.knownExactSat = true
        if (child.knownFeasible) parent.knownFeasible = true
        if (child.model.isDefined) {
          if (child.modelIsExactSat && (!parent.modelIsExactSat || parent.model.isEmpty)) {
            parent.model = child.model
            parent.modelIsExactSat = true
          } else if (parent.model.isEmpty) {
            parent.model = child.model
            parent.modelIsExactSat = false
          }
        }
        stack = parent :: rest
      case _ =>
        stack = List(new ScopeFrame(false, false, 0, None, false))
    }
  }

  def onAssume(t: Term): Unit = {
    val top = stack.head
    if (!top.knownFeasible && top.model.isEmpty && top.nonUnsatChecks == 0) return
    top.model match {
      case Some(m) if m.evalBool(t).contains(true) =>
        // Saved model M still satisfies PC ∧ t — only preserve knownExactSat if M itself came from exact Sat!
        if (!top.modelIsExactSat) top.knownExactSat = false
      case _ =>
        top.knownExactSat = false
        top.knownFeasible = false
        top.nonUnsatChecks = 0
        top.model = None
        top.modelIsExactSat = false
    }
  }

  /** Returns 0 = not known, 1 = exact SAT, 2 = unknown-derived feasibility. */
  def isKnownSatKind(ep: Long, forCheck: Boolean): Int = {
    ensureEpoch(ep)
    val top = stack.head
    if (top.knownExactSat) 1
    else if (forCheck && !SolverOpt.noUnknownReuse && top.knownFeasible) 2
    else 0
  }

  def isKnownSat(ep: Long, forCheck: Boolean): Boolean =
    isKnownSatKind(ep, forCheck) != 0

  def hasModel(ep: Long): Boolean = {
    ensureEpoch(ep)
    stack.head.model.isDefined
  }

  /** Lazy trigger: only pay `(get-value ...)` IPC once a scope has ALREADY had >= 1 non-unsat check! */
  def shouldFetchModel(ep: Long): Boolean = {
    ensureEpoch(ep)
    val top = stack.head
    top.model.isEmpty && top.nonUnsatChecks >= 1
  }

  /** Record Sat or non-timeout Unknown (exactSat=true iff solver returned Sat). */
  def recordNonUnsat(ep: Long, exactSat: Boolean, optModel: Option[GroundModel]): Unit = {
    if (!exactSat && SolverOpt.noUnknownReuse) return
    ensureEpoch(ep)
    stack.head.nonUnsatChecks += 1
    var cur = stack
    while (cur.nonEmpty) {
      val f = cur.head
      f.knownFeasible = true
      if (exactSat) f.knownExactSat = true
      if (optModel.isDefined) {
        if (exactSat) {
          f.model = optModel
          f.modelIsExactSat = true
        } else if (f.model.isEmpty) {
          f.model = optModel
          f.modelIsExactSat = false
        }
      }
      cur = cur.tail
    }
  }

  /**
   * Returns 0 (cannot short-circuit), 1 (proven by exact SAT / exact-SAT model),
   * or 2 (derived from non-timeout Unknown / Unknown model on isCheck=true).
   * When VIPER_OPT_NO_UNKNOWN_REUSE=1, never returns 2.
   */
  def provesSatKind(
    goal: Term,
    ep: Long,
    isCheck: Boolean,
    needsModel: Boolean,
    domainContradicts: Term => Boolean
  ): Int = {
    if (needsModel) return 0
    ensureEpoch(ep)
    val top = stack.head
    val allowUnknown = isCheck && !SolverOpt.noUnknownReuse
    val feasible = if (allowUnknown) top.knownFeasible else top.knownExactSat
    if (!feasible) return 0
    if (goal == False) return if (top.knownExactSat) 1 else 2
    val canUseModel = if (allowUnknown) top.model.isDefined else (top.model.isDefined && top.modelIsExactSat)
    if (canUseModel && top.model.exists(_.evalBool(goal).contains(false))) {
      return if (top.knownExactSat && top.modelIsExactSat) 1 else 2
    }
    if (domainContradicts(goal)) return if (top.knownExactSat) 1 else 2
    0
  }

  def provesSat(
    goal: Term,
    ep: Long,
    isCheck: Boolean,
    needsModel: Boolean,
    domainContradicts: Term => Boolean
  ): Boolean =
    provesSatKind(goal, ep, isCheck, needsModel, domainContradicts) != 0

  /** Collect free ground Vars of sorts Ref/Int/Bool/Perm from goal and assumptions (capped at maxVars). */
  def collectCandidateVars(goal: Term, assumptions: InsertionOrderedSet[Term], maxVars: Int = 48): Seq[Term] = {
    val seen = new mutable.LinkedHashSet[Term]()
    var hasRef = false

    def visit(t: Term, bound: Set[Var], depth: Int): Unit = {
      if (seen.size >= maxVars || depth > 6) return
      t match {
        case Null => hasRef = true
        case v: Var =>
          if (!bound.contains(v)) {
            v.sort match {
              case sorts.Ref => hasRef = true; seen += v
              case sorts.Int | sorts.Bool | sorts.Perm => seen += v
              case _ => ()
            }
          }
        case q: Quantification =>
          visit(q.body, bound ++ q.vars, depth + 1)
        case _: Literal => ()
        case _ =>
          val it = t.subterms.iterator
          while (it.hasNext && seen.size < maxVars) {
            visit(it.next(), bound, depth + 1)
          }
      }
    }

    visit(goal, Set.empty, 0)
    val it = assumptions.iterator
    while (it.hasNext && seen.size < maxVars) {
      visit(it.next(), Set.empty, 0)
    }
    val buf = mutable.ArrayBuffer[Term]()
    if (hasRef) buf += Null
    buf ++= seen
    buf.toSeq
  }

  /* ---- Minimal S-expression parser for SMT-LIB `(get-value ...)` replies ---- */
  private sealed trait SExp
  private final case class SAtom(s: String) extends SExp
  private final case class SList(xs: Vector[SExp]) extends SExp

  private def parseSExp(str: String): Option[SExp] = {
    var pos = 0
    val len = str.length

    def skipWs(): Unit = {
      while (pos < len && str.charAt(pos).isWhitespace) pos += 1
    }

    def next(): Option[SExp] = {
      skipWs()
      if (pos >= len) return None
      str.charAt(pos) match {
        case '(' =>
          pos += 1
          val b = Vector.newBuilder[SExp]
          skipWs()
          while (pos < len && str.charAt(pos) != ')') {
            next() match {
              case Some(e) => b += e
              case None => return None
            }
            skipWs()
          }
          if (pos >= len || str.charAt(pos) != ')') return None
          pos += 1
          Some(SList(b.result()))
        case ')' => None
        case '|' =>
          val start = pos
          pos += 1
          while (pos < len && str.charAt(pos) != '|') pos += 1
          if (pos >= len) return None
          pos += 1
          Some(SAtom(str.substring(start, pos)))
        case _ =>
          val start = pos
          while (pos < len && !str.charAt(pos).isWhitespace && str.charAt(pos) != '(' && str.charAt(pos) != ')') {
            pos += 1
          }
          Some(SAtom(str.substring(start, pos)))
      }
    }

    next()
  }

  private def parseBigInt(e: SExp): Option[BigInt] = e match {
    case SAtom(s) => try Some(BigInt(s)) catch { case _: Throwable => None }
    case SList(Vector(SAtom("-"), inner)) => parseBigInt(inner).map(-_)
    case _ => None
  }

  private def parseRational(e: SExp): Option[Rational] = e match {
    case SAtom(s) =>
      val dot = s.indexOf('.')
      if (dot < 0) {
        try Some(Rational(BigInt(s), BigInt(1))) catch { case _: Throwable => None }
      } else {
        try {
          val intPart = s.substring(0, dot)
          val fracPart = s.substring(dot + 1)
          val denom = BigInt(10).pow(fracPart.length)
          val num = BigInt(intPart + fracPart)
          Some(Rational(num, denom))
        } catch { case _: Throwable => None }
      }
    case SList(Vector(SAtom("-"), inner)) => parseRational(inner).map(-_)
    case SList(Vector(SAtom("/"), a, b)) =>
      for (ra <- parseRational(a); rb <- parseRational(b) if rb != Rational.zero) yield ra / rb
    case _ => None
  }

  private def parseCanonicalRef(e: SExp): Option[String] = e match {
    case SAtom(s) if s.contains("!val!") || s.startsWith("@") => Some(s)
    case SList(Vector(SAtom("as"), SAtom(s), _)) if s.contains("!val!") || s.startsWith("@") => Some(s)
    case _ => None
  }

  def parseGetValueReply(terms: Seq[Term], raw: String): Option[GroundModel] = {
    parseSExp(raw) match {
      case Some(SList(pairs)) if pairs.length == terms.length =>
        val refs = mutable.HashMap[Term, String]()
        val ints = mutable.HashMap[Term, BigInt]()
        val bools = mutable.HashMap[Term, Boolean]()
        val perms = mutable.HashMap[Term, Rational]()
        var i = 0
        while (i < terms.length) {
          val t = terms(i)
          pairs(i) match {
            case SList(Vector(_, valExp)) =>
              t.sort match {
                case sorts.Ref => parseCanonicalRef(valExp).foreach(refs.put(t, _))
                case sorts.Int => parseBigInt(valExp).foreach(ints.put(t, _))
                case sorts.Bool => valExp match {
                  case SAtom("true") => bools.put(t, true)
                  case SAtom("false") => bools.put(t, false)
                  case _ => ()
                }
                case sorts.Perm => parseRational(valExp).foreach(perms.put(t, _))
                case _ => ()
              }
            case _ => ()
          }
          i += 1
        }
        if (refs.nonEmpty || ints.nonEmpty || bools.nonEmpty || perms.nonEmpty)
          Some(new GroundModel(refs.toMap, ints.toMap, bools.toMap, perms.toMap))
        else None
      case _ => None
    }
  }
}
