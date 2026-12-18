import Generated.ViperInt.Node
import KanonBool.Sem

/-!
# The meaning of the nodes of the ViperInt module

Standard SMT-LIB mathematical integer semantics (Euclidean `div`/`mod`,
truncating `tdiv`), matching `TinyInt.Sem`.
-/

noncomputable section

namespace ViperInt

open Classical Kanon
open Kanon.Sem (OLe)

/-- Euclidean division, SMT-LIB's `div` (`ediv x 0 = 0`). -/
def ediv (x y : Int) : Int := x / y

/-- Euclidean modulo, SMT-LIB's `mod` (`emod x 0 = x`). -/
def emod (x y : Int) : Int := x % y

/-- Truncating division toward zero (`tdiv x 0 = 0`). -/
def tdiv (x y : Int) : Int := Int.tdiv x y

attribute [kanon_close_simp] ediv emod tdiv

/-- What the int module needs of the values of a language: its integers. -/
class Values (D : Kanon.Dom) where
  vint : Embed Int D.Val

section
variable {V : Type} (vi : Embed Int V)

/-- An operation on two integers; poison otherwise. -/
def op2 {R : Type} (f : Int → Int → R) (a b : Option V) : Option R :=
  a.bind fun x => b.bind fun y => (vi.proj x).bind fun m => (vi.proj y).map fun n => f m n

/-- An operation on two integers whose second one is not zero; poison otherwise. -/
def op2nz {R : Type} (f : Int → Int → R) (a b : Option V) : Option R :=
  a.bind fun x => b.bind fun y => (vi.proj x).bind fun m => (vi.proj y).bind fun n =>
    if n = 0 then none else some (f m n)

@[kanon_val] theorem op2_eq_some {R : Type} {f : Int → Int → R} {a b : Option V} {r : R} :
    op2 vi f a b = some r ↔ ∃ m n, a = some (vi.inj m) ∧ b = some (vi.inj n) ∧ r = f m n := by
  constructor
  · intro h
    simp only [op2, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Embed.proj_eq_some_iff] at h
    obtain ⟨_, rfl, _, rfl, m, rfl, n, rfl, rfl⟩ := h
    exact ⟨m, n, rfl, rfl, rfl⟩
  · rintro ⟨m, n, rfl, rfl, rfl⟩
    simp [op2]

@[kanon_val] theorem op2nz_eq_some {R : Type} {f : Int → Int → R} {a b : Option V} {r : R} :
    op2nz vi f a b = some r ↔
      ∃ m n, a = some (vi.inj m) ∧ b = some (vi.inj n) ∧ n ≠ 0 ∧ r = f m n := by
  constructor
  · intro h
    simp only [op2nz, Option.bind_eq_some_iff, Embed.proj_eq_some_iff] at h
    obtain ⟨_, rfl, _, rfl, m, rfl, n, rfl, h⟩ := h
    split at h
    · cases h
    · cases h; exact ⟨m, n, rfl, rfl, by assumption, rfl⟩
  · rintro ⟨m, n, rfl, rfl, hn, rfl⟩
    simp [op2nz, hn]

theorem op2_mono {R : Type} {f : Int → Int → R} {a a' b b' : Option V} (ha : OLe a a')
    (hb : OLe b b') : OLe (op2 vi f a b) (op2 vi f a' b') := by
  intro r e
  rw [op2_eq_some] at e ⊢
  obtain ⟨m, n, h1, h2, rfl⟩ := e
  exact ⟨m, n, ha _ h1, hb _ h2, rfl⟩

theorem op2nz_mono {R : Type} {f : Int → Int → R} {a a' b b' : Option V} (ha : OLe a a')
    (hb : OLe b b') : OLe (op2nz vi f a b) (op2nz vi f a' b') := by
  intro r e
  rw [op2nz_eq_some] at e ⊢
  obtain ⟨m, n, h1, h2, hn, rfl⟩ := e
  exact ⟨m, n, ha _ h1, hb _ h2, hn, rfl⟩
end

/-- The evaluation of a node, given the values of its children in every environment. -/
def Node.eval {D : Kanon.Dom} [KanonBool.Values D] [Values D] (ρ : D.Env) (_t : D.Ty) :
    Node (D.Env → Option D.Val) → Option D.Val
  | .Int z => some (Values.vint.inj z)
  | .Plus a b => op2 Values.vint (fun m n => Values.vint.inj (m + n)) (a ρ) (b ρ)
  | .Minus a b => op2 Values.vint (fun m n => Values.vint.inj (m - n)) (a ρ) (b ρ)
  | .Times a b => op2 Values.vint (fun m n => Values.vint.inj (m * n)) (a ρ) (b ρ)
  | .Div a b => op2nz Values.vint (fun m n => Values.vint.inj (ediv m n)) (a ρ) (b ρ)
  | .Mod a b => op2nz Values.vint (fun m n => Values.vint.inj (emod m n)) (a ρ) (b ρ)
  | .Lt a b => op2 Values.vint (fun m n => KanonBool.Values.vbool.inj (decide (m < n))) (a ρ) (b ρ)
  | .Leq a b => op2 Values.vint (fun m n => KanonBool.Values.vbool.inj (decide (m ≤ n))) (a ρ) (b ρ)

theorem Node.eval_mono {D : Kanon.Dom} [KanonBool.Values D] [Values D] (ρ : D.Env) (t : D.Ty)
    {n n' : Node (D.Env → Option D.Val)} (h : n.Rel Sem.FLe n') : OLe (n.eval ρ t) (n'.eval ρ t) := by
  cases n <;> cases n' <;> simp only [Node.Rel] at h <;> (try contradiction)
  all_goals simp only [Node.eval]
  · subst h; exact OLe.refl _
  all_goals first
    | exact op2_mono _ (h.1 ρ) (h.2 ρ)
    | exact op2nz_mono _ (h.1 ρ) (h.2 ρ)

/-- The values of the sorts of the module: integers. -/
def Srt.val {D : Kanon.Dom} [Values D] : Srt → D.Val → Prop
  | .TInt, v => ∃ z, v = Values.vint.inj z

/-- The nonzero subsort predicate on integer terms. -/
def Nonzero {S : Kanon.Sem} [Values S.toDom] (e : S.Term) : Prop :=
  ∀ ρ, S.ev ρ e ≠ some (Values.vint.inj 0)

/-- Host oracles only strengthen guards; no assumption is needed for soundness. -/
def Oracle.Compat {S : Kanon.Sem}
    (_simp_on : Unit → Bool) (_trigger_safe : S.Term → Bool)
    (_is_int_sort : S.Term → Bool) (_record_simp : Unit → Bool) : Prop := True

end ViperInt
