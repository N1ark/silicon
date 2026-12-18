import Generated.ViperSeq.Node
import KanonBool.Sem
import ViperInt.Sem

/-!
# The meaning of the nodes of the ViperSeq module

Sequences are interpreted as finite Lean lists `List D.Val`, matching Viper's
`sequences.vpr` axiomatization:
- `SeqNil`, `SeqSingleton`, `SeqAppend`, `SeqLength`, `SeqTake`, `SeqDrop`,
  `SeqIn`, `SeqRanged` are total over well-typed operands;
- `SeqAt` and `SeqUpdate` require `0 ≤ i < len(s)` (poison out of bounds,
  matching `sequences.vpr` preconditions).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace ViperSeq

open Classical Kanon
open Kanon.Sem (OLe)

/-- What the seq module needs of the values of a language: finite lists of values. -/
class Values (D : Kanon.Dom) where
  vseq : Embed (List D.Val) D.Val

/-- Typing invariant of `SeqNil e`: its result sort is `TSeq e`. -/
def seq_nil_wt {T Ty : Type} (_sBool : KanonBool.Srt → Ty) (_sInt : ViperInt.Srt → Ty)
    (sSeq : ViperSeq.Srt Ty → Ty) (_ty : T → Ty) : Node Ty T → Ty → Prop
  | .SeqNil e, t => t = sSeq (.TSeq e)
  | _, _ => True

attribute [kanon_wt] seq_nil_wt

/-- Whether an integer index is within the bounds of a list. -/
def inBounds {α : Type} (l : List α) (i : Int) : Prop :=
  0 ≤ i ∧ i < (l.length : Int)

section
variable {D : Kanon.Dom} [KanonBool.Values D] [ViperInt.Values D] [Values D]

/-- Integer range list `[lo, lo+1, ..., hi-1]`, or `[]` when `hi ≤ lo`. -/
def seqRangeList (lo hi : Int) : List D.Val :=
  if lo < hi then
    (List.range (hi - lo).toNat).map fun (k : Nat) => ViperInt.Values.vint.inj (lo + Int.ofNat k)
  else []

def seqSingletonV (x : Option D.Val) : Option D.Val :=
  x.map fun v => Values.vseq.inj [v]

def seqAppendV (s1 s2 : Option D.Val) : Option D.Val :=
  (s1.bind Values.vseq.proj).bind fun l1 =>
    (s2.bind Values.vseq.proj).map fun l2 => Values.vseq.inj (l1 ++ l2)

def seqLengthV (s : Option D.Val) : Option D.Val :=
  (s.bind Values.vseq.proj).map fun l => ViperInt.Values.vint.inj (l.length : Int)

def seqAtV (s i : Option D.Val) : Option D.Val :=
  (s.bind Values.vseq.proj).bind fun l =>
    (i.bind ViperInt.Values.vint.proj).bind fun idx =>
      if inBounds l idx then l[idx.toNat]? else none

def seqTakeV (s n : Option D.Val) : Option D.Val :=
  (s.bind Values.vseq.proj).bind fun l =>
    (n.bind ViperInt.Values.vint.proj).map fun k =>
      Values.vseq.inj (if k ≤ 0 then [] else l.take k.toNat)

def seqDropV (s n : Option D.Val) : Option D.Val :=
  (s.bind Values.vseq.proj).bind fun l =>
    (n.bind ViperInt.Values.vint.proj).map fun k =>
      Values.vseq.inj (if k ≤ 0 then l else l.drop k.toNat)

def seqInV (s x : Option D.Val) : Option D.Val :=
  (s.bind Values.vseq.proj).bind fun l =>
    x.map fun v => KanonBool.Values.vbool.inj (decide (v ∈ l))

def seqUpdateV (s i v : Option D.Val) : Option D.Val :=
  (s.bind Values.vseq.proj).bind fun l =>
    (i.bind ViperInt.Values.vint.proj).bind fun idx =>
      v.bind fun e =>
        if inBounds l idx then some (Values.vseq.inj (l.set idx.toNat e)) else none

def seqRangedV (lo hi : Option D.Val) : Option D.Val :=
  (lo.bind ViperInt.Values.vint.proj).bind fun a =>
    (hi.bind ViperInt.Values.vint.proj).map fun b =>
      Values.vseq.inj (seqRangeList a b)

/-! ### Characterization lemmas for `kanon_proof%` -/

@[kanon_val] theorem seqSingletonV_eq_some {x : Option D.Val} {r : D.Val} :
    seqSingletonV x = some r ↔ ∃ v, x = some v ∧ r = Values.vseq.inj [v] := by
  simp only [seqSingletonV, Option.map_eq_some_iff]; constructor
  · rintro ⟨v, h, rfl⟩; exact ⟨v, h, rfl⟩
  · rintro ⟨v, h, rfl⟩; exact ⟨v, h, rfl⟩

@[kanon_val] theorem seqAppendV_eq_some {s1 s2 : Option D.Val} {r : D.Val} :
    seqAppendV s1 s2 = some r ↔
      ∃ l1 l2, s1 = some (Values.vseq.inj l1) ∧ s2 = some (Values.vseq.inj l2) ∧
        r = Values.vseq.inj (l1 ++ l2) := by
  simp only [seqAppendV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l1, ⟨_, h1, rfl⟩, l2, ⟨_, h2, rfl⟩, rfl⟩; exact ⟨l1, l2, h1, h2, rfl⟩
  · rintro ⟨l1, l2, h1, h2, rfl⟩; exact ⟨l1, ⟨_, h1, rfl⟩, l2, ⟨_, h2, rfl⟩, rfl⟩

@[kanon_val] theorem seqLengthV_eq_some {s : Option D.Val} {r : D.Val} :
    seqLengthV s = some r ↔
      ∃ l, s = some (Values.vseq.inj l) ∧ r = ViperInt.Values.vint.inj (l.length : Int) := by
  simp only [seqLengthV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l, ⟨_, hs, rfl⟩, rfl⟩; exact ⟨l, hs, rfl⟩
  · rintro ⟨l, hs, rfl⟩; exact ⟨l, ⟨_, hs, rfl⟩, rfl⟩

@[kanon_val] theorem seqAtV_eq_some {s i : Option D.Val} {r : D.Val} :
    seqAtV s i = some r ↔
      ∃ l idx, s = some (Values.vseq.inj l) ∧ i = some (ViperInt.Values.vint.inj idx) ∧
        inBounds l idx ∧ l[idx.toNat]? = some r := by
  simp only [seqAtV, Option.bind_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l, ⟨_, hs, rfl⟩, idx, ⟨_, hi, rfl⟩, h⟩
    split at h
    · exact ⟨l, idx, hs, hi, ‹_›, h⟩
    · cases h
  · rintro ⟨l, idx, hs, hi, hb, h⟩
    exact ⟨l, ⟨_, hs, rfl⟩, idx, ⟨_, hi, rfl⟩, by simp [hb, h]⟩

@[kanon_val] theorem seqTakeV_eq_some {s n : Option D.Val} {r : D.Val} :
    seqTakeV s n = some r ↔
      ∃ l k, s = some (Values.vseq.inj l) ∧ n = some (ViperInt.Values.vint.inj k) ∧
        r = Values.vseq.inj (if k ≤ 0 then [] else l.take k.toNat) := by
  simp only [seqTakeV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l, ⟨_, hs, rfl⟩, k, ⟨_, hn, rfl⟩, rfl⟩; exact ⟨l, k, hs, hn, rfl⟩
  · rintro ⟨l, k, hs, hn, rfl⟩; exact ⟨l, ⟨_, hs, rfl⟩, k, ⟨_, hn, rfl⟩, rfl⟩

@[kanon_val] theorem seqDropV_eq_some {s n : Option D.Val} {r : D.Val} :
    seqDropV s n = some r ↔
      ∃ l k, s = some (Values.vseq.inj l) ∧ n = some (ViperInt.Values.vint.inj k) ∧
        r = Values.vseq.inj (if k ≤ 0 then l else l.drop k.toNat) := by
  simp only [seqDropV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l, ⟨_, hs, rfl⟩, k, ⟨_, hn, rfl⟩, rfl⟩; exact ⟨l, k, hs, hn, rfl⟩
  · rintro ⟨l, k, hs, hn, rfl⟩; exact ⟨l, ⟨_, hs, rfl⟩, k, ⟨_, hn, rfl⟩, rfl⟩

@[kanon_val] theorem seqInV_eq_some {s x : Option D.Val} {r : D.Val} :
    seqInV s x = some r ↔
      ∃ l v, s = some (Values.vseq.inj l) ∧ x = some v ∧
        r = KanonBool.Values.vbool.inj (decide (v ∈ l)) := by
  simp only [seqInV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l, ⟨_, hs, rfl⟩, v, hx, rfl⟩; exact ⟨l, v, hs, hx, rfl⟩
  · rintro ⟨l, v, hs, hx, rfl⟩; exact ⟨l, ⟨_, hs, rfl⟩, v, hx, rfl⟩

@[kanon_val] theorem seqUpdateV_eq_some {s i v : Option D.Val} {r : D.Val} :
    seqUpdateV s i v = some r ↔
      ∃ l idx e, s = some (Values.vseq.inj l) ∧ i = some (ViperInt.Values.vint.inj idx) ∧
        v = some e ∧ inBounds l idx ∧ r = Values.vseq.inj (l.set idx.toNat e) := by
  simp only [seqUpdateV, Option.bind_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨l, ⟨_, hs, rfl⟩, idx, ⟨_, hi, rfl⟩, e, hv, h⟩
    split at h
    · cases h; exact ⟨l, idx, e, hs, hi, hv, ‹_›, rfl⟩
    · cases h
  · rintro ⟨l, idx, e, hs, hi, hv, hb, rfl⟩
    exact ⟨l, ⟨_, hs, rfl⟩, idx, ⟨_, hi, rfl⟩, e, hv, by simp [hb]⟩

@[kanon_val] theorem seqRangedV_eq_some {lo hi : Option D.Val} {r : D.Val} :
    seqRangedV lo hi = some r ↔
      ∃ a b, lo = some (ViperInt.Values.vint.inj a) ∧ hi = some (ViperInt.Values.vint.inj b) ∧
        r = Values.vseq.inj (seqRangeList a b) := by
  simp only [seqRangedV, Option.bind_eq_some_iff, Option.map_eq_some_iff, Embed.proj_eq_some_iff]
  constructor
  · rintro ⟨a, ⟨_, ha, rfl⟩, b, ⟨_, hb, rfl⟩, rfl⟩; exact ⟨a, b, ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨a, ⟨_, ha, rfl⟩, b, ⟨_, hb, rfl⟩, rfl⟩

/-! ### Helper lemmas for `seqRangeList` and `List.take` -/

@[kanon_close_lemma] theorem seqRangeList_of_le {a b : Int} (h : b ≤ a) :
    seqRangeList (D := D) a b = [] := by
  unfold seqRangeList
  have hlt : ¬ (a < b) := by omega
  simp [hlt]

@[kanon_close_simp] theorem seqRangeList_self (a : Int) :
    seqRangeList (D := D) a a = [] :=
  seqRangeList_of_le (Int.le_refl a)

@[kanon_close_lemma] theorem seqRangeList_unit {a b : Int} (h : b = a + 1) :
    seqRangeList (D := D) a b = [ViperInt.Values.vint.inj a] := by
  subst h
  unfold seqRangeList
  have hlt : a < a + 1 := by omega
  have hsub : (a + 1 - a).toNat = 1 := by omega
  simp [hlt, hsub, List.range_succ]

@[kanon_close_simp] theorem seqRangeList_length (a b : Int) :
    ((seqRangeList (D := D) a b).length : Int) = if a < b then b - a else 0 := by
  unfold seqRangeList
  split
  · rename_i hlt
    simp only [List.length_map, List.length_range]
    omega
  · simp

@[kanon_close_lemma] theorem seqRangeList_getElem? {a b k : Int} (hk0 : 0 ≤ k) (hkb : k < b - a) :
    (seqRangeList (D := D) a b)[k.toNat]? = some (ViperInt.Values.vint.inj (a + k)) := by
  unfold seqRangeList
  have hlt : a < b := by omega
  have hkn : k.toNat < (b - a).toNat := by omega
  simp only [hlt, ite_true, List.getElem?_map, List.getElem?_range hkn, Option.map_some,
    Int.ofNat_eq_natCast]
  congr 2
  omega

@[kanon_close_simp] theorem mem_seqRangeList_iff (a b z : Int) :
    ViperInt.Values.vint.inj z ∈ seqRangeList (D := D) a b ↔ a ≤ z ∧ z < b := by
  unfold seqRangeList
  split
  · rename_i hlt
    simp only [List.mem_map, List.mem_range, Embed.inj_eq_iff, Int.ofNat_eq_natCast]
    constructor
    · rintro ⟨k, hk, rfl⟩; omega
    · rintro ⟨h1, h2⟩
      refine ⟨(z - a).toNat, ?_, ?_⟩ <;> omega
  · rename_i hge
    simp only [List.not_mem_nil, false_iff]
    omega

@[kanon_close_lemma] theorem take_singleton_of_pos {α : Type} {x : α} {k : Int} (h : 1 ≤ k) :
    (if k ≤ 0 then [] else List.take k.toNat [x]) = [x] := by
  have hnot : ¬ (k ≤ 0) := by omega
  have hk : 1 ≤ k.toNat := by omega
  simp only [hnot, ite_false]
  rcases Nat.exists_eq_add_of_le hk with ⟨m, hm⟩
  rw [hm, Nat.add_comm]
  simp

end

/-- The evaluation of a node, given the values of its children in every environment. -/
def Node.eval {D : Kanon.Dom} [KanonBool.Values D] [ViperInt.Values D] [Values D]
    (ρ : D.Env) (_t : D.Ty) : Node D.Ty (D.Env → Option D.Val) → Option D.Val
  | .SeqNil _ => some (Values.vseq.inj [])
  | .SeqSingleton x => seqSingletonV (x ρ)
  | .SeqAppend s1 s2 => seqAppendV (s1 ρ) (s2 ρ)
  | .SeqLength s => seqLengthV (s ρ)
  | .SeqAt s i => seqAtV (s ρ) (i ρ)
  | .SeqTake s n => seqTakeV (s ρ) (n ρ)
  | .SeqDrop s n => seqDropV (s ρ) (n ρ)
  | .SeqIn s x => seqInV (s ρ) (x ρ)
  | .SeqUpdate s i v => seqUpdateV (s ρ) (i ρ) (v ρ)
  | .SeqRanged lo hi => seqRangedV (lo ρ) (hi ρ)

theorem Node.eval_mono {D : Kanon.Dom} [KanonBool.Values D] [ViperInt.Values D] [Values D]
    (ρ : D.Env) (t : D.Ty) {n n' : Node D.Ty (D.Env → Option D.Val)}
    (h : n.Rel Sem.FLe n') : OLe (n.eval ρ t) (n'.eval ρ t) := by
  cases n <;> cases n' <;> simp only [Node.Rel] at h <;> (try contradiction)
  all_goals simp only [Node.eval]
  · exact OLe.refl _
  · rcases (h ρ).cases with h1 | h1 <;> simp [h1, seqSingletonV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2 ρ).cases with h2 | h2 <;>
      simp [h1, h2, seqAppendV]
  · rcases (h ρ).cases with h1 | h1 <;> simp [h1, seqLengthV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2 ρ).cases with h2 | h2 <;>
      simp [h1, h2, seqAtV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2 ρ).cases with h2 | h2 <;>
      simp [h1, h2, seqTakeV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2 ρ).cases with h2 | h2 <;>
      simp [h1, h2, seqDropV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2 ρ).cases with h2 | h2 <;>
      simp [h1, h2, seqInV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2.1 ρ).cases with h2 | h2 <;>
      rcases (h.2.2 ρ).cases with h3 | h3 <;> simp [h1, h2, h3, seqUpdateV]
  · rcases (h.1 ρ).cases with h1 | h1 <;> rcases (h.2 ρ).cases with h2 | h2 <;>
      simp [h1, h2, seqRangedV]

/-- The values of the sorts of the module: finite lists. -/
def Srt.val {D : Kanon.Dom} [Values D] : Srt D.Ty → D.Val → Prop
  | .TSeq _, v => ∃ l, v = Values.vseq.inj l

/-- Host oracles only strengthen guards; no assumption is needed for soundness. -/
def Oracle.Compat {S : Kanon.Sem}
    (_seq_on : Unit → Bool) (_seq_arg_safe : S.Term → Bool)
    (_record_seq : Unit → Bool) : Prop := True

end ViperSeq
