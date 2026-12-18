import Generated.ViperSeq.Statements.Seq.seq_take
import Generated.ViperSeq.Statements.Seq.seq_at

/-!
# Hand-written arm proofs for `ViperSeq`

`kanon_proof%` closes 25/27 rule arms automatically; the two remaining arms
(`seq_take.r_nonpos` and `seq_at.r_ranged_lits`) are proved directly below.
-/

namespace ViperSeq

open Classical Kanon

private theorem firstSome_singleton_getD {α : Type} (x y : α) :
    (firstSome [some x]).getD y = x := rfl

@[kanon_arm] theorem seq_take_nonpos : Seq.seq_take.r_nonpos.main.Stmt := by
  intro S _ _ _ _ _ _ O _ v1 n t3 hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hn, _⟩ := hg
  refine Sem.Refines.intro (fun w => ?_) (fun ρ v w _ e => ?_)
  · simp only [Seq.seq_take.spec, WT_mk, Node.wt, Node.All] at w
    obtain ⟨⟨⟨a, ha⟩, _, _⟩, _, _⟩ := w
    simp only [Seq.seq_take.spec, ha, sortProj_sort, firstSome_singleton_getD, Seq.empty,
      WT_mk, Node.wt, Node.All, seq_nil_wt, ty_mk]
    exact ⟨⟨⟨⟨a, rfl⟩, trivial⟩, trivial⟩, trivial⟩
  · simp only [Seq.seq_take.spec, WT_mk, Node.wt, Node.All] at w
    obtain ⟨⟨⟨a, ha⟩, _, _⟩, _, _⟩ := w
    simp only [Seq.seq_take.spec, ev_mk, Node.map, Node.eval, ViperInt.ev_mk, ViperInt.Node.map,
      ViperInt.Node.eval, seqTakeV_eq_some, Option.some.injEq, Embed.inj_eq_iff] at e
    obtain ⟨l, k, _, rfl, rfl⟩ := e
    simp only [ha, sortProj_sort, firstSome_singleton_getD, Seq.empty,
      ev_mk, Node.map, Node.eval, hn, ite_true]

@[kanon_arm] theorem seq_at_ranged_lits : Seq.seq_at.r_ranged_lits.main.Stmt := by
  intro S _ _ _ _ _ _ O _ a t3 b t5 t6 k t8 hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hk0, hkb, _⟩ := hg
  refine Sem.Refines.intro (fun w => ?_) (fun ρ v _ _ e => ?_)
  · simp only [Seq.seq_at.spec, WT_mk, Node.wt, Node.All, ty_mk] at w
    obtain ⟨⟨elt, h1, _, hres⟩, ⟨⟨_, _, ht6⟩, _, _⟩, _⟩ := w
    rw [ht6] at h1
    have helt : elt = ViperInt.sort .TInt := by
      have := congrArg ViperSeq.sortProj h1
      simp only [sortProj_sort, Option.some.injEq, Srt.TSeq.injEq] at this
      exact this.symm
    subst helt
    simp only [Seq.seq_at.spec, ViperInt.WT_mk, ViperInt.Node.wt, ViperInt.Node.All,
      ViperInt.ty_mk, ty_mk]
    exact ⟨⟨trivial, trivial⟩, hres.symm⟩
  · simp only [Seq.seq_at.spec, ev_mk, Node.map, Node.eval, ViperInt.ev_mk, ViperInt.Node.map,
      ViperInt.Node.eval, seqAtV_eq_some, seqRangedV_eq_some, Option.some.injEq,
      Embed.inj_eq_iff] at e
    obtain ⟨l, idx, ⟨a', b', rfl, rfl, rfl⟩, rfl, _, hget⟩ := e
    rw [seqRangeList_getElem? hk0 hkb] at hget
    cases hget
    simp only [ViperInt.ev_mk, ViperInt.Node.map, ViperInt.Node.eval]

end ViperSeq
