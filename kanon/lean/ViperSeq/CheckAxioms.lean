import Generated.ViperSeq.Soundness

-- Verify zero `sorryAx` across all 27 Seq rule arms and 2 Bool.sure_neq clauses.
#print axioms ViperSeq.Seq.seq_append.r_empty_l.sound
#print axioms ViperSeq.Seq.seq_append.r_empty_r.sound
#print axioms ViperSeq.Seq.seq_length.r_empty.sound
#print axioms ViperSeq.Seq.seq_length.r_unit.sound
#print axioms ViperSeq.Seq.seq_length.r_append.sound
#print axioms ViperSeq.Seq.seq_length.r_update.sound
#print axioms ViperSeq.Seq.seq_length.r_ranged_lits.sound
#print axioms ViperSeq.Seq.seq_at.r_unit_zero.sound
#print axioms ViperSeq.Seq.seq_at.r_append_unit_zero.sound
#print axioms ViperSeq.Seq.seq_at.r_update_same.sound
#print axioms ViperSeq.Seq.seq_at.r_ranged_lits.sound
#print axioms ViperSeq.Seq.seq_take.r_empty.sound
#print axioms ViperSeq.Seq.seq_take.r_nonpos.sound
#print axioms ViperSeq.Seq.seq_take.r_unit_pos.sound
#print axioms ViperSeq.Seq.seq_drop.r_empty.sound
#print axioms ViperSeq.Seq.seq_drop.r_nonpos.sound
#print axioms ViperSeq.Seq.seq_drop.r_unit_pos.sound
#print axioms ViperSeq.Seq.seq_in.r_empty.sound
#print axioms ViperSeq.Seq.seq_in.r_unit.sound
#print axioms ViperSeq.Seq.seq_in.r_append.sound
#print axioms ViperSeq.Seq.seq_in.r_ranged.sound
#print axioms ViperSeq.Seq.seq_update.r_unit_zero.sound
#print axioms ViperSeq.Seq.seq_ranged.r_empty_lits.sound
#print axioms ViperSeq.Seq.seq_ranged.r_same.sound
#print axioms ViperSeq.Seq.seq_ranged.r_unit_lits.sound
#print axioms ViperSeq.Bool.eq.r_seq_nil_unit.sound
#print axioms ViperSeq.Bool.eq.r_seq_unit_unit.sound
#print axioms ViperSeq.Bool.sure_neq.c1.ok
#print axioms ViperSeq.Bool.sure_neq.c2.ok
