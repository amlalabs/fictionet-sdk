import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::cut_rows`, the one place proofs read it

`cut_rows` walks the record rows in order and counts the NS rows of CLASS
`class`, of any zone, owned by the name `x` (`owned_by`): the cut a new zone
there shares. `cut_rows_effect` states the walk as a `Fold` whose index
steps are `CutRows.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What record row `i` does to the count. -/
inductive CutRows.Step (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) : Usize → Usize → Prop
  | other {row : responder.RecordRow} {n : Usize}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind = responder.store.NS) && (row.class = «class»)) ≠ true) :
      CutRows.Step s x «class» i n n
  | notOwned {row : responder.RecordRow} {n : Usize}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind = responder.store.NS) && (row.class = «class»)) = true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok false) :
      CutRows.Step s x «class» i n n
  | counted {row : responder.RecordRow} {n n' : Usize}
      (read : responder.store.Server.record MI s i = ok row)
      (cond : ((row.kind = responder.store.NS) && (row.class = «class»)) = true)
      (owned : responder.store.Server.owned_by MI s i x 0#usize = ok true)
      (add : n + 1#usize = ok n') :
      CutRows.Step s x «class» i n n'

/-- The walk of `cut_rows` from record row `i` with the count so far. -/
def CutRows (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16) :
    Usize → Usize → Usize → Prop :=
  Fold s.records_len.val (CutRows.Step MI s x «class») id

private theorem cut_rows_step (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) (n : Usize) (v : Usize) (hi : i.val < s.records_len.val) :
    responder.store.Server.cut_rows_loop MI s x «class» n i = ok v ↔
      ∃ n', ∃ i1 : Usize, FoldPast (CutRows.Step MI s x «class») i n n' i1 (
        responder.store.Server.cut_rows_loop MI s x «class» n' i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.cut_rows_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨n1, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
    rw [hi1] at hj
    have hj' := DnsEffect.Lib.ok_inj hj
    subst hj'
    refine ⟨n1, i1, { step := ?_, succ := hi1v, rest := h }⟩
    by_cases hc : ((row.kind = responder.store.NS) && (row.class = «class»)) = true
    · rw [ite_yes hc] at hp
      obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
      cases b
      · rw [ite_no Bool.false_ne_true] at hp
        rw [← DnsEffect.Lib.ok_inj hp]
        exact CutRows.Step.notOwned hrow hc hb
      · rw [ite_yes rfl] at hp
        exact CutRows.Step.counted hrow hc hb hp
    · rw [ite_no hc] at hp
      rw [← DnsEffect.Lib.ok_inj hp]
      exact CutRows.Step.other hrow hc
  · rintro ⟨n', j, hpast⟩
    have step := hpast.step; have hj := hpast.succ; have hf := hpast.rest
    have he : j = i1 := usize_eq (hj.trans hi1v.symm)
    subst he
    cases step with
    | other hrow hc =>
      simp only [hrow, bind_ok, ite_no hc, hi1, hf]
    | notOwned hrow hc hb =>
      simp only [hrow, bind_ok, ite_yes hc, hb, Bool.false_eq_true, ↓reduceIte, hi1, hf]
    | counted hrow hc hb hadd =>
      simp only [hrow, bind_ok, ite_yes hc, hb, ↓reduceIte, hadd, hi1, hf]

private theorem cut_rows_stop (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (i : Usize) (n : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.cut_rows_loop MI s x «class» n i = ok n := by
  rw [responder.store.Server.cut_rows_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::cut_rows`: its walk from record row 0 with count 0. -/
theorem cut_rows_effect (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (v : Usize) :
    responder.store.Server.cut_rows MI s x «class» = ok v ↔ CutRows MI s x «class» 0#usize 0#usize v :=
  fold_effect _ _ _ (fun n i => responder.store.Server.cut_rows_loop MI s x «class» n i)
    (fun i n v hi => cut_rows_step MI s x «class» i n v hi)
    (fun i n hi => cut_rows_stop MI s x «class» i n hi) 0#usize 0#usize v

end DnsEffect.Responder.Store
