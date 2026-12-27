import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::cut_rows`, the one place proofs read it

`cut_rows` walks the record rows in order and counts those a new zone at the
name `x` in CLASS `class`, inside zone `outer` if any, takes a copy of
(`shares_cut`). `cut_rows_effect` states the walk as a `Fold` whose index steps
are `CutRows.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What record row `i` does to the count. -/
inductive CutRows.Step (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (outer : Option Usize) (i : Usize) : Usize → Usize → Prop
  | pass {n : Usize} (shares : responder.store.Server.shares_cut MI s i x «class» outer = ok false) :
      CutRows.Step s x «class» outer i n n
  | counted {n n' : Usize} (shares : responder.store.Server.shares_cut MI s i x «class» outer = ok true)
      (add : n + 1#usize = ok n') :
      CutRows.Step s x «class» outer i n n'

/-- The walk of `cut_rows` from record row `i` with the count so far. -/
def CutRows (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16) (outer : Option Usize) :
    Usize → Usize → Usize → Prop :=
  Fold s.records_len.val (CutRows.Step MI s x «class» outer) id

private theorem cut_rows_step (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (outer : Option Usize) (i : Usize) (n : Usize) (v : Usize) (hi : i.val < s.records_len.val) :
    responder.store.Server.cut_rows_loop MI s x «class» outer n i = ok v ↔
      ∃ n', ∃ i1 : Usize, FoldPast (CutRows.Step MI s x «class» outer) i n n' i1 (
        responder.store.Server.cut_rows_loop MI s x «class» outer n' i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.store.Server.cut_rows_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    obtain ⟨n1, hn, h⟩ := bind_ok_iff.mp h
    rw [hi1, bind_ok] at h
    refine ⟨n1, i1, { step := ?_, succ := hi1v, rest := h }⟩
    cases b
    · rw [ite_no Bool.false_ne_true] at hn
      rw [← DnsEffect.Lib.ok_inj hn]
      exact .pass hb
    · rw [ite_yes rfl] at hn
      exact .counted hb hn
  · rintro ⟨n', j, hpast⟩
    have he : j = i1 := usize_eq (hpast.succ.trans hi1v.symm)
    subst he
    cases hpast.step with
    | pass hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte, hi1, hpast.rest]
    | counted hb hn => simp only [hb, bind_ok, ↓reduceIte, hn, hi1, hpast.rest]

private theorem cut_rows_stop (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16)
    (outer : Option Usize) (i : Usize) (n : Usize) (hi : s.records_len.val ≤ i.val) :
    responder.store.Server.cut_rows_loop MI s x «class» outer n i = ok n := by
  rw [responder.store.Server.cut_rows_loop]
  have : ¬ i < s.records_len := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::cut_rows`: its walk from record row 0 with count 0. -/
theorem cut_rows_effect (s : responder.Server M Z R B O S X) (x : Slice U8) («class» : U16) (outer : Option Usize)
    (v : Usize) :
    responder.store.Server.cut_rows MI s x «class» outer = ok v ↔ CutRows MI s x «class» outer 0#usize 0#usize v :=
  fold_effect _ _ _ (fun n i => responder.store.Server.cut_rows_loop MI s x «class» outer n i)
    (fun i n v hi => cut_rows_step MI s x «class» outer i n v hi)
    (fun i n hi => cut_rows_stop MI s x «class» outer i n hi) 0#usize 0#usize v

end DnsEffect.Responder.Store
