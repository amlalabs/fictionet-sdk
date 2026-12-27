import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::move_below`, the one place proofs read it

`move_below` walks the record rows, carrying the server: each row of zone
`from` whose owner is strictly below the name `x` (`names::strictly_below`) is
written back with zone `to` (`set_row`). `move_below_effect` states the walk
as a `Fold` whose index steps are `MoveBelow.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Record row `i`, and whether it moves. -/
inductive MoveBelow.Test (s : responder.Server M Z R B O S X) («from» : Usize) (x : Slice U8) (i : Usize)
    (row : responder.RecordRow) : Bool → Prop
  | mk {o : Slice U8} {b v : Bool} (read : responder.store.Server.record MI s i = ok row)
      (octets : responder.store.Server.octets MI s = ok o)
      (below : responder.names.strictly_below o row.owner x 0#usize = ok b)
      (verdict : (row.zone = «from» && b) = v) : MoveBelow.Test s «from» x i row v

/-- What record row `i` does to the server. -/
inductive MoveBelow.Step («from» «to» : Usize) (x : Slice U8) (i : Usize) :
    responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop
  | pass {s : responder.Server M Z R B O S X} {row : responder.RecordRow}
      (test : MoveBelow.Test MI s «from» x i row false) : MoveBelow.Step «from» «to» x i s s
  | move {s s' : responder.Server M Z R B O S X} {row : responder.RecordRow}
      (test : MoveBelow.Test MI s «from» x i row true)
      (write : responder.store.Server.set_row MI s i { row with zone := «to» } = ok s') :
      MoveBelow.Step «from» «to» x i s s'

/-- The walk of `move_below` over the first `n` rows from row `i`. -/
def MoveBelow («from» «to» : Usize) (x : Slice U8) (n : Usize) :
    Usize → responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop :=
  Fold n.val (MoveBelow.Step MI «from» «to» x) id

private theorem move_below_step («from» «to» : Usize) (x : Slice U8) (n i : Usize)
    (s v : responder.Server M Z R B O S X) (hi : i.val < n.val) :
    responder.store.Server.move_below_loop MI s «from» «to» x n i = ok v ↔
      ∃ s', ∃ i1 : Usize, FoldPast (MoveBelow.Step MI «from» «to» x) i s s' i1 (
        responder.store.Server.move_below_loop MI s' «from» «to» x n i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i n hi
  have hlt : i < n := by scalar_tac
  rw [responder.store.Server.move_below_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    obtain ⟨s1, hs, h⟩ := bind_ok_iff.mp h
    rw [hi1, bind_ok] at h
    refine ⟨s1, i1, { step := ?_, succ := hi1v, rest := h }⟩
    by_cases hm : (row.zone = «from» && b) = true
    · rw [ite_yes hm] at hs
      exact .move (.mk hrow ho hb hm) hs
    · rw [ite_no hm] at hs
      rw [← DnsEffect.Lib.ok_inj hs]
      exact .pass (.mk hrow ho hb (Bool.eq_false_iff.mpr hm))
  · rintro ⟨s', j, hpast⟩
    have he : j = i1 := usize_eq (hpast.succ.trans hi1v.symm)
    subst he
    cases hpast.step with
    | pass test =>
      cases test with
      | mk hrow ho hb hm =>
        simp only [hrow, bind_ok, ho, hb, ite_no (Bool.eq_false_iff.mp hm), hi1, hpast.rest]
    | move test hs =>
      cases test with
      | mk hrow ho hb hm => simp only [hrow, bind_ok, ho, hb, ite_yes hm, hs, hi1, hpast.rest]

private theorem move_below_stop («from» «to» : Usize) (x : Slice U8) (n i : Usize)
    (s : responder.Server M Z R B O S X) (hi : n.val ≤ i.val) :
    responder.store.Server.move_below_loop MI s «from» «to» x n i = ok s := by
  rw [responder.store.Server.move_below_loop]
  have : ¬ i < n := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The effect of `Server::move_below`: its walk from row 0. -/
theorem move_below_effect (s : responder.Server M Z R B O S X) («from» «to» : Usize) (x : Slice U8)
    (s' : responder.Server M Z R B O S X) :
    responder.store.Server.move_below MI s «from» «to» x = ok s' ↔
      MoveBelow MI «from» «to» x s.records_len 0#usize s s' :=
  fold_effect _ _ _
    (fun t i => responder.store.Server.move_below_loop MI t «from» «to» x s.records_len i)
    (fun i t v hi => move_below_step MI «from» «to» x s.records_len i t v hi)
    (fun i t hi => move_below_stop MI «from» «to» x s.records_len i t hi) s 0#usize s'

end DnsEffect.Responder.Store
