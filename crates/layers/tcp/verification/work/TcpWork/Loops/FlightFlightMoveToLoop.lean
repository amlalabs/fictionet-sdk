import FictionetLayerTcpCounted.flight_Flight_move_to_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `flight.Flight.move_to_loop`

One group a round, read and written once: at most `5` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.move_to_loop_rounds_le (i i1 i2 : Std.Usize) (groups places : Slice assemble.Run)
    («at» : Std.Usize) :
    Bounded (flight.Flight.move_to_loop i i1 i2 groups places «at») ((i2.val - «at».val) * 5) := by
  generalize hk : i2.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing places «at» with
  | _ k ih =>
  subst hk
  rw [flight.Flight.move_to_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» i2 (by scalar_tac)
    have IH : ∀ places, Bounded (flight.Flight.move_to_loop i i1 i2 groups places nxt)
        ((i2.val - nxt.val) * 5) :=
      fun places => ih _ (by scalar_tac) places nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
