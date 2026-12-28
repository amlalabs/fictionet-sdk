import FictionetLayerTcpCounted.flight_Flight_group
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.flight_Flight_went_once_loop

/-! # Rounds of `flight.Flight.went_once_loop`

One index a round below `self.len`: at most `10` steps a round, and the test
that ends the walk past the last group. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.went_once_loop_rounds_le {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) («end» : Std.U64) (offset : Std.Usize) («at» : Std.U64) :
    Bounded (flight.Flight.went_once_loop i1 i2 self «end» offset «at»)
      (1 + (self.len.val - offset.val) * 10) := by
  generalize hk : self.len.val - offset.val = k
  induction k using Nat.strong_induction_on generalizing offset «at» with
  | _ k ih =>
  subst hk
  rw [flight.Flight.went_once_loop]
  by_cases past : offset >= self.len
  · rw [ite_eq_left past]
    bound_done
  · rw [ite_eq_right past]
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next offset self.len (by scalar_tac)
    have IH : ∀ «at», Bounded (flight.Flight.went_once_loop i1 i2 self «end» nxt «at»)
        (1 + (self.len.val - nxt.val) * 10) :=
      fun «at» => ih _ (by scalar_tac) nxt «at» rfl
    clear ih
    bound_done

end fictionet_layer_tcp.Counted
