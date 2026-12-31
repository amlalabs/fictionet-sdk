import FictionetLayerTcpCounted.flight_Flight_drop_small_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `flight.Flight.drop_small_loop`

One group a round, read and written once: at most `6` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.drop_small_loop_rounds_le (i i1 i2 : Std.Usize) (pr : flight.PacketRun)
    (i3 : Std.U64) (count first after1 : Std.Usize) (small : Std.U64) (kept before : Std.Usize) (groups : Slice assemble.Run)
    («at» : Std.Usize) :
    Bounded (flight.Flight.drop_small_loop i i1 i2 pr i3 count first after1 small kept before groups «at»)
      ((i2.val - «at».val) * 6) := by
  generalize hk : i2.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing pr kept before groups «at» with
  | _ k ih =>
  subst hk
  rw [flight.Flight.drop_small_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» i2 (by scalar_tac)
    have IH : ∀ pr kept before groups, Bounded (flight.Flight.drop_small_loop i i1 i2 pr i3 count
        first after1 small kept before groups nxt) ((i2.val - nxt.val) * 6) :=
      fun pr kept before groups => ih _ (by scalar_tac) pr kept before groups nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
