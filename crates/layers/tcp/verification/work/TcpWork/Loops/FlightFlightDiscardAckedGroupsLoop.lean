import FictionetLayerTcpCounted.flight_PacketRun_unpack
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.flight_Flight_discard_acked_groups_loop

/-! # Rounds of `flight.Flight.discard_acked_groups_loop`

The group count `i2` drops by one a round while above `1`: at most `3`
steps a round (the step, `flight.PacketRun.unpack` and `flight.index`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.discard_acked_groups_loop_rounds_le (i : Std.Usize) (i1 : Std.Usize)
    (i2 : Std.Usize) (una : Std.U64) (groups : Slice assemble.Run) :
    Bounded (flight.Flight.discard_acked_groups_loop i i1 i2 una groups) ((i2.val - 1) * 3) := by
  generalize hk : i2.val - 1 = k
  induction k using Nat.strong_induction_on generalizing i1 i2 with
  | _ k ih =>
  subst hk
  rw [flight.Flight.discard_acked_groups_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, -⟩ :=
      Library.ok_of_spec (UScalar.sub_spec (x := i2) (y := 1#usize) (by scalar_tac))
    have hnxtv := Counted.uscalar_sub_ok hnxt
    have IH : ∀ i1, Bounded (flight.Flight.discard_acked_groups_loop i i1 nxt una groups)
        ((nxt.val - 1) * 3) :=
      fun i1 => ih _ (by scalar_tac) i1 nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
