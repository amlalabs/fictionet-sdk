import FictionetLayerTcpCounted.flight_Flight_group
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcpCounted.flight_Flight_oversized_loop

/-! # Rounds of `flight.Flight.oversized_loop`

One index a round below `self.len`: at most `10` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.oversized_loop_rounds_le {E : Type _} (coreconvertAsRefESliceRunInst :
    core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut
    E (Slice assemble.Run)) (self : flight.Flight E) (una : Std.U64) (mss : Std.U64) (cursor :
    Std.U64) (offset : Std.Usize) :
    Bounded (flight.Flight.oversized_loop coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self una mss cursor offset) (((self.len).val - offset.val) *
        10) := by
  generalize hk : (self.len).val - offset.val = k
  induction k using Nat.strong_induction_on generalizing una mss cursor offset with
  | _ k ih =>
  subst hk
  rw [flight.Flight.oversized_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next offset (self.len) (by scalar_tac)
    have IH : ∀ una mss cursor, Bounded (flight.Flight.oversized_loop coreconvertAsRefESliceRunInst
        coreconvertAsMutESliceRunInst self una mss cursor nxt) (((self.len).val - nxt.val) * 10) :=
      fun una mss cursor => ih _ (by scalar_tac) una mss cursor nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
