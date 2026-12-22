import TcpWork.Calls.FlightFlightDiscardAckedGroups
import TcpWork.Flight.FlightOversized
import FictionetLayerTcp.Groups.flight_Flight_begin_retry
import FictionetLayerTcpCounted.flight_Flight_begin_retry

/-! # The work of `flight.Flight.begin_retry`

The acknowledged groups dropped, then the flight walked for an oversized
group: linear in the flight's `len`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.begin_retry.work {E : Type _}
    (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run))
    (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una max mss : Std.U64) (retry_fin : Bool) :
    Bounded (flight.Flight.begin_retry coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst
      self una max mss retry_fin)
      (20 + flight.Flight.clear_groups.cost + flight.Flight.cancel_retry.cost +
        self.len.val * 18) := by
  unfold flight.Flight.begin_retry
  apply Bounded.bind_tick_sub _ (by omega)
  refine Bounded.bind_sub (flight.Flight.discard_acked_groups.work _ _ self una)
    (fun f c h => ?_) (by omega)
  have hlen := flight.Flight.discard_acked_groups_len _ _ self una h
  have hlog := Nat.log2_le_self f.len.val
  have over := flight.Flight.oversized.work coreconvertAsRefESliceRunInst
    coreconvertAsMutESliceRunInst
  bound_done

end fictionet_layer_tcp.Counted
