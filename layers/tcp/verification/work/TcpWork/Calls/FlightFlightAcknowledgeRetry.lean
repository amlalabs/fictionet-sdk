import TcpWork.Calls.FlightFlightDiscardAckedGroups
import FictionetLayerTcp.Groups.flight_Flight_acknowledge_retry
import FictionetLayerTcpCounted.seq_max64
import FictionetLayerTcpCounted.flight_Flight_acknowledge_retry

/-! # Work of `flight.Flight.acknowledge_retry`

The acknowledged groups dropped (`discard_acked_groups`, three steps a
group of the table), then a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.acknowledge_retry.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) :
    Bounded (flight.Flight.acknowledge_retry i1 i2 self una)
      (3 + 3 * self.len.val + flight.Flight.cancel_retry.cost + seq.max64.cost) := by
  unfold flight.Flight.acknowledge_retry
  bound_done

end fictionet_layer_tcp.Counted
