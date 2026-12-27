import TcpWork.Calls.FlightFlightAcknowledgeRetry
import FictionetLayerTcp.Groups.flight_Flight_acknowledge
import FictionetLayerTcp.Groups.flight_Flight_has_retry
import FictionetLayerTcpCounted.flight_Flight_acknowledge
import FictionetLayerTcpCounted.flight_Flight_has_retry

/-! # Work of `flight.Flight.acknowledge`

Whether a path retry runs, and if so `acknowledge_retry`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.acknowledge.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) :
    Bounded (flight.Flight.acknowledge i1 i2 self una)
      (4 + 3 * self.len.val + flight.Flight.has_retry.cost + flight.Flight.cancel_retry.cost +
        seq.max64.cost) := by
  unfold flight.Flight.acknowledge
  bound_done

end fictionet_layer_tcp.Counted
