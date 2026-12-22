import TcpWork.Keeps.FlightFlightDiscardAckedGroups
import TcpWork.Keeps.FlightFlightCancelRetry
import FictionetLayerTcp.Groups.flight_Flight_acknowledge_retry
import FictionetLayerTcpCounted.flight_Flight_acknowledge_retry

/-! # `flight.Flight.acknowledge_retry` keeps at most the groups it had -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.acknowledge_retry.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) (out : Bool × flight.Flight E) (c : Nat)
    (h : (flight.Flight.acknowledge_retry i1 i2 self una).run = ok (out, c)) :
    FlightGrows self out.2 0 := by
  unfold flight.Flight.acknowledge_retry at h
  explore_keep h

end fictionet_layer_tcp.Counted
