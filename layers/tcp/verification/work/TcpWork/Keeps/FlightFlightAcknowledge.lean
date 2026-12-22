import TcpWork.Keeps.FlightFlightAcknowledgeRetry
import FictionetLayerTcp.Groups.flight_Flight_acknowledge
import FictionetLayerTcpCounted.flight_Flight_acknowledge

/-! # `flight.Flight.acknowledge` keeps at most the groups it had -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.acknowledge.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) (out : Bool × flight.Flight E) (c : Nat)
    (h : (flight.Flight.acknowledge i1 i2 self una).run = ok (out, c)) :
    FlightGrows self out.2 0 := by
  unfold flight.Flight.acknowledge at h
  explore_keep h

end fictionet_layer_tcp.Counted
