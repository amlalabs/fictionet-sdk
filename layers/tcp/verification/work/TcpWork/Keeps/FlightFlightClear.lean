import TcpWork.Keeps.FlightFlightClearGroups
import TcpWork.Keeps.FlightFlightCancelRetry
import FictionetLayerTcp.Groups.flight_Flight_clear
import FictionetLayerTcpCounted.flight_Flight_clear

/-! # `flight.Flight.clear` empties the flight table -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.clear.keeps {E : Type _} (self : flight.Flight E)
    (out : flight.Flight E) (c : Nat) (h : (flight.Flight.clear self).run = ok (out, c)) :
    FlightGrows self out 0 := by
  unfold flight.Flight.clear at h
  explore_keep h

end fictionet_layer_tcp.Counted
