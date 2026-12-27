import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.flight_Flight_clear_groups

/-! # `flight.Flight.clear_groups` empties the flight table -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.clear_groups.keeps {E : Type _} (self : flight.Flight E)
    (out : flight.Flight E) (c : Nat) (h : (flight.Flight.clear_groups self).run = ok (out, c)) :
    FlightGrows self out 0 := by
  unfold flight.Flight.clear_groups at h
  explore_keep h

end fictionet_layer_tcp.Counted
