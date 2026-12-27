import TcpWork.Explore.Tactic
import FictionetLayerTcpCounted.flight_Flight_cancel_retry

/-! # `flight.Flight.cancel_retry` keeps the flight table -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.cancel_retry.keeps {E : Type _} (self : flight.Flight E)
    (out : flight.Flight E) (c : Nat) (h : (flight.Flight.cancel_retry self).run = ok (out, c)) :
    FlightGrows self out 0 := by
  unfold flight.Flight.cancel_retry at h
  explore_keep h

end fictionet_layer_tcp.Counted
