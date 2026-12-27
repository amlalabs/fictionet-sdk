import FictionetLayerTcp.Groups.flight_Flight_retries_fin

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem flight_retries_fin_eq {E : Type _} (self : flight.Flight E) :
    flight.Flight.retries_fin self = ok self.retry_fin := by
  unfold flight.Flight.retries_fin
  rfl

end TcpEffect
