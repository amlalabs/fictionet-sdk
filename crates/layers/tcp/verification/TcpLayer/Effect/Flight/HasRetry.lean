import FictionetLayerTcp.Groups.flight_Flight_has_retry

/-! # `Flight::has_retry`, the one place proofs read it

Returns `self.retry_end != 0`.

`flight_has_retry_eq` is the only proof that unfolds `flight.Flight.has_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `Flight::has_retry`, the only proof that unfolds it. -/
theorem flight_has_retry_eq {E : Type _} (self : flight.Flight E) :
    flight.Flight.has_retry self = ok (self.retry_end != 0#u64) := by
  unfold flight.Flight.has_retry
  rfl

end TcpEffect
