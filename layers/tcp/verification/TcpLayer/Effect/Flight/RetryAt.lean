import FictionetLayerTcp.Groups.flight_Flight_impl_retry_at

/-! # `Flight::retry_at`, the one place proofs read it

Returns `self.retry_at`.

`flight_retry_at_eq` is the only proof that unfolds `flight.Flight.impl.retry_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `Flight::retry_at`, the only proof that unfolds it. -/
theorem flight_retry_at_eq {E : Type _} (self : flight.Flight E) :
    flight.Flight.impl.retry_at self = ok self.retry_at := by
  unfold flight.Flight.impl.retry_at
  rfl

end TcpEffect
