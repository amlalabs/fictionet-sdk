import FictionetLayerTcp.Groups.flight_Flight_cancel_retry

/-! # `Flight::cancel_retry`, the one place proofs read it

Clears the pending data and FIN repair, retaining packet history.

`flight_cancel_retry_eq` is the only proof that unfolds
`flight.Flight.cancel_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The unchanged flight history with its pending retry cleared. -/
abbrev flightCancelled {E : Type _} (self : flight.Flight E) : flight.Flight E :=
  { self with retry_end := 0#u64, pending_packet_end := 0#u64, retry_fin := false }

/-- The effect lemma of `Flight::cancel_retry`, the only proof that unfolds it. -/
theorem flight_cancel_retry_eq {E : Type _} (self : flight.Flight E) :
    flight.Flight.cancel_retry self = ok (flightCancelled self) := by
  unfold flight.Flight.cancel_retry
  rfl

end TcpEffect
