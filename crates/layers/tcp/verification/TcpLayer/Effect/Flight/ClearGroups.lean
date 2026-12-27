import FictionetLayerTcp.Groups.flight_Flight_clear_groups

/-! # `Flight::clear_groups`, the one place proofs read it

Clears all tracked packet groups by setting `len := 0` and
`tail.packet_len := 0`.

`flight_clear_groups_eq` is the only proof that unfolds
`flight.Flight.clear_groups`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `Flight::clear_groups`, the only proof that unfolds it. -/
theorem flight_clear_groups_eq {E : Type _} (self : flight.Flight E) :
    flight.Flight.clear_groups self =
      ok { self with len := 0#usize, tail := { self.tail with packet_len := 0#u64 } } := by
  unfold flight.Flight.clear_groups
  rfl

end TcpEffect
