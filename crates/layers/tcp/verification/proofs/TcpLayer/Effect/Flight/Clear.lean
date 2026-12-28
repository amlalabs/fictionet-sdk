import FictionetLayerTcp.Groups.flight_Flight_clear_groups
import TcpLayer.Effect.Flight.ClearGroups
import TcpLayer.Effect.Flight.CancelRetry
import FictionetLayerTcp.Groups.flight_Flight_clear

/-! # `Flight::clear`, the one place proofs read it

Resets `head`, clears all packet groups, and cancels any active path-MTU retry.

`flight_clear_eq` is the only proof that unfolds `flight.Flight.clear`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The cleared `flight.Flight` produced by `Flight::clear`. -/
abbrev flightCleared {E : Type _} (self : flight.Flight E) : flight.Flight E :=
  flightCancelled { self with
    capacity := if core.option.Option.is_some self.arena then core.num.Usize.MAX else 0#usize,
    head := 0#usize,
    len := 0#usize,
    tail := { self.tail with packet_len := 0#u64 },
    fin_packet_len := 0#u64,
    fin_resent := false }

/-- The effect lemma of `Flight::clear`, the only proof that unfolds it. -/
theorem flight_clear_eq {E : Type _} (self : flight.Flight E) :
    flight.Flight.clear self = ok (flightCleared self) := by
  unfold flight.Flight.clear flightCleared
  cases core.option.Option.is_some self.arena <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, flight_clear_groups_eq, flight_cancel_retry_eq]

end TcpEffect
