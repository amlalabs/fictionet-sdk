import FictionetLayerTcp.Groups.flight_RESENT
import FictionetLayerTcp.Groups.flight_Flight_new

/-! # `Flight::new`, the one place proofs read it

Constructs an empty `Flight` with lazy capacity (`usize::MAX` when `arena` is
`some`, `0` when `none`), zero head/len/retry fields, and `PacketRun::EMPTY`
tail.

`flight_new_eq` is the only proof that unfolds `flight.Flight.new`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The empty `Flight` produced by `Flight::new arena`. -/
def flightNew {E : Type _} (arena : Option E) : flight.Flight E :=
  { arena,
    capacity := if core.option.Option.is_some arena then core.num.Usize.MAX else 0#usize,
    head := 0#usize,
    len := 0#usize,
    tail := flight.PacketRun.EMPTY,
    retry_at := 0#u64,
    retry_end := 0#u64,
    pending_packet_end := 0#u64,
    fin_packet_len := 0#u64,
    fin_resent := false,
    retry_fin := false }

/-- The effect lemma of `Flight::new`, the only proof that unfolds it. -/
theorem flight_new_eq {E : Type _} (arena : Option E) :
    flight.Flight.new arena = ok (flightNew arena) := by
  unfold flight.Flight.new flightNew
  cases arena <;> rfl

end TcpEffect
