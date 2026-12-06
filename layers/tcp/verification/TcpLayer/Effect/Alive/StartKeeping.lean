import FictionetLayerTcp
import TcpLayer.Effect.Alive.IdleOn

/-! # `Conn::start_keeping`, the one place proofs read it

When the row's idle state is already `On`, `start_keeping` leaves the row as it
was. Otherwise it clears any owed keep-alive and unanswered probe count, sets
`last_heard` and `keep_alive_from` to `now`, and sets `outstanding_since` to
`una_since` when data is in flight or `now` otherwise (`startKeepingRow`).
`start_keeping_eq` is the only proof that unfolds `alive.Conn.start_keeping`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `start_keeping` answers: unchanged when `idle` is `On`, otherwise
with its idle clocks initialized from `now` and `una_since`. -/
def startKeepingRow (row : conn.Conn B E) : conn.Conn B E :=
  match row.incarnation.idle with
  | .On => row
  | .Off =>
    { row with
      incarnation :=
        { row.incarnation with
          keep_alive_owed := .No
          probes_unanswered := 0#u8
          last_heard := row.now
          keep_alive_from := row.now
          outstanding_since :=
            if row.incarnation.send.max > row.incarnation.send.una then
              row.incarnation.retrans.una_since
            else row.now } }

/-- The effect lemma of `Conn::start_keeping`. -/
theorem start_keeping_eq (row : conn.Conn B E) :
    alive.Conn.start_keeping iR iM eR eM row = ok (startKeepingRow row) := by
  unfold alive.Conn.start_keeping startKeepingRow
  rw [TcpLayerIdleOn.idle_on_eq, bind_ok]
  cases h : row.incarnation.idle with
  | On =>
    simp only [TcpLayerIdleOn.idleOn, h, ↓reduceIte]
  | Off =>
    simp only [TcpLayerIdleOn.idleOn, h, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

end TcpEffect
