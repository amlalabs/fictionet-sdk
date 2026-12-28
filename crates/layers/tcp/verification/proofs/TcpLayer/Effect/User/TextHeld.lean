import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Output.Probing

/-! # `Conn::text_held`, the one place proofs read it

A SEND held new octets, so the row owes a segment. If the text waits for a closed window the probes of the
window take over from the keep-alives (`takesOver`), and the idle timer is armed again (`rearmedIf`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerIdleOn (idleOn idle_on_eq)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the idle timer runs on a row that probes a closed window. -/
def takesOver (row : conn.Conn B E) : Bool := idleOn row && probing row

/-- The row with its idle timer armed again if `over`. -/
abbrev rearmedIf (over : Bool) (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation := { row.incarnation with
      timers := { row.incarnation.timers with
        idle := if over then (armed row).incarnation.timers.idle else row.incarnation.timers.idle
        wake := if over then (armed row).incarnation.timers.wake else row.incarnation.timers.wake }
      keep_alive_at := if over then keepAliveAt row else row.incarnation.keep_alive_at
      user_timeout_at := if over then userTimeoutAt row else row.incarnation.user_timeout_at } }

/-- The effect lemma of `Conn::text_held`. -/
theorem text_held_eq (row : conn.Conn B E) :
    user.Conn.text_held iR iM eR eM row = ok (rearmedIf (takesOver row) { row with owes := true }) := by
  unfold user.Conn.text_held
  rw [idle_on_eq, bind_ok, probing_eq, bind_ok, arm_idle_eq]
  change (if idleOn row = true then if probing row = true then _ else _ else _) = _
  unfold takesOver
  cases idleOn row <;> cases probing row <;> rfl

end TcpEffect
