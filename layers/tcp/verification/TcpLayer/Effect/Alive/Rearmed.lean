import TcpLayer.Effect.Alive.PutOff

/-! # A row whose idle timer is armed again where it keeps one

`Conn::arm_idle` behind `Conn::idle_on` (`rearm_eq`). Every field but the two
deadlines, the idle timer and the wake time is the old one by definition. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with its idle timer armed again where it keeps one. -/
def rearmed (row : conn.Conn B E) : conn.Conn B E :=
  withMark row
    { cold := row.incarnation.cold_mask
      keepAlive := if TcpLayerIdleOn.idleOn row then keepAliveAt row else row.incarnation.keep_alive_at
      userTimeout := if TcpLayerIdleOn.idleOn row then userTimeoutAt row else row.incarnation.user_timeout_at
      idle := if TcpLayerIdleOn.idleOn row then idleAt row else row.incarnation.timers.idle
      wake := if TcpLayerIdleOn.idleOn row then wakeOf { row.incarnation.timers with idle := idleAt row }
        else row.incarnation.timers.wake }

theorem rearmed_on {row : conn.Conn B E} (on : TcpLayerIdleOn.idleOn row = true) : rearmed row = armed row := by
  unfold rearmed
  simp only [on, ↓reduceIte]

theorem rearmed_off {row : conn.Conn B E} (off : TcpLayerIdleOn.idleOn row = false) : rearmed row = row := by
  unfold rearmed
  simp only [off, Bool.false_eq_true, ↓reduceIte]

/-- Arming the idle timer behind `idle_on` answers the row re-armed. -/
theorem rearm_eq (row : conn.Conn B E) :
    (if TcpLayerIdleOn.idleOn row then alive.Conn.arm_idle iR iM eR eM row else ok row) = ok (rearmed row) := by
  cases on : TcpLayerIdleOn.idleOn row with
  | true => rw [rearmed_on on]; exact arm_idle_eq iR iM eR eM row
  | false => rw [rearmed_off on]; rfl

end TcpEffect
