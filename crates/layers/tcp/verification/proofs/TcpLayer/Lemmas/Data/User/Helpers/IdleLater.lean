import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # A call of the user moves the idle timer no earlier

SEND ends the deadlines of the keep-alives when its text waits for a closed window, and no other call that only
moves data touches the idle timer. So the timer goes no earlier, and one that still runs is one that ran. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataUser

variable {B E : Type}

/-- The earliest of the timers, as `timers_wake_eq` says it. -/
def WakeSettled (row : conn.Conn B E) : Prop :=
  row.timers.wake.val = min row.timers.retransmit.val (min row.timers.ack.val
    (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val)))

/-- The idle timer of `after` against that of `before`. -/
structure IdleLater (before after : conn.Conn B E) : Prop where
  user_timeout : after.user_timeout_at ≠ seq.FAR → before.user_timeout_at ≠ seq.FAR
  later : before.timers.idle.val ≤ after.timers.idle.val
  eligible : after.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive before → IdleEligibleOrUserTimeoutActive after
  wake : WakeSettled before → WakeSettled after

theorem IdleLater.of_same {before after : conn.Conn B E} (user_timeout : after.user_timeout_at = before.user_timeout_at)
    (timers : after.timers = before.timers)
    (eligible : IdleEligibleOrUserTimeoutActive before → IdleEligibleOrUserTimeoutActive after) :
    IdleLater before after where
  user_timeout := by rw [user_timeout]; exact id
  later := by rw [timers]
  eligible _ := eligible
  wake := by unfold WakeSettled; rw [timers]; exact id

/-- A timer that runs is one that ran. -/
theorem IdleLater.ran {before after : conn.Conn B E} (kept : IdleLater before after)
    (runs : after.timers.idle ≠ seq.FAR) : before.timers.idle ≠ seq.FAR := fun far =>
  runs (UScalar.eq_of_val_eq (Nat.le_antisymm (TcpLayerTopTimersTickRow.u64_val_le_far _) (far ▸ kept.later)))

end TcpLayerTopDataUser
