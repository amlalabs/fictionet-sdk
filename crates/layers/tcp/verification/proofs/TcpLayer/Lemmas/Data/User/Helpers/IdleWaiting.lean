import TcpLayer.Effect.User.TextHeld
import TcpLayer.Lemmas.Data.User.Helpers.IdleLater
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.UserTimeoutMask

/-! # The idle timer once more waits to go

A SEND leaves text to go, a CLOSE the FIN (`waitingRow`). What waits for a closed window ends the deadlines of the
keep-alives (`rearmedIf`). So the deadlines are again those of the fields, and none is earlier than before. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpLayerTopInv
open TcpLayerTopTimersTickRow (keepAliveAt_val_eq userTimeoutAt_val_eq u64_val_le_far)
open TcpLayerTopTimersRowEmitResidual (userTimeoutDeadline_lt_far)

set_option autoImplicit false

namespace TcpLayerTopDataUser

variable {B E : Type} {row : conn.Conn B E} {held : ring.Ring B} {fin : conn.Fin} {over : Bool}

/-- The row with the text `held` and the FIN `fin` to send. -/
abbrev waitingRow (row : conn.Conn B E) (held : ring.Ring B) (fin : conn.Fin) : conn.Conn B E :=
  { row with send_buffer := held, incarnation.send.fin := fin }

/-- The deadlines of a running idle timer are those of the fields. -/
def DeadlinesExact (row : conn.Conn B E) : Prop :=
  row.keep_alive_at.val = keepAliveDeadline row ∧ row.user_timeout_at.val = userTimeoutDeadline row

/-- What `idle_deadlines_exact` says of the timer itself. -/
structure IdleExact (row : conn.Conn B E) : Prop where
  first : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val
  unasked : row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No
  off : row.idle = .Off →
    row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR ∧ row.keep_alive_owed = conn.KeepAlive.No
  on : row.idle = .On → DeadlinesExact row

/-- While a row probes a closed window, its user timeout runs only for what is undelivered. -/
private theorem userTimeout_held (half : TcpEffect.halfOpenPassive (waitingRow row held fin) = TcpEffect.halfOpenPassive row)
    (probing : TcpEffect.probing (waitingRow row held fin) = true) :
    userTimeoutDeadline (waitingRow row held fin) = userTimeoutDeadline row ∨
      userTimeoutDeadline (waitingRow row held fin) = seq.FAR.val := by
  unfold userTimeoutDeadline
  rw [probing, half, show TcpEffect.undelivered (waitingRow row held fin) = TcpEffect.undelivered row from rfl,
    show TcpEffect.resendAnswered (waitingRow row held fin) = TcpEffect.resendAnswered row from rfl]
  simp only [Bool.true_eq_false, and_false, ↓reduceIte]
  split_ifs <;> first | exact .inl rfl | exact .inr rfl | contradiction

/-- The idle timer is the first of its deadlines. -/
private theorem first_held (first : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val) :
    (TcpEffect.rearmedIf over (waitingRow row held fin)).timers.idle.val =
      min (TcpEffect.rearmedIf over (waitingRow row held fin)).keep_alive_at.val
        (TcpEffect.rearmedIf over (waitingRow row held fin)).user_timeout_at.val := by
  cases over with
  | true => exact TcpEffect.lesser_val _ _
  | false => exact first

private theorem deadlines_held (half : TcpEffect.halfOpenPassive (waitingRow row held fin) = TcpEffect.halfOpenPassive row)
    (same : over = false → row.idle = .On → TcpEffect.probing (waitingRow row held fin) = TcpEffect.probing row)
    (on : row.idle = .On)
    (past : row.send.iss.val ≤ row.send.una.val) (before : DeadlinesExact row) :
    DeadlinesExact (TcpEffect.rearmedIf over (waitingRow row held fin)) := by
  cases over with
  | true =>
    exact ⟨keepAliveAt_val_eq (waitingRow row held fin),
      userTimeoutAt_val_eq (waitingRow row held fin) fun _ => past⟩
  | false =>
    have same := same rfl on
    refine ⟨before.1.trans ?_, before.2.trans ?_⟩
    · change keepAliveDeadline row = keepAliveDeadline (waitingRow row held fin)
      unfold keepAliveDeadline
      rw [same]
    · change userTimeoutDeadline row = userTimeoutDeadline (waitingRow row held fin)
      unfold userTimeoutDeadline
      rw [same, half]
      rfl

/-- The deadlines go no earlier. -/
private theorem idleLater_held (half : TcpEffect.halfOpenPassive (waitingRow row held fin) = TcpEffect.halfOpenPassive row)
    (takes : over = true → TcpEffect.takesOver (waitingRow row held fin) = true)
    (same : over = false → row.idle = .On → TcpEffect.probing (waitingRow row held fin) = TcpEffect.probing row)
    (four : HasFourTuple row.state)
    (positive : row.user_timeout_ms ≠ seq.FAR → 1 ≤ row.user_timeout_ms.val)
    (past : row.send.iss.val ≤ row.send.una.val) (before : IdleExact row) :
    IdleLater row (TcpEffect.rearmedIf over (waitingRow row held fin)) := by
  cases over with
  | false =>
    exact .of_same rfl rfl id
  | true =>
    obtain ⟨runs, probing⟩ := Bool.and_eq_true_iff.mp (takes rfl)
    have on : row.idle = .On := by
      cases is : row.incarnation.idle with
      | On => exact is
      | Off => simp [TcpLayerIdleOn.idleOn, is] at runs
    have after := deadlines_held half same on past (before.on on)
    have noKeepAlive : (TcpEffect.rearmedIf true (waitingRow row held fin)).keep_alive_at.val = seq.FAR.val :=
      after.1.trans (keepAliveDeadline_of_probing probing)
    have user := (userTimeout_held half probing).imp (fun same => (after.2.trans same).trans (before.on on).2.symm) after.2.trans
    have armed := first_held (over := true) (held := held) (fin := fin) before.first
    rw [noKeepAlive, Nat.min_eq_right (u64_val_le_far _)] at armed
    refine ⟨fun runs none_ => ?_, ?_, fun runs _ => ?_, fun _ => ?_⟩
    · rcases user with same | far
      · exact runs (UScalar.eq_of_val_eq (same.trans (congrArg UScalar.val none_)))
      · exact runs (UScalar.eq_of_val_eq far)
    · rw [before.first, armed]
      rcases user with same | far
      · rw [same]; exact Nat.min_le_right _ _
      · rw [far]; exact (Nat.min_le_right _ _).trans (u64_val_le_far _)
    · have finite : (TcpEffect.rearmedIf true (waitingRow row held fin)).user_timeout_at ≠ seq.FAR := fun far =>
        runs (UScalar.eq_of_val_eq (armed.trans (congrArg UScalar.val far)))
      obtain ⟨on_, live, open_, why, -⟩ := userTimeoutDeadline_lt_far (TcpEffect.rearmedIf true (waitingRow row held fin))
        (after.2 ▸ Nat.lt_of_le_of_ne (u64_val_le_far _) fun far => finite (UScalar.eq_of_val_eq far)) four positive
      exact ⟨on, .inr ⟨finite, on_, live, open_, why⟩⟩
    · unfold WakeSettled
      simp only [↓reduceIte]
      exact TcpEffect.wakeOf_val _

/-- More waits to go: the idle timer goes no earlier, and its deadlines are again those of the fields. -/
theorem idle_of_waiting {after : conn.Conn B E} {owes changed active : Bool} {urgent : U64} {mask : U8}
    (shape : after = { TcpEffect.rearmedIf over (waitingRow row held fin) with
      owes, changed
      incarnation.send_cold := { row.incarnation.send_cold with urgent, urgent_active := active }
      incarnation.cold_mask := mask })
    (half : TcpEffect.halfOpenPassive (waitingRow row held fin) = TcpEffect.halfOpenPassive row)
    (takes : over = true → TcpEffect.takesOver (waitingRow row held fin) = true)
    (same : over = false → row.idle = .On → TcpEffect.probing (waitingRow row held fin) = TcpEffect.probing row)
    (mark : mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
    (four : HasFourTuple row.state) (positive : row.user_timeout_ms ≠ seq.FAR → 1 ≤ row.user_timeout_ms.val)
    (past : row.send.iss.val ≤ row.send.una.val) (before : IdleExact row) : IdleLater row after ∧ IdleExact after := by
  subst shape
  have later := idleLater_held half takes same four positive past before
  refine ⟨⟨later.user_timeout, later.later, later.eligible, later.wake⟩, first_held before.first, before.unasked,
    fun off => ?_, fun on => ?_⟩
  · cases over with
    | true => simp [TcpEffect.takesOver, TcpLayerIdleOn.idleOn, show row.incarnation.idle = .Off from off] at takes
    | false => exact before.off off
  · obtain ⟨keepAlive, user⟩ := deadlines_held half same on past (before.on on)
    exact ⟨keepAlive, user.trans (userTimeoutDeadline_mask (TcpEffect.rearmedIf over (waitingRow row held fin)) mark).symm⟩

end TcpLayerTopDataUser
