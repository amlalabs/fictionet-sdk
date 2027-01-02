import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.ArmIdleWithFar
import TcpLayer.Lemmas.Timers.Burst.Rows.CloseRowTicking
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

/-! # `idle_due` does not raise a row's burst measure

A run of `idle_due` that keeps the row open writes only its keep-alive and idle fields and leaves its idle
timer unreached (`idle_due_open`); a run that closes it stops every timer (`idle_due_closes`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersBurstSent (timerReached_of_not)

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {now : U64} {row row' : conn.Conn B E}

/-- The fields the idle timer writes on a row it leaves open. A delayed ACK is kept, or owed now. -/
structure IdleKept (row row' : conn.Conn B E) : Prop where
  frame : row' = { row with
    incarnation.keep_alive_owed := row'.incarnation.keep_alive_owed
    incarnation.keep_alive_from := row'.incarnation.keep_alive_from
    incarnation.ack_owed := row'.incarnation.ack_owed
    incarnation.keep_alive_at := row'.incarnation.keep_alive_at
    incarnation.user_timeout_at := row'.incarnation.user_timeout_at
    incarnation.timers.ack := row'.incarnation.timers.ack
    incarnation.timers.idle := row'.incarnation.timers.idle
    incarnation.timers.wake := row'.incarnation.timers.wake }
  ack : row'.incarnation.timers.ack = seq.FAR ∨ row'.incarnation.timers.ack = row.incarnation.timers.ack

/-- An idle timer that leaves the row open has not come after the run. -/
structure IdleQuiet (now : U64) (row row' : conn.Conn B E) : Prop extends IdleKept row row' where
  idle : timerReached row'.incarnation.timers.idle now = 0
  same : timerReached row.incarnation.timers.idle now = 0 → row' = row
  cached : row'.timers.idle.val ≤ min (kaDeadline row') (userTimeoutDeadline row')

theorem IdleKept.ack_le (kept : IdleKept row row') :
    timerReached row'.incarnation.timers.ack now ≤ timerReached row.incarnation.timers.ack now := by
  rcases kept.ack with far | same
  · rw [far, timerReached_far]; exact Nat.zero_le _
  · rw [same]

theorem IdleKept.probeWork_le (kept : IdleKept row row') : probeWork now row' ≤ probeWork now row := by
  have ack := kept.ack
  rw [kept.frame]
  exact TcpLayerTopTimersBurst.probeWork_le id id rfl .rfl ack le_rfl fun _ => le_max_right _ _

/-- A keep-alive that leaves the row open stops its own deadline and brings the user timeout no nearer. -/
private theorem keep_alive_open {kept : conn.Conn B E} (from_ : row.incarnation.keep_alive_from.val ≤ now.val)
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok (false, kept)) :
    IdleKept row kept ∧ kaDeadline kept = seq.FAR.val ∧
      userTimeoutDeadline row ≤ userTimeoutDeadline kept := by
  match (TcpEffect.keep_alive_due_effect iR iM eR eM row now _).mp run with
  | .owed .. =>
    exact ⟨⟨rfl, .inr rfl⟩, by simp [kaDeadline, keepAliveDeadline], le_of_eq rfl⟩
  | .owedAck .. =>
    exact ⟨⟨rfl, .inl rfl⟩, by simp [kaDeadline, keepAliveDeadline, TcpEffect.owedAckRow], le_of_eq rfl⟩
  | .restart (not_owed := not_owed) =>
    refine ⟨⟨rfl, .inr rfl⟩, ?_, ?_⟩
    · unfold kaDeadline keepAliveDeadline
      by_cases elig : TcpEffect.KeepAliveEligible row.incarnation.state
      · by_cases flat : row.incarnation.send.max = row.incarnation.send.una
        · have probing : TcpEffect.probing row = true := by simpa using fun quiet => not_owed ⟨elig, flat, quiet⟩
          exact ite_eq_left (.inr (.inr (.inr (.inr probing))))
        · exact ite_eq_left (.inr (.inr (.inl flat)))
      · refine ite_eq_left (.inr (.inl ?_))
        cases state : row.incarnation.state <;> simp [state, TcpEffect.KeepAliveEligible] at elig ⊢
    · let restarted := { row with incarnation.keep_alive_from := now }
      change userTimeoutDeadline row ≤ userTimeoutDeadline restarted
      have waiting : TcpEffect.undelivered restarted = TcpEffect.undelivered row := rfl
      have probing : TcpEffect.probing restarted = TcpEffect.probing row := rfl
      have passive : TcpEffect.halfOpenPassive restarted = TcpEffect.halfOpenPassive row := rfl
      have left : TcpEffect.resendLeft restarted = TcpEffect.resendLeft row := rfl
      have until_ : TcpEffect.resendUntil restarted = TcpEffect.resendUntil row := rfl
      have answered : TcpEffect.resendAnswered restarted = TcpEffect.resendAnswered row := rfl
      have since : TcpEffect.undeliveredSince restarted = TcpEffect.undeliveredSince row := rfl
      unfold userTimeoutDeadline
      rw [waiting, probing, passive, left, until_, answered, since]
      dsimp only [restarted, conn.Conn.state, conn.Conn.send, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
        conn.Conn.retrans, conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
      split_ifs <;> first
        | exact le_rfl
        | exact max_le_max le_rfl (min_le_min (Nat.add_le_add_right from_ _) le_rfl)

private theorem armed_kept (row : conn.Conn B E) : IdleKept row (TcpEffect.armed row) := ⟨rfl, .inr rfl⟩

/-- Armed again while the user timeout has not come, the idle timer has not come. -/
private theorem rearmed (from_ : row.incarnation.keep_alive_from.val ≤ now.val) (deadlines : IdleDeadlineOk row)
    (early : ¬ (userTimeoutDeadline row < seq.FAR.val ∧ userTimeoutDeadline row ≤ now.val))
    (run : TcpEffect.IdleDueRearm iR iM eR eM row now (false, row')) :
    IdleKept row row' ∧ timerReached row'.incarnation.timers.idle now = 0 ∧
      row'.timers.idle.val ≤ min (kaDeadline row') (userTimeoutDeadline row') := by
  cases run with
  | noKeepAlive unreached arm =>
    have cached := arm_idle_cache_bound iR iM eR eM _ _ deadlines.2.2.2.2 arm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, idle, _, _⟩ :=
      arm_idle_spec_with_far iR iM eR eM _ _ deadlines.2.2.2.2 arm
    have unreached := mt (TcpLayerTier1.reached_iff _ now false unreached).mpr Bool.false_ne_true
    have least := deadlines.2.1
    rw [TcpEffect.arm_idle_eq] at arm
    obtain rfl := ok_inj arm
    refine ⟨armed_kept row, timerReached_of_not _ _ ?_, cached⟩
    rw [idle]
    omega
  | @keepAlive kept _ _ keep arm =>
    obtain ⟨open_, stopped, later⟩ := keep_alive_open from_ keep
    have iss : HasFourTuple kept.state → kept.send.iss.val ≤ kept.send.una.val := by
      rw [open_.frame]; exact deadlines.2.2.2.2
    have cached := arm_idle_cache_bound iR iM eR eM _ _ iss arm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, idle, _, _⟩ :=
      arm_idle_spec_with_far iR iM eR eM _ _ iss arm
    rw [TcpEffect.arm_idle_eq] at arm
    obtain rfl := ok_inj arm
    refine ⟨⟨?_, open_.ack⟩, timerReached_of_not _ _ ?_, cached⟩
    · have frame := open_.frame
      generalize kept.incarnation.keep_alive_owed = a, kept.incarnation.keep_alive_from = b at frame
      rw [frame]
    · rw [idle, stopped]
      omega

/-- **`idle_due` that keeps the row open** writes only the idle fields and leaves the idle timer unreached. -/
theorem idle_due_open (from_ : row.incarnation.keep_alive_from.val ≤ now.val) (deadlines : IdleDeadlineOk row)
    (run : alive.Conn.idle_due iR iM eR eM row now = ok (false, row')) : IdleQuiet now row row' := by
  have least := deadlines.1
  cases (TcpEffect.idle_due_effect iR iM eR eM row now _).mp run with
  | quiet _ _ unreached _ =>
    have unreached := mt (TcpLayerTier1.reached_iff _ now false unreached).mpr Bool.false_ne_true
    exact ⟨⟨rfl, .inr rfl⟩, timerReached_of_not _ _ (unreached ·.symm), fun _ => rfl,
      deadlines.1 ▸ min_le_min deadlines.2.1 deadlines.2.2.1⟩
  | answered _ reached _ answered rearm =>
    have reached := (TcpLayerTier1.reached_iff _ now true reached).mp rfl
    have far : userTimeoutDeadline row = seq.FAR.val := by
      have different : (row.incarnation.send.una == row.incarnation.send.iss) = false :=
        beq_eq_false_iff_ne.mpr fun same => answered.2.2.ne (congrArg UScalar.val same.symm)
      unfold userTimeoutDeadline
      exact ite_eq_iff'.mpr ⟨fun _ => rfl, fun _ => ite_eq_left ⟨answered.1, answered.2.1, different⟩⟩
    obtain ⟨kept, idle, cached⟩ := rearmed from_ deadlines (fun come => absurd far come.1.ne) rearm
    refine ⟨kept, idle, fun unreached => ?_, cached⟩
    simp only [timerReached, ite_eq_right_iff, one_ne_zero, imp_false] at unreached
    omega
  | rearm _ early reached _ rearm =>
    have reached := (TcpLayerTier1.reached_iff _ now true reached).mp rfl
    have early := mt (TcpLayerTier1.reached_iff _ now false early).mpr Bool.false_ne_true
    have later := deadlines.2.2.1
    obtain ⟨kept, idle, cached⟩ := rearmed from_ deadlines (by omega) rearm
    refine ⟨kept, idle, fun unreached => ?_, cached⟩
    simp only [timerReached, ite_eq_right_iff, one_ne_zero, imp_false] at unreached
    omega

/-- **`idle_due` that closes the row** stops every timer. The idle timer had come, or the row was open. -/
theorem idle_due_closes (deadlines : IdleDeadlineOk row)
    (run : alive.Conn.idle_due iR iM eR eM row now = ok (true, row')) :
    probeAnsBit row' ≤ probeAnsBit row ∧ tickingCount now row' = 0 ∧
      (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ .Closed) ∧
      (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  have least := deadlines.1
  have come (reached : row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val) :
      timerReached row.incarnation.timers.idle now = 1 := ite_eq_left reached.symm
  have aborts (reached : row.incarnation.timers.idle.val ≤ now.val ∧ row.incarnation.timers.idle.val < seq.FAR.val)
      (rearm : TcpEffect.IdleDueRearm iR iM eR eM row now (true, row')) :
      probeAnsBit row' ≤ probeAnsBit row ∧ tickingCount now row' = 0 ∧
        (timerReached row.incarnation.timers.idle now = 1 ∨ row.incarnation.state ≠ .Closed) ∧
        (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    cases rearm with
    | keepAliveClosed _ keep =>
      match (TcpEffect.keep_alive_due_effect iR iM eR eM row now _).mp keep with
      | .abort (queue := queue) (delete := deleted) .. =>
        obtain ⟨_, _, _, _, rs, queue', deleted', none_, _, _, _, closed⟩ :=
          TcpLayerTopTimersTickRow.keep_alive_abort_row_spec iR iM eR eM row
        obtain rfl := ok_inj (queue.symm.trans queue')
        obtain rfl := ok_inj (deleted.symm.trans deleted')
        unfold alive.Conn.delete_timed_out at deleted
        rw [TcpEffect.flush_and_close_eq] at deleted
        obtain ⟨_, ticking, _, clear, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' deleted
        refine ⟨?_, ticking, .inl (come reached), clear⟩
        have answered : row'.incarnation.probe_answered = row.incarnation.probe_answered := by rw [closed]
        have fresh : row'.reopen.from_tw = false := by
          rw [show row'.reopen = rs by rw [closed], ← none_, ← reopenState_NONE_lit]
        unfold probeAnsBit
        rw [fresh, answered]
        cases row.reopen.from_tw <;> simp
  cases (TcpEffect.idle_due_effect iR iM eR eM row now _).mp run with
  | answered _ reached _ _ rearm =>
    have reached := (TcpLayerTier1.reached_iff _ now true reached).mp rfl
    exact aborts (by omega) rearm
  | rearm _ _ reached _ rearm => exact aborts ((TcpLayerTier1.reached_iff _ now true reached).mp rfl) rearm
  | close _ reached _ timedOut _ _ _ _ closes =>
    obtain ⟨answered, ticking, _, clear, _, _⟩ := close_row_ticking_zero iR iM eR eM now _ row' closes
    refine ⟨answered, ticking, ?_, clear⟩
    rcases timedOut with rfl | far
    · have reached := (TcpLayerTier1.reached_iff _ now true reached).mp rfl
      exact .inl (come (by omega))
    · refine .inr fun closed => ?_
      have active := far.active
      simp [TcpEffect.inactive, closed] at active

end TcpLayerTopTimersBurstRows
