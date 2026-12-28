import TcpLayer.Effect.Alive.UserTimeoutAfterExpiry
import TcpLayer.Lemmas.Timers.Burst.Rows.ArmIdleWithFar

/-! # The idle timer that a backoff arms again

`waiting_idle_rearm_owed`: when the retransmission timer expires and the idle
timer is armed anew, the idle timer is reached only if it was before. The
user timeout may move at an expiry (`userTimeoutDeadline_after_backoff`), so what is kept
is not its value but whether it has come (`UserTimeoutCovered`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerTopTimersBurstRows

variable {B E : Type}

/-- A user timeout that has come at `now` finds the idle timer reached. -/
def UserTimeoutCovered (row : conn.Conn B E) (now : U64) : Prop :=
  (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) ∧
    (userTimeoutDeadline row < seq.FAR.val ∧ userTimeoutDeadline row ≤ now.val →
      row.incarnation.timers.idle.val < seq.FAR.val ∧ row.incarnation.timers.idle.val ≤ now.val)

theorem UserTimeoutCovered.of_cached {row : conn.Conn B E} {now : U64}
    (hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (userTimeoutDeadline row)) : UserTimeoutCovered row now :=
  have least := cached.trans (min_le_right _ _)
  ⟨hiss, fun reached => ⟨least.trans_lt reached.1, least.trans reached.2⟩⟩

/-- The end of an ECN hold moves a retransmission timer that has come: what waited for it waits no longer. -/
theorem UserTimeoutCovered.released {row : conn.Conn B E} {now : U64} (covered : UserTimeoutCovered row now)
    (due : row.incarnation.timers.retransmit.val ≤ now.val ∧ row.incarnation.timers.retransmit.val < seq.FAR.val)
    (retransmit : U64) (ecn : conn.EcnState) {mask : U8}
    (mark : mask.val &&& conn.COLD_DEFERRED.val = row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) :
    UserTimeoutCovered { row with
      incarnation.ecn := ecn, incarnation.timers.retransmit := retransmit, incarnation.cold_mask := mask } now := by
  let next : conn.Conn B E := { row with
    incarnation.ecn := ecn, incarnation.timers.retransmit := retransmit, incarnation.cold_mask := mask }
  have left : TcpEffect.resendLeft next = TcpEffect.resendLeft row := TcpEffect.resendLeft_congr rfl rfl mark
  have waits : TcpEffect.undelivered next = TcpEffect.undelivered row := rfl
  have half : TcpEffect.halfOpenPassive next = TcpEffect.halfOpenPassive row := rfl
  have since : TcpEffect.undeliveredSince next = TcpEffect.undeliveredSince row := rfl
  have probing : TcpEffect.probing next = TcpEffect.probing row := rfl
  have answered : TcpEffect.resendAnswered next = TcpEffect.resendAnswered row := rfl
  have bound : userTimeoutDeadline row ≤ max (userTimeoutDeadline next) (TcpEffect.resendUntil row).val := by
    unfold userTimeoutDeadline
    rw [left, waits, half, since, probing, answered]
    dsimp only [next, conn.Conn.state, conn.Conn.send, conn.Conn.retrans, conn.Conn.user_timeout_ms,
      conn.Conn.keep_alive_ms, conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
      conn.Conn.rtt]
    split_ifs <;> first
      | exact le_max_left _ _
      | exact max_le_max (le_max_left _ _) le_rfl
  have ended := TcpEffect.resendUntil_due due
  refine ⟨covered.1, fun reached => covered.2 ?_⟩
  change userTimeoutDeadline next < _ ∧ userTimeoutDeadline next ≤ _ at reached
  exact ⟨bound.trans_lt (max_lt reached.1 ended.2), bound.trans (max_le reached.2 ended.1)⟩

/-- A user timeout that has not come at an expiry of the retransmission timer has not come after it. -/
theorem userTimeoutDeadline_after_backoff {before after : conn.Conn B E} {now : U64}
    (hiss : HasFourTuple before.state → before.send.iss.val ≤ before.send.una.val)
    (kept : TcpEffect.TimeoutReadsKept before after now.val) (on : after.incarnation.idle = .On)
    (probes : (after.settings.keep_alive_ms, after.incarnation.probes_unanswered, after.incarnation.idle_timeout_from,
        after.incarnation.keep_alive_from) =
      (before.settings.keep_alive_ms, before.incarnation.probes_unanswered, before.incarnation.idle_timeout_from,
        before.incarnation.keep_alive_from))
    (grows : before.incarnation.rtt.rto.val ≤ after.incarnation.rtt.rto.val)
    (timer : timerReached after.incarnation.timers.retransmit now = 0)
    (probing : TcpEffect.probing after = TcpEffect.probing before)
    (reached : userTimeoutDeadline after < seq.FAR.val ∧ userTimeoutDeadline after ≤ now.val) :
    userTimeoutDeadline before < seq.FAR.val ∧ userTimeoutDeadline before ≤ now.val := by
  have later : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now.val < after.incarnation.timers.retransmit.val := fun finite => by
    by_contra come
    simp [timerReached, finite, Nat.not_lt.mp come] at timer
  have reads := kept.reads
  simp only [TcpEffect.userTimeoutReads, Prod.mk.injEq] at reads probes
  obtain ⟨state, -, -, window, una, iss, max_, answered, -, -, handoff, ms, limit⟩ := reads
  have same : TcpEffect.undelivered after = TcpEffect.undelivered before := by
    simp only [TcpEffect.undelivered, una, max_, handoff, ms]
  have resent : TcpEffect.resendAnswered after = TcpEffect.resendAnswered before := by
    simp only [TcpEffect.resendAnswered, answered, max_, una]
  by_cases waiting : TcpEffect.undelivered before = true
  · by_contra early
    have afterIss : HasFourTuple after.state → after.send.iss.val ≤ after.send.una.val := by
      change HasFourTuple after.incarnation.state →
        after.incarnation.send.iss.val ≤ after.incarnation.send.una.val
      rw [state, iss, una]
      exact hiss
    rw [← TcpLayerTopTimersTickRow.userTimeoutAt_val_eq after afterIss] at reached
    rw [← TcpLayerTopTimersTickRow.userTimeoutAt_val_eq before hiss] at early
    exact absurd reached.2 (Nat.not_le.mpr (TcpEffect.userTimeoutAt_after_tick kept on (same.trans waiting)
      (fun finite => by omega) later reached.1))
  · have less : userTimeoutDeadline before ≤ userTimeoutDeadline after := by
      unfold userTimeoutDeadline
      dsimp only [conn.Conn.state, conn.Conn.send, conn.Conn.retrans, conn.Conn.user_timeout_ms,
        conn.Conn.keep_alive_ms, conn.Conn.probes_unanswered, conn.Conn.last_heard, conn.Conn.keep_alive_from,
        conn.Conn.rtt]
      simp only [same, state, window, una, iss, resent, limit, probing, probes.1, probes.2.1, probes.2.2.1,
        probes.2.2.2]
      simp only [waiting, Bool.false_eq_true, ↓reduceIte]
      have probe : min (before.incarnation.keep_alive_from.val +
          TcpEffect.fullMs (min before.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val ≤
          min (before.incarnation.keep_alive_from.val +
          TcpEffect.fullMs (min after.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val :=
        min_le_min (Nat.add_le_add_left (Nat.succ_le_succ (min_le_min grows le_rfl)) _) le_rfl
      cases before.incarnation.state <;> dsimp only <;> split_ifs <;>
        first | exact le_rfl | exact max_le_max le_rfl probe
    exact ⟨less.trans_lt reached.1, less.trans reached.2⟩

/-- The rearm of `backoff_waiting_first` with the keep-alive owed exactly when its deadline,
with nothing owed, is reached: the idle timer is reached only if it was before the expiry. -/
theorem waiting_idle_rearm_owed
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {before row after : conn.Conn B E} {now : U64} {ko : conn.KeepAlive}
    (covered : UserTimeoutCovered before now)
    (kept : TcpEffect.TimeoutReadsKept before row now.val) (on : row.incarnation.idle = .On)
    (probes : (row.settings.keep_alive_ms, row.incarnation.probes_unanswered, row.incarnation.idle_timeout_from,
        row.incarnation.keep_alive_from) =
      (before.settings.keep_alive_ms, before.incarnation.probes_unanswered, before.incarnation.idle_timeout_from,
        before.incarnation.keep_alive_from))
    (grows : before.incarnation.rtt.rto.val ≤ row.incarnation.rtt.rto.val)
    (timer : timerReached row.incarnation.timers.retransmit now = 0)
    (hko : ko = conn.KeepAlive.Owed ↔
      (keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) ≤ now.val ∧
        keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) <
          seq.FAR.val))
    (run : alive.Conn.arm_idle iR iM eR eM { row with incarnation.keep_alive_owed := ko } = ok after)
    (probing : TcpEffect.probing row = TcpEffect.probing before := by rfl) :
    timerReached after.incarnation.timers.idle now ≤ timerReached before.incarnation.timers.idle now := by
  have reads := kept.reads
  simp only [TcpEffect.userTimeoutReads, Prod.mk.injEq] at reads
  obtain ⟨state, -, -, _, una, iss, _⟩ := reads
  have hiss : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val := by
    change HasFourTuple row.incarnation.state →
      row.incarnation.send.iss.val ≤ row.incarnation.send.una.val
    rw [state, iss, una]
    exact covered.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exactIdle, _, _⟩ :=
    arm_idle_spec_with_far iR iM eR eM { row with incarnation.keep_alive_owed := ko } after hiss run
  have quiet : ¬ (kaDeadline ({ row with incarnation.keep_alive_owed := ko } : conn.Conn B E) < seq.FAR.val ∧
      kaDeadline ({ row with incarnation.keep_alive_owed := ko } : conn.Conn B E) ≤ now.val) := by
    cases ko with
    | Owed => simp [kaDeadline, keepAliveDeadline]
    | No => exact fun reached => nomatch hko.mpr ⟨reached.2, reached.1⟩
  unfold timerReached
  split
  · rename_i reached
    rw [exactIdle] at reached
    have user : userTimeoutDeadline row < seq.FAR.val ∧ userTimeoutDeadline row ≤ now.val := by
      change min _ (userTimeoutDeadline row) < _ ∧ min _ (userTimeoutDeadline row) ≤ _ at reached
      omega
    rw [ite_eq_left (covered.2 (userTimeoutDeadline_after_backoff covered.1 kept on probes grows timer probing user))]
  · exact Nat.zero_le _

end TcpLayerTopTimersBurstRows
