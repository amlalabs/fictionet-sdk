import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Lemmas.Timers.IdleDeadlines

/-! # A send makes no idle deadline due

`Conn::arm_idle` works the keep-alive and the user timeout deadline out again
from the row a send leaves. `SentIdleReads` says how the fields the two read
moved. Each new deadline is past `now`, off, or no sooner than the one before. A listener's
half-open connection that leaves again after a timeout is the one exception. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBurstSent

variable {B E : Type} {before after : conn.Conn B E} {now : U64}

/-- What waits for delivery after a send at `now`, and since when. -/
structure SentWaitClock (now : U64) (before after : conn.Conn B E) : Prop where
  /-- What waited before the send still waits. -/
  waiting : before.state ≠ .TimeWait → TcpEffect.undelivered before = true → TcpEffect.undelivered after = true
  /-- What waits since this send was not sent again yet. -/
  starts : before.state ≠ .TimeWait → TcpEffect.undelivered after = true → ¬ TcpEffect.undelivered before = true →
    after.incarnation.retrans.retransmissions = 0#u8
  /-- The user timeout's clock starts at this send, is off, or goes on for what waited before it. -/
  since : before.state ≠ .TimeWait → TcpEffect.undelivered after = true →
    TcpEffect.undeliveredSince after = now ∨ TcpEffect.undeliveredSince after = seq.FAR ∨
      TcpEffect.undelivered before = true ∧ TcpEffect.undeliveredSince after = TcpEffect.undeliveredSince before
  /-- An answer from the closed window counts on. -/
  answered : TcpEffect.resendAnswered before = true → TcpEffect.resendAnswered after = true

/-- What the idle deadlines read, before a send at `now` and on the row it arms them over. -/
structure SentIdleReads (now : U64) (before after : conn.Conn B E) : Prop where
  settings : after.settings = before.settings
  iss : after.incarnation.send.iss = before.incarnation.send.iss
  una : after.incarnation.send.una = before.incarnation.send.una
  window : after.incarnation.send.window = before.incarnation.send.window
  max : before.incarnation.send.max.val ≤ after.incarnation.send.max.val
  rtt : after.incarnation.rtt = before.incarnation.rtt
  heard : after.incarnation.last_heard = before.incarnation.last_heard
  timeoutFrom : after.incarnation.idle_timeout_from = before.incarnation.idle_timeout_from
  state : after.incarnation.state = before.incarnation.state ∨
    (before.incarnation.state = .SynReceived ∧ after.incarnation.state = .FinWait1) ∨
    (before.incarnation.state = .Established ∧ after.incarnation.state = .FinWait1) ∨
    (before.incarnation.state = .CloseWait ∧ after.incarnation.state = .LastAck)
  half : TcpEffect.halfOpenPassive after = TcpEffect.halfOpenPassive before
  retries : after.incarnation.retrans.retransmissions = 0#u8 ∨
    TcpEffect.resendLimits after.incarnation.retrans = TcpEffect.resendLimits before.incarnation.retrans
  retransmit : after.incarnation.timers.retransmit = before.incarnation.timers.retransmit ∨
    now.val < after.incarnation.timers.retransmit.val ∨
    after.incarnation.timers.retransmit = seq.FAR
  /-- With nothing outstanding after it the send took no sequence space, so a closed window is
  still probed. -/
  probing : after.incarnation.send.max = after.incarnation.send.una →
    TcpEffect.probing before = true → TcpEffect.probing after = true
  waits : SentWaitClock now before after
  /-- The segment was a keep-alive, or left the keep-alive's fields. -/
  keepAlive : (after.incarnation.keep_alive_from = now ∧
      0 < after.incarnation.probes_unanswered.val) ∨
    (after.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed ∧
      after.incarnation.keep_alive_from = before.incarnation.keep_alive_from ∧
      after.incarnation.probes_unanswered = before.incarnation.probes_unanswered ∧
      after.incarnation.last_keep_alive = before.incarnation.last_keep_alive)

namespace SentIdleReads

variable (reads : SentIdleReads now before after)
include reads

private theorem flat_before (unaMax : before.incarnation.send.una.val ≤ before.incarnation.send.max.val)
    (flat : after.incarnation.send.max = after.incarnation.send.una) :
    before.incarnation.send.max = before.incarnation.send.una := by
  have := congrArg UScalar.val flat
  rw [reads.una] at this
  have := reads.max
  exact UScalar.eq_of_val_eq (by omega)

private theorem quiet_before (flat : after.incarnation.send.max = after.incarnation.send.una)
    (quiet : TcpEffect.probing after = false) : TcpEffect.probing before = false :=
  Bool.eq_false_iff.mpr fun probes => Bool.noConfusion (quiet.symm.trans (reads.probing flat probes))

/-- The keep-alive deadline after a send. -/
theorem keep_alive_later (unaMax : before.incarnation.send.una.val ≤ before.incarnation.send.max.val) :
    now.val < keepAliveDeadline after ∨ keepAliveDeadline after = seq.FAR.val ∨
      keepAliveDeadline before ≤ keepAliveDeadline after := by
  have nowFar := le_far now
  rw [keepAliveDeadline_eq after, keepAliveDeadline_eq before, reads.settings, reads.rtt, reads.heard]
  split
  case isFalse => exact .inr (.inl rfl)
  case isTrue on =>
  obtain ⟨interval, ⟨live, flat, quiet⟩, notOwed⟩ := on
  rcases reads.keepAlive with ⟨start, unanswered⟩ | ⟨owed, start, count, last⟩
  · rw [start]
    simp only [unanswered, ↓reduceIte, TcpEffect.fullMs]
    generalize seq.FAR.val = far at nowFar ⊢
    split <;> omega
  · right; right
    have eligible : TcpEffect.KeepAliveEligible before.incarnation.state := by
      unfold TcpEffect.KeepAliveEligible at live ⊢
      rcases reads.state with same | ⟨_, next⟩ | ⟨_, next⟩ | ⟨_, next⟩
      · rwa [same] at live
      all_goals rw [next] at live; simp at live
    rw [ite_eq_left ⟨interval, ⟨eligible, reads.flat_before unaMax flat, reads.quiet_before flat quiet⟩,
      owed ▸ notOwed⟩, start, count, last]

/-- The user timeout deadline after a send. -/
theorem user_timeout_later (unaMax : before.incarnation.send.una.val ≤ before.incarnation.send.max.val)
    (timeout : before.incarnation.state ≠ .TimeWait →
      before.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ before.settings.user_timeout_ms.val) :
    (now.val < userTimeoutDeadline after ∨ userTimeoutDeadline after = seq.FAR.val ∨
      userTimeoutDeadline before ≤ userTimeoutDeadline after) ∨
    before.incarnation.state = .SynReceived ∧ TcpEffect.resendLeft before = false ∧
      TcpEffect.resendLeft after = true := by
  have nowFar := le_far now
  by_cases again : before.incarnation.state = .SynReceived ∧ TcpEffect.resendLeft before = false ∧
      TcpEffect.resendLeft after = true
  · exact .inr again
  left
  have quiet_state : ¬ HasFourTuple after.incarnation.state ∨ after.incarnation.state = .TimeWait →
      userTimeoutDeadline after = seq.FAR.val := by
    intro off
    unfold userTimeoutDeadline
    refine ite_eq_left (.inr ?_)
    cases state : after.incarnation.state <;> simp [state, HasFourTuple, conn.Conn.state] at off ⊢
  by_cases live : HasFourTuple after.incarnation.state
  case neg => exact .inr (.inl (quiet_state (.inl live)))
  by_cases notTimeWait : after.incarnation.state = .TimeWait
  · exact .inr (.inl (quiet_state (.inr notTimeWait)))
  have four : HasFourTuple before.incarnation.state ∧ before.incarnation.state ≠ .TimeWait := by
    rcases reads.state with same | ⟨was, _⟩ | ⟨was, _⟩ | ⟨was, _⟩
    · rw [← same]; exact ⟨live, notTimeWait⟩
    all_goals rw [was]; exact ⟨trivial, nofun⟩
  have up := four.2
  have old := userTimeoutDeadline_of_hasFourTuple before four.1 up
  have new := userTimeoutDeadline_of_hasFourTuple after live notTimeWait
  rw [reads.window, reads.una, reads.iss, reads.settings, reads.timeoutFrom, reads.rtt, reads.half] at new
  split at new
  · exact .inr (.inl new)
  rename_i on
  have positive := (timeout up).resolve_left on
  rw [ite_eq_right on] at old
  split at new
  · exact .inr (.inl new)
  rename_i notAnswered
  rw [ite_eq_right fun answers => notAnswered (answers.imp_right (And.imp_left reads.waits.answered))] at old
  by_cases waits : TcpEffect.undelivered after = true
  · rw [ite_eq_left waits] at new
    split at new
    · rename_i half
      split at new
      · exact .inr (.inl new)
      rename_i sentAgain
      have waited : TcpEffect.undelivered before = true := by
        by_contra none
        exact sentAgain (reads.waits.starts up waits none)
      have limits := reads.retries.resolve_left sentAgain
      have fields := limits
      simp only [TcpEffect.resendLimits, Prod.mk.injEq] at fields
      rw [ite_eq_left waited, ite_eq_left half, ← fields.1, ite_eq_right sentAgain, ← fields.2.1] at old
      by_cases left_ : TcpEffect.resendLeft before = true
      · rw [ite_eq_left left_] at old
        right; right
        rw [old, new]
        split
        · exact le_rfl
        · exact le_max_left _ _
      · have stays : ¬ TcpEffect.resendLeft after = true := fun now_ =>
          again ⟨((TcpEffect.halfOpenPassive_iff before).mp half).1, Bool.eq_false_iff.mpr left_, now_⟩
        rw [ite_eq_right left_] at old
        rw [ite_eq_right stays] at new
        have retryFar := le_far after.incarnation.timers.retransmit
        rcases reads.retransmit with kept | moved
        · right; right; rw [old, new, TcpEffect.resendUntil_congr kept limits]
        rcases TcpEffect.resendUntil_le_or_timer limits.symm with longer | asTimer
        · right; right; rw [old, new]; exact max_le_max le_rfl longer
        · rw [asTimer] at new
          rcases moved with later | stopped
          · left; rw [new]; exact later.trans_le (le_max_right _ _)
          · right; left; rw [new, stopped]; exact max_eq_right (min_le_right _ _)
    · rename_i passive
      rcases reads.waits.since up waits with start | stopped | ⟨waited, kept⟩
      · rw [start] at new
        generalize seq.FAR.val = far at nowFar new ⊢
        omega
      · rw [stopped] at new
        generalize seq.FAR.val = far at nowFar new ⊢
        omega
      · rw [ite_eq_left waited, ite_eq_right passive] at old
        right; right; rw [old, new, kept]
  · rw [ite_eq_right waits] at new
    have waitedNot : ¬ TcpEffect.undelivered before = true := fun waited => waits (reads.waits.waiting up waited)
    rw [ite_eq_right waitedNot] at old
    split at new
    · rename_i unanswered
      obtain ⟨keeps, two, quiet⟩ := unanswered
      rcases reads.keepAlive with ⟨start, _⟩ | ⟨_, start, count, _⟩
      · rw [start, TcpEffect.fullMs] at new
        generalize seq.FAR.val = far at nowFar new ⊢
        omega
      · have flat : after.incarnation.send.max = after.incarnation.send.una := by
          apply UScalar.eq_of_val_eq
          have := reads.max
          have := congrArg UScalar.val reads.una
          have : ¬ after.incarnation.send.una.val < after.incarnation.send.max.val :=
            fun lt => waits (TcpEffect.undelivered_of_outstanding lt)
          omega
        rw [ite_eq_left ⟨keeps, count ▸ two, reads.quiet_before flat quiet⟩] at old
        rw [new, old, start]
        exact .inr (.inr le_rfl)
    · exact .inr (.inl new)

end SentIdleReads

end TcpLayerTopTimersBurstSent
