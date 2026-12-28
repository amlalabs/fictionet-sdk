import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Conn.Constants

/-! # The user timeout after an expiry of the retransmission timer

A half-open connection's user timeout that has not come when the
retransmission timer expires has not come either once the segment is due again
(`userTimeoutAt_after_expiry`, `idleAt_after_expiry` for the idle timer). What
the R2 time is does not matter: the wait for the resend was over at the expiry,
so the user timeout itself had not run out. `userTimeoutAt_after_tick` says the
same of any row, half-open or not (`TimeoutReadsKept`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- What the user timeout of a half-open connection reads that an expiry of the
retransmission timer keeps. -/
def userTimeoutReads (row : conn.Conn B E) :=
  (row.incarnation.state, row.incarnation.opened, row.incarnation.send.fin,
    row.incarnation.send.window, row.incarnation.send.una, row.incarnation.send.iss,
    row.incarnation.send.max, row.incarnation.probe_answered, row.incarnation.retrans.retry_since,
    row.incarnation.retrans.probe_since, row.incarnation.retrans.first_handoff, row.incarnation.retrans.probe_ms,
    row.settings.user_timeout_ms)

private theorem halfOpenUserTimeoutAt_after_expiry {before after : conn.Conn B E} {now : Nat}
    (due : before.incarnation.timers.retransmit.val ≤ now ∧
      before.incarnation.timers.retransmit.val < seq.FAR.val)
    (ahead : (halfOpenUserTimeoutAt before).val < seq.FAR.val → now < (halfOpenUserTimeoutAt before).val)
    (since : after.incarnation.retrans.retry_since = before.incarnation.retrans.retry_since)
    (limit : after.settings.user_timeout_ms = before.settings.user_timeout_ms)
    (count : after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∨
      after.incarnation.retrans.retransmissions =
        core.num.U8.saturating_add before.incarnation.retrans.retransmissions 1#u8)
    (waits : resendLeft after = false)
    (timer : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now < after.incarnation.timers.retransmit.val) :
    (halfOpenUserTimeoutAt after).val < seq.FAR.val → now < (halfOpenUserTimeoutAt after).val := by
  unfold halfOpenUserTimeoutAt at ahead ⊢
  simp only [waits, Bool.false_eq_true, ↓reduceIte]
  split
  · exact fun finite => absurd finite (Nat.lt_irrefl _)
  · rw [greater_val, since, limit]
    intro finite
    obtain ⟨overFinite, untilFinite⟩ := max_lt_iff.mp finite
    by_cases none : before.incarnation.retrans.retransmissions = 0#u8
    · have first : after.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS := by
        rcases count with same | next
        · rw [same, none, conn.R1_RETRANSMISSIONS_eq]; decide
        · rw [next, none, conn.R1_RETRANSMISSIONS_eq]
          change (core.num.U8.saturating_add 0#u8 1#u8).val ≤ 3
          rw [core.num.U8.saturating_add_val_eq]
          exact (Nat.min_le_right _ _).trans (by decide)
      unfold resendUntil at untilFinite ⊢
      rw [ite_eq_left first] at untilFinite ⊢
      exact lt_max_of_lt_right (timer untilFinite)
    · refine lt_max_of_lt_left ?_
      rw [ite_eq_right none] at ahead
      split at ahead
      · exact ahead overFinite
      · have ended := resendUntil_due due
        rw [greater_val] at ahead
        exact (lt_max_iff.mp (ahead (max_lt overFinite ended.2))).resolve_right (Nat.not_lt.mpr ended.1)

/-- The retransmission timer has expired (`due`) and the user timeout of the
half-open connection has not come (`ahead`). With the segment due again
(`waits`) and the timer armed anew (`timer`), it still has not come. -/
theorem userTimeoutAt_after_expiry {before after : conn.Conn B E} {now : Nat}
    (due : before.incarnation.timers.retransmit.val ≤ now ∧
      before.incarnation.timers.retransmit.val < seq.FAR.val)
    (ahead : (userTimeoutAt before).val < seq.FAR.val → now < (userTimeoutAt before).val)
    (half : halfOpenPassive after = true)
    (reads : userTimeoutReads after = userTimeoutReads before)
    (waiting : undelivered before = true)
    (count : after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∨
      after.incarnation.retrans.retransmissions =
        core.num.U8.saturating_add before.incarnation.retrans.retransmissions 1#u8)
    (waits : resendLeft after = false)
    (timer : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now < after.incarnation.timers.retransmit.val) :
    (userTimeoutAt after).val < seq.FAR.val → now < (userTimeoutAt after).val := by
  simp only [userTimeoutReads, Prod.mk.injEq] at reads
  obtain ⟨state, opened, fin, window, una, iss, max_, answered, since, probe, handoff, ms, limit⟩ := reads
  have halfBefore : halfOpenPassive before = true := by
    simpa only [halfOpenPassive, inSynReceived, TcpLayerReturnsToListen.returnsToListen,
      TcpLayerReturnsToListen.openedPassive, TcpLayerReturnsToListen.noFin, state, opened, fin] using half
  have waits_after : undelivered after = true := by simpa only [undelivered, una, max_, handoff, ms] using waiting
  have off (finite : seq.FAR.val < seq.FAR.val) : now < seq.FAR.val := absurd finite (Nat.lt_irrefl _)
  have answers : resendAnswered after = resendAnswered before := by simp only [resendAnswered, answered, max_, una]
  unfold userTimeoutAt at ahead ⊢
  rw [limit, state, window, una, iss, answers, half, waits_after]
  rw [halfBefore, waiting] at ahead
  simp only [↓reduceIte] at ahead ⊢
  split
  · exact off
  rw [ite_eq_right (by assumption)] at ahead
  split
  · exact off
  rw [ite_eq_right (by assumption)] at ahead
  split
  · exact off
  rw [ite_eq_right (by assumption)] at ahead
  exact halfOpenUserTimeoutAt_after_expiry due ahead since limit count waits timer

/-- What a tick that leaves the connection open keeps of what its user timeout
reads. On a half-open connection, whose user timeout waits for the resend, it is
the one it was, or the retransmission timer expired and the segment is due again. -/
structure TimeoutReadsKept (before after : conn.Conn B E) (now : Nat) : Prop where
  reads : userTimeoutReads after = userTimeoutReads before
  idle : after.incarnation.idle = before.incarnation.idle
  resend : halfOpenPassive after = true → after.incarnation.idle = .On →
    halfOpenUserTimeoutAt after = halfOpenUserTimeoutAt before ∨
    (before.incarnation.timers.retransmit.val ≤ now ∧ before.incarnation.timers.retransmit.val < seq.FAR.val) ∧
    (after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∨
      after.incarnation.retrans.retransmissions =
        core.num.U8.saturating_add before.incarnation.retrans.retransmissions 1#u8) ∧
    resendLeft after = false

/-- A user timeout that has not come at the tick has not come after it. -/
theorem userTimeoutAt_after_tick {before after : conn.Conn B E} {now : Nat}
    (kept : TimeoutReadsKept before after now) (on : after.incarnation.idle = .On)
    (waiting : undelivered after = true)
    (ahead : (userTimeoutAt before).val < seq.FAR.val → now < (userTimeoutAt before).val)
    (timer : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now < after.incarnation.timers.retransmit.val) :
    (userTimeoutAt after).val < seq.FAR.val → now < (userTimeoutAt after).val := by
  have reads := kept.reads
  simp only [userTimeoutReads, Prod.mk.injEq] at reads
  obtain ⟨state, opened, fin, window, una, iss, max_, answered, since, probe, handoff, ms, limit⟩ := reads
  have waitingBefore : undelivered before = true := by
    simpa only [undelivered, una, max_, handoff, ms] using waiting
  have halfBefore : halfOpenPassive before = halfOpenPassive after := by
    simp only [halfOpenPassive, inSynReceived, TcpLayerReturnsToListen.returnsToListen,
      TcpLayerReturnsToListen.openedPassive, TcpLayerReturnsToListen.noFin, state, opened, fin]
  have answers : resendAnswered after = resendAnswered before := by simp only [resendAnswered, answered, max_, una]
  have same (resend : halfOpenPassive after = true → halfOpenUserTimeoutAt after = halfOpenUserTimeoutAt before) :
      userTimeoutAt after = userTimeoutAt before := by
    cases half : halfOpenPassive after with
    | true =>
      simp only [userTimeoutAt, state, window, una, iss, answers, limit, waiting, waitingBefore, halfBefore, half,
        resend half, ↓reduceIte]
    | false =>
      simp only [userTimeoutAt, undeliveredSince, state, window, una, iss, answers, since, probe, limit, waiting,
        waitingBefore, halfBefore, half, Bool.false_eq_true, ↓reduceIte]
  by_cases half : halfOpenPassive after = true
  · rcases kept.resend half on with resend | ⟨due, count, again⟩
    · rwa [same fun _ => resend]
    · exact userTimeoutAt_after_expiry due ahead half kept.reads waitingBefore count again timer
  · rwa [same fun is => absurd is half]

/-- `userTimeoutAt_after_expiry` for the idle timer, which is the user timeout
on a half-open connection. -/
theorem idleAt_after_expiry {before after : conn.Conn B E} {now : Nat}
    (due : before.incarnation.timers.retransmit.val ≤ now ∧
      before.incarnation.timers.retransmit.val < seq.FAR.val)
    (ahead : (userTimeoutAt before).val < seq.FAR.val → now < (userTimeoutAt before).val)
    (half : halfOpenPassive after = true)
    (reads : userTimeoutReads after = userTimeoutReads before)
    (waiting : undelivered before = true)
    (count : after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∨
      after.incarnation.retrans.retransmissions =
        core.num.U8.saturating_add before.incarnation.retrans.retransmissions 1#u8)
    (waits : resendLeft after = false)
    (timer : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now < after.incarnation.timers.retransmit.val) :
    (idleAt after).val < seq.FAR.val → now < (idleAt after).val := by
  have state := ((halfOpenPassive_iff after).mp half).1
  have noKeepAlive : keepAliveAt after = seq.FAR := keepAliveAt_ineligible (by rw [state]; rfl)
  have most : (userTimeoutAt after).val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  rw [idleAt, noKeepAlive, lesser_val, min_eq_right most]
  exact userTimeoutAt_after_expiry due ahead half reads waiting count waits timer

end TcpEffect
