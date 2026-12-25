import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Conn.Constants

/-! # The user timeout after an expiry of the retransmission timer

A half-open connection's user timeout that has not come when the
retransmission timer expires has not come either once the segment is due again
(`userTimeoutAt_after_expiry`, `idleAt_after_expiry` for the idle timer). What
the R2 time is does not matter: the wait for the resend was over at the expiry,
so the user timeout itself had not run out.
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
    row.incarnation.send.max, row.incarnation.probe_answered, row.incarnation.outstanding_since,
    row.settings.user_timeout_ms)

private theorem halfOpenUserTimeoutAt_after_expiry {before after : conn.Conn B E} {now : Nat}
    (due : before.incarnation.timers.retransmit.val ≤ now ∧
      before.incarnation.timers.retransmit.val < seq.FAR.val)
    (ahead : (halfOpenUserTimeoutAt before).val < seq.FAR.val → now < (halfOpenUserTimeoutAt before).val)
    (since : after.incarnation.outstanding_since = before.incarnation.outstanding_since)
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
    (outstanding : before.incarnation.send.una.val < before.incarnation.send.max.val)
    (count : after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∨
      after.incarnation.retrans.retransmissions =
        core.num.U8.saturating_add before.incarnation.retrans.retransmissions 1#u8)
    (waits : resendLeft after = false)
    (timer : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now < after.incarnation.timers.retransmit.val) :
    (userTimeoutAt after).val < seq.FAR.val → now < (userTimeoutAt after).val := by
  simp only [userTimeoutReads, Prod.mk.injEq] at reads
  obtain ⟨state, opened, fin, window, una, iss, max_, answered, since, limit⟩ := reads
  have halfBefore : halfOpenPassive before = true := by
    simpa only [halfOpenPassive, inSynReceived, TcpLayerReturnsToListen.returnsToListen,
      TcpLayerReturnsToListen.openedPassive, TcpLayerReturnsToListen.noFin, state, opened, fin] using half
  have sent : before.incarnation.send.max > before.incarnation.send.una := outstanding
  have off (finite : seq.FAR.val < seq.FAR.val) : now < seq.FAR.val := absurd finite (Nat.lt_irrefl _)
  unfold userTimeoutAt at ahead ⊢
  rw [limit, state, window, una, iss, max_, answered, half]
  rw [halfBefore] at ahead
  simp only [sent, ↓reduceIte] at ahead ⊢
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

/-- `userTimeoutAt_after_expiry` for the idle timer, which is the user timeout
on a half-open connection. -/
theorem idleAt_after_expiry {before after : conn.Conn B E} {now : Nat}
    (due : before.incarnation.timers.retransmit.val ≤ now ∧
      before.incarnation.timers.retransmit.val < seq.FAR.val)
    (ahead : (userTimeoutAt before).val < seq.FAR.val → now < (userTimeoutAt before).val)
    (half : halfOpenPassive after = true)
    (reads : userTimeoutReads after = userTimeoutReads before)
    (outstanding : before.incarnation.send.una.val < before.incarnation.send.max.val)
    (count : after.incarnation.retrans.retransmissions = before.incarnation.retrans.retransmissions ∨
      after.incarnation.retrans.retransmissions =
        core.num.U8.saturating_add before.incarnation.retrans.retransmissions 1#u8)
    (waits : resendLeft after = false)
    (timer : after.incarnation.timers.retransmit.val < seq.FAR.val →
      now < after.incarnation.timers.retransmit.val) :
    (idleAt after).val < seq.FAR.val → now < (idleAt after).val := by
  have state := ((halfOpenPassive_iff after).mp half).1
  have noKeepAlive : keepAliveAt after = seq.FAR := by
    simp only [keepAliveAt, keepAliveDue, eligibleFlag, state]
    split <;> simp
  have most : (userTimeoutAt after).val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
  rw [idleAt, noKeepAlive, lesser_val, min_eq_right most]
  exact userTimeoutAt_after_expiry due ahead half reads outstanding count waits timer

end TcpEffect
