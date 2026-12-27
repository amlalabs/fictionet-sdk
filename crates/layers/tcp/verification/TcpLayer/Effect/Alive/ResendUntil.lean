import FictionetLayerTcp.Groups.conn_R1_RETRANSMISSIONS
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::resend_until`, the one place proofs read it

When the wait for a half-open connection's resend is over at the latest
(`resendUntil`): at the next expiry of the retransmission timer; past R1 at the
R2 time, when that is sooner, since no SYN,ACK goes from then on. Nothing
changes. `resend_until_eq` is the only proof that unfolds
`alive.Conn.resend_until`; the other lemmas are all that proofs read of the
value.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- How long a half-open connection's resend may still go. -/
def resendUntil (row : conn.Conn B E) : U64 :=
  if row.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS then row.incarnation.timers.retransmit
  else lesser row.incarnation.timers.retransmit
    (core.num.U64.saturating_add row.incarnation.retrans.retry_since row.incarnation.retrans.r2_syn_ms)

/-- The effect lemma of `Conn::resend_until`. -/
theorem resend_until_eq (row : conn.Conn B E) :
    alive.Conn.resend_until iR iM eR eM row = ok (resendUntil row) := by
  unfold alive.Conn.resend_until resendUntil
  simp only [lift, bind_ok, min64_eq]
  split_ifs <;> rfl

/-- The wait is never longer than the retransmission timer. -/
theorem resendUntil_le (row : conn.Conn B E) :
    (resendUntil row).val ≤ row.incarnation.timers.retransmit.val := by
  unfold resendUntil
  split
  · exact le_refl _
  · rw [lesser_val]; exact min_le_left _ _

/-- An expiry that has come ends the wait. -/
theorem resendUntil_due {row : conn.Conn B E} {now far : Nat}
    (due : row.incarnation.timers.retransmit.val ≤ now ∧ row.incarnation.timers.retransmit.val < far) :
    (resendUntil row).val ≤ now ∧ (resendUntil row).val < far :=
  ⟨(resendUntil_le row).trans due.1, (resendUntil_le row).trans_lt due.2⟩

/-- What `resendUntil` reads besides the retransmission timer: the count of
retransmissions and the R2 time of the SYN. -/
def resendLimits (limits : conn.RetransLimits) : U8 × U64 × U64 :=
  (limits.retransmissions, limits.retry_since, limits.r2_syn_ms)

/-- `resendUntil` reads the retransmission timer and `resendLimits`. -/
theorem resendUntil_congr {a b : conn.Conn B E}
    (timer : a.incarnation.timers.retransmit = b.incarnation.timers.retransmit)
    (limits : resendLimits a.incarnation.retrans = resendLimits b.incarnation.retrans) :
    resendUntil a = resendUntil b := by
  simp only [resendLimits, Prod.mk.injEq] at limits
  simp only [resendUntil, timer, limits]

/-- A later retransmission timer, with the same limits, makes the wait no shorter. -/
theorem resendUntil_mono {a b : conn.Conn B E}
    (timer : a.incarnation.timers.retransmit.val ≤ b.incarnation.timers.retransmit.val)
    (limits : resendLimits a.incarnation.retrans = resendLimits b.incarnation.retrans) :
    (resendUntil a).val ≤ (resendUntil b).val := by
  simp only [resendLimits, Prod.mk.injEq] at limits
  unfold resendUntil
  rw [limits.1, limits.2.1, limits.2.2]
  split
  · exact timer
  · rw [lesser_val, lesser_val]; exact min_le_min timer (le_refl _)

/-- Whatever the timer is set to, with the same limits the wait is no shorter
or lasts as long as the timer. -/
theorem resendUntil_le_or_timer {a b : conn.Conn B E}
    (limits : resendLimits a.incarnation.retrans = resendLimits b.incarnation.retrans) :
    (resendUntil a).val ≤ (resendUntil b).val ∨
      (resendUntil b).val = b.incarnation.timers.retransmit.val := by
  simp only [resendLimits, Prod.mk.injEq] at limits
  unfold resendUntil
  rw [limits.1, limits.2.1, limits.2.2]
  split
  · exact .inr rfl
  · rw [lesser_val, lesser_val]; omega

/-- Once R2 keeps the resend back, the wait is over. -/
theorem resendUntil_le_r2 {row : conn.Conn B E}
    (past : conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val) :
    (resendUntil row).val ≤ row.incarnation.retrans.retry_since.val + row.incarnation.retrans.r2_syn_ms.val := by
  unfold resendUntil
  rw [ite_eq_right (show ¬ row.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS from
    Nat.not_le.mpr past), lesser_val, core.num.U64.saturating_add_val_eq]
  omega

end TcpEffect
