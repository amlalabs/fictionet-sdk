import FictionetLayerTcp.Groups.arrive_Conn_check_retrans_r1_r2
import Library
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Sub0

/-! # `Conn::check_retrans_r1_r2`, the one place proofs read it

`Conn::check_retrans_r1_r2 self now` checks the R1/R2 retransmission threshold
(RFC 1122 section 4.2.3.5 / RFC 9293 section 3.8.3):

- `within_r1`: `retransmissions ≤ conn.R1_RETRANSMISSIONS` -> `true`.
- `probe_answered`: zero-window probe on a synchronized row was answered -> `true`.
- `probe_at_far`: zero-window probe on a synchronized row with `probe_since = seq.FAR` -> `true`.
- `r2_expired`: `r2 < seq.FAR` and `sub0 now since ≥ r2` -> `false`.
- `r2_open`: otherwise -> `true`.

`check_retrans_r1_r2_eq` states the answer (`resendAllowed`), and
`check_retrans_r1_r2_effect` states a run as `CheckRetransR1R2Run`. This is
the only file that unfolds `arrive.Conn.check_retrans_r1_r2`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row is probing a zero receive window after its SYN was acknowledged. -/
def isZeroWindowProbe (self : conn.Conn B E) : Bool :=
  decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
    decide (self.incarnation.send.window = 0#u64)

/-- The timestamp from which elapsed retransmission time is measured. -/
def r1r2RetransSince (self : conn.Conn B E) : U64 :=
  if isZeroWindowProbe self then self.incarnation.retrans.probe_since
  else self.incarnation.retrans.retry_since

/-- The active R2 threshold (`r2_syn_ms` while SYN is unacknowledged, `r2_ms` after). -/
def retransR2 (self : conn.Conn B E) : U64 :=
  if self.incarnation.send.una = self.incarnation.send.iss then
    self.incarnation.retrans.r2_syn_ms
  else
    self.settings.r2_ms

/-- What a run of `arrive.Conn.check_retrans_r1_r2` answers. -/
inductive CheckRetransR1R2Run (self : conn.Conn B E) (now : U64) :
    Bool → Prop
  /-- Retransmission count has not exceeded `conn.R1_RETRANSMISSIONS`. -/
  | within_r1 (le_r1 : self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS) :
      CheckRetransR1R2Run self now true
  /-- Zero-window probe was answered: retransmission stays allowed. -/
  | probe_answered (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (zwp : isZeroWindowProbe self = true)
      (answered : self.incarnation.probe_answered = conn.Answered.Yes) :
      CheckRetransR1R2Run self now true
  /-- Zero-window probe not yet timed (`probe_since = seq.FAR`): allowed. -/
  | probe_at_far (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (zwp : isZeroWindowProbe self = true)
      (unanswered : self.incarnation.probe_answered = conn.Answered.No)
      (at_far : r1r2RetransSince self = seq.FAR) :
      CheckRetransR1R2Run self now true
  /-- R2 elapsed: retransmission is disallowed. The resend stays owed. -/
  | r2_expired {elapsed : U64}
      (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (not_ans : ¬ (isZeroWindowProbe self = true ∧
        self.incarnation.probe_answered = conn.Answered.Yes))
      (not_far : ¬ (isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR))
      (elapsed_ok : seq.sub0 now (r1r2RetransSince self) = ok elapsed)
      (r2_finite : retransR2 self < seq.FAR)
      (r2_reached : retransR2 self ≤ elapsed) :
      CheckRetransR1R2Run self now false
  /-- R2 not reached (or infinite): retransmission stays allowed. -/
  | r2_open {elapsed : U64}
      (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (not_ans : ¬ (isZeroWindowProbe self = true ∧
        self.incarnation.probe_answered = conn.Answered.Yes))
      (not_far : ¬ (isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR))
      (elapsed_ok : seq.sub0 now (r1r2RetransSince self) = ok elapsed)
      (not_expired : ¬ (retransR2 self < seq.FAR ∧ retransR2 self ≤ elapsed)) :
      CheckRetransR1R2Run self now true

/-- Whether R1 and R2 let the row resend at `now`. -/
def resendAllowed (self : conn.Conn B E) (now : U64) : Bool :=
  decide (self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS) ||
    (isZeroWindowProbe self && match self.incarnation.probe_answered with
      | .Yes => true
      | .No => decide (r1r2RetransSince self = seq.FAR)) ||
    !decide (retransR2 self < seq.FAR ∧
      retransR2 self ≤ core.num.U64.saturating_sub now (r1r2RetransSince self))

/-- The effect lemma of `Conn::check_retrans_r1_r2`. -/
theorem check_retrans_r1_r2_eq (self : conn.Conn B E) (now : U64) :
    arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now = ok (resendAllowed self now) := by
  have since : (if isZeroWindowProbe self = true then ok self.incarnation.retrans.probe_since
      else ok self.incarnation.retrans.retry_since) = ok (r1r2RetransSince self) := by
    unfold r1r2RetransSince; split <;> rfl
  have r2 : (if self.incarnation.send.una = self.incarnation.send.iss
      then ok self.incarnation.retrans.r2_syn_ms else ok self.settings.r2_ms) =
      ok (retransR2 self) := by
    unfold retransR2; split <;> rfl
  have reached (elapsed : U64) : (decide (retransR2 self = seq.FAR) || decide (elapsed < retransR2 self)) =
      !decide (retransR2 self < seq.FAR ∧ retransR2 self ≤ elapsed) := by
    have := seq.FAR_val
    rw [← decide_not, ← Bool.decide_or, decide_eq_decide]
    scalar_tac
  unfold arrive.Conn.check_retrans_r1_r2 resendAllowed
  simp only [show (decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
    decide (self.incarnation.send.window = 0#u64)) = isZeroWindowProbe self from rfl, since, r2,
    bind_ok, sub0_eq, reached]
  clear since r2 reached
  cases self.incarnation.probe_answered <;> simp only [] <;> split_ifs <;> simp_all
  grind

/-- `arrive.Conn.check_retrans_r1_r2` answers `out` iff `CheckRetransR1R2Run` holds. -/
theorem check_retrans_r1_r2_effect (self : conn.Conn B E) (now : U64) (out : Bool) :
    arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now = ok out ↔
      CheckRetransR1R2Run self now out := by
  rw [check_retrans_r1_r2_eq, ok.injEq]
  constructor
  · rintro rfl
    by_cases small : self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS
    · rw [show resendAllowed self now = true by simp [resendAllowed, small]]
      exact .within_r1 small
    by_cases answered : isZeroWindowProbe self = true ∧ self.incarnation.probe_answered = .Yes
    · rw [show resendAllowed self now = true by simp [resendAllowed, answered]]
      exact .probe_answered small answered.1 answered.2
    by_cases far : isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR
    · have no : self.incarnation.probe_answered = .No := by
        cases h : self.incarnation.probe_answered <;> simp_all
      rw [show resendAllowed self now = true by simp [resendAllowed, far, no]]
      exact .probe_at_far small far.1 no far.2
    by_cases expired : retransR2 self < seq.FAR ∧
        retransR2 self ≤ core.num.U64.saturating_sub now (r1r2RetransSince self)
    · rw [show resendAllowed self now = false by
        cases h : self.incarnation.probe_answered <;> simp_all [resendAllowed]]
      exact .r2_expired small answered far (sub0_eq _ _) expired.1 expired.2
    · rw [show resendAllowed self now = true by
        simp only [resendAllowed, expired, decide_false, Bool.not_false, Bool.or_true]]
      exact .r2_open small answered far (sub0_eq _ _) expired
  · intro run
    cases run <;> cases h : self.incarnation.probe_answered <;>
      simp_all [resendAllowed, sub0_eq] <;> grind

end TcpEffect
