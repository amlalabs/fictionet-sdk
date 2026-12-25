import FictionetLayerTcp.Groups.arrive_Conn_check_retrans_r1_r2
import Library

/-! # `Conn::check_retrans_r1_r2`, the one place proofs read it

`Conn::check_retrans_r1_r2 self now` checks the R1/R2 retransmission threshold
(RFC 1122 section 4.2.3.5 / RFC 9293 section 3.8.3):

- `within_r1`: `retransmissions ≤ conn.R1_RETRANSMISSIONS` -> `true`.
- `probe_answered`: zero-window probe on a synchronized row was answered -> `true`.
- `probe_at_far`: zero-window probe on a synchronized row with `probe_since = seq.FAR` -> `true`.
- `r2_expired`: `r2 < seq.FAR` and `sub0 now since ≥ r2` -> `false`.
- `r2_open`: otherwise -> `true`.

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

/-- `arrive.Conn.check_retrans_r1_r2` answers `out` iff `CheckRetransR1R2Run` holds. -/
theorem check_retrans_r1_r2_effect (self : conn.Conn B E) (now : U64) (out : Bool) :
    arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now = ok out ↔
      CheckRetransR1R2Run self now out := by
  classical
  have since : (if isZeroWindowProbe self = true then ok self.incarnation.retrans.probe_since
      else ok self.incarnation.retrans.retry_since) = ok (r1r2RetransSince self) := by
    unfold r1r2RetransSince; split <;> rfl
  have r2 : (if self.incarnation.send.una = self.incarnation.send.iss
      then ok self.incarnation.retrans.r2_syn_ms else ok self.settings.r2_ms) =
      ok (retransR2 self) := by
    unfold retransR2; split <;> rfl
  have run : arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now =
      if self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS then ok true
      else if isZeroWindowProbe self = true ∧ self.incarnation.probe_answered = .Yes then ok true
      else if isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR then ok true
      else (do
        let elapsed ← seq.sub0 now (r1r2RetransSince self)
        if retransR2 self < seq.FAR ∧ retransR2 self ≤ elapsed then ok false else ok true) := by
    unfold arrive.Conn.check_retrans_r1_r2
    simp only [show (decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
      decide (self.incarnation.send.window = 0#u64)) = isZeroWindowProbe self from rfl, since, r2, bind_ok]
    cases self.incarnation.probe_answered <;> simp
  rw [run]
  constructor
  · intro h
    split at h
    · obtain rfl := Library.ok_inj h; exact .within_r1 ‹_›
    split at h
    · obtain rfl := Library.ok_inj h; exact .probe_answered ‹_› (And.left ‹_›) (And.right ‹_›)
    split at h
    · obtain rfl := Library.ok_inj h
      refine .probe_at_far ‹_› (And.left ‹_›) ?_ (And.right ‹_›)
      cases answered : self.incarnation.probe_answered <;> simp_all
    obtain ⟨elapsed, read, h⟩ := Library.bind_ok_inv h
    split at h <;> obtain rfl := Library.ok_inj h
    · exact .r2_expired ‹_› ‹_› ‹_› read (And.left ‹_›) (And.right ‹_›)
    · exact .r2_open ‹_› ‹_› ‹_› read ‹_›
  · intro
    | .within_r1 small => rw [ite_eq_left small]
    | .probe_answered large probe answered => rw [ite_eq_right large, ite_eq_left ⟨probe, answered⟩]
    | .probe_at_far large probe no far =>
      rw [ite_eq_right large, ite_eq_right (by simp [no]), ite_eq_left ⟨probe, far⟩]
    | .r2_expired large unanswered started read finite reached =>
      rw [ite_eq_right large, ite_eq_right unanswered, ite_eq_right started, read, bind_ok, ite_eq_left ⟨finite, reached⟩]
    | .r2_open large unanswered started read before =>
      rw [ite_eq_right large, ite_eq_right unanswered, ite_eq_right started, read, bind_ok, ite_eq_right before]

end TcpEffect
