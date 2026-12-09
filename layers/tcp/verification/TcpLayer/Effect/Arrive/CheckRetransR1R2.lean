import FictionetLayerTcp.Groups.arrive_Conn_check_retrans_r1_r2
import Library

/-! # `Conn::check_retrans_r1_r2`, the one place proofs read it

`Conn::check_retrans_r1_r2 self now` checks the R1/R2 retransmission threshold
(RFC 1122 section 4.2.3.5 / RFC 9293 section 3.8.3):

- `within_r1`: `retransmissions ≤ conn.R1_RETRANSMISSIONS` -> `(true, self)`.
- `probe_answered`: zero-window probe on a synchronized row was answered -> `(true, self)`.
- `probe_at_far`: zero-window probe on a synchronized row with `probe_since = seq.FAR` -> `(true, self)`.
- `r2_expired`: `r2 < seq.FAR` and `sub0 now since ≥ r2` -> `(false, { self with resend := .No })`.
- `r2_open`: otherwise -> `(true, self)`.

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
    Bool × conn.Conn B E → Prop
  /-- Retransmission count has not exceeded `conn.R1_RETRANSMISSIONS`. -/
  | within_r1 (le_r1 : self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS) :
      CheckRetransR1R2Run self now (true, self)
  /-- Zero-window probe was answered: retransmission stays allowed. -/
  | probe_answered (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (zwp : isZeroWindowProbe self = true)
      (answered : self.incarnation.probe_answered = conn.Answered.Yes) :
      CheckRetransR1R2Run self now (true, self)
  /-- Zero-window probe not yet timed (`probe_since = seq.FAR`): allowed. -/
  | probe_at_far (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (zwp : isZeroWindowProbe self = true)
      (unanswered : self.incarnation.probe_answered = conn.Answered.No)
      (at_far : r1r2RetransSince self = seq.FAR) :
      CheckRetransR1R2Run self now (true, self)
  /-- R2 elapsed: retransmission is disallowed and `resend` is cleared. -/
  | r2_expired {elapsed : U64}
      (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (not_ans : ¬ (isZeroWindowProbe self = true ∧
        self.incarnation.probe_answered = conn.Answered.Yes))
      (not_far : ¬ (isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR))
      (elapsed_ok : seq.sub0 now (r1r2RetransSince self) = ok elapsed)
      (r2_finite : retransR2 self < seq.FAR)
      (r2_reached : retransR2 self ≤ elapsed) :
      CheckRetransR1R2Run self now (false,
        { self with incarnation := { self.incarnation with resend := conn.Resend.No } })
  /-- R2 not reached (or infinite): retransmission stays allowed. -/
  | r2_open {elapsed : U64}
      (gt_r1 : ¬ self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS)
      (not_ans : ¬ (isZeroWindowProbe self = true ∧
        self.incarnation.probe_answered = conn.Answered.Yes))
      (not_far : ¬ (isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR))
      (elapsed_ok : seq.sub0 now (r1r2RetransSince self) = ok elapsed)
      (not_expired : ¬ (retransR2 self < seq.FAR ∧ retransR2 self ≤ elapsed)) :
      CheckRetransR1R2Run self now (true, self)

/-- `arrive.Conn.check_retrans_r1_r2` succeeds with `out` iff `CheckRetransR1R2Run` holds. -/
theorem check_retrans_r1_r2_effect (self : conn.Conn B E) (now : U64)
    (out : Bool × conn.Conn B E) :
    arrive.Conn.check_retrans_r1_r2 iR iM eR eM self now = ok out ↔
      CheckRetransR1R2Run self now out := by
  have hprobe_eq :
      (decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
        decide (self.incarnation.send.window = 0#u64)) = isZeroWindowProbe self := rfl
  have hsince_eq :
      (if (decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
          decide (self.incarnation.send.window = 0#u64)) = true
       then ok self.incarnation.retrans.probe_since
       else ok self.incarnation.retrans.retry_since) = ok (r1r2RetransSince self) := by
    unfold r1r2RetransSince isZeroWindowProbe
    split <;> rfl
  have hr2_eq :
      (if self.incarnation.send.una = self.incarnation.send.iss
       then ok (self.settings, self.incarnation.retrans.r2_syn_ms)
       else ok (self.settings, self.settings.r2_ms)) = ok (self.settings, retransR2 self) := by
    unfold retransR2
    split <;> rfl
  constructor
  · intro h
    unfold arrive.Conn.check_retrans_r1_r2 at h
    by_cases hr1 : self.incarnation.retrans.retransmissions ≤ conn.R1_RETRANSMISSIONS
    · simp only [hr1, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .within_r1 hr1
    · simp only [hr1, ↓reduceIte] at h
      cases hpa : self.incarnation.probe_answered with
      | Yes =>
        simp only [hpa, bind_ok, uncurry_apply_pair] at h
        cases hzwp : isZeroWindowProbe self with
        | true =>
          have hz' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
              decide (self.incarnation.send.window = 0#u64)) && true) = true := by
            rw [hprobe_eq, hzwp]; rfl
          simp only [hz', ↓reduceIte] at h
          cases Library.ok_inj h
          have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.Yes } } = self := by
            rw [← hpa]
          rw [hself]
          exact .probe_answered hr1 hzwp hpa
        | false =>
          have hz' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
              decide (self.incarnation.send.window = 0#u64)) && true) = false := by
            rw [hprobe_eq, hzwp]; rfl
          have hfar' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
              decide (self.incarnation.send.window = 0#u64)) &&
              decide (r1r2RetransSince self = seq.FAR)) = false := by
            rw [hprobe_eq, hzwp]; rfl
          simp only [hz', Bool.false_eq_true, ↓reduceIte, hsince_eq, bind_ok, hfar'] at h
          obtain ⟨elapsed, hel, h⟩ := Library.bind_ok_inv h
          simp only [hr2_eq, bind_ok, uncurry_apply_pair] at h
          have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.Yes }, settings := self.settings } = self := by
            rw [← hpa]
          have hres : { self with incarnation := { self.incarnation with resend := conn.Resend.No, probe_answered := conn.Answered.Yes }, settings := self.settings } =
              { self with incarnation := { self.incarnation with resend := conn.Resend.No } } := by
            rw [← hpa]
          by_cases hexp : (decide (retransR2 self < seq.FAR) && decide (elapsed ≥ retransR2 self)) = true
          · simp only [hexp, ↓reduceIte, hres] at h
            cases Library.ok_inj h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
            obtain ⟨hfin, hreach⟩ := hexp
            exact .r2_expired hr1 (by simp [hzwp]) (by simp [hzwp]) hel hfin hreach
          · simp only [hexp, hself] at h
            cases Library.ok_inj h
            have hne : ¬ (retransR2 self < seq.FAR ∧ retransR2 self ≤ elapsed) := by
              intro ⟨h1, h2⟩
              exact hexp (by simp [h1, show elapsed ≥ retransR2 self from h2])
            exact .r2_open hr1 (by simp [hzwp]) (by simp [hzwp]) hel hne
      | No =>
        simp only [hpa, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hsince_eq] at h
        by_cases hfar : (isZeroWindowProbe self && decide (r1r2RetransSince self = seq.FAR)) = true
        · have hfar' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
              decide (self.incarnation.send.window = 0#u64)) &&
              decide (r1r2RetransSince self = seq.FAR)) = true := by
            rw [hprobe_eq]; exact hfar
          simp only [hfar', ↓reduceIte] at h
          cases Library.ok_inj h
          have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.No } } = self := by
            rw [← hpa]
          rw [hself]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfar
          obtain ⟨hzwp, hfar_eq⟩ := hfar
          exact .probe_at_far hr1 hzwp hpa hfar_eq
        · have hfar' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
              decide (self.incarnation.send.window = 0#u64)) &&
              decide (r1r2RetransSince self = seq.FAR)) = false := by
            rw [hprobe_eq]; exact Bool.eq_false_iff.mpr hfar
          simp only [hfar', Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨elapsed, hel, h⟩ := Library.bind_ok_inv h
          simp only [hr2_eq, bind_ok, uncurry_apply_pair] at h
          have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.No }, settings := self.settings } = self := by
            rw [← hpa]
          have hres : { self with incarnation := { self.incarnation with resend := conn.Resend.No, probe_answered := conn.Answered.No }, settings := self.settings } =
              { self with incarnation := { self.incarnation with resend := conn.Resend.No } } := by
            rw [← hpa]
          have hnf : ¬ (isZeroWindowProbe self = true ∧ r1r2RetransSince self = seq.FAR) := by
            intro ⟨h1, h2⟩; exact hfar (by simp [h1, h2])
          by_cases hexp : (decide (retransR2 self < seq.FAR) && decide (elapsed ≥ retransR2 self)) = true
          · simp only [hexp, ↓reduceIte, hres] at h
            cases Library.ok_inj h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
            obtain ⟨hfin, hreach⟩ := hexp
            exact .r2_expired hr1 (by simp [hpa]) hnf hel hfin hreach
          · simp only [hexp, hself] at h
            cases Library.ok_inj h
            have hne : ¬ (retransR2 self < seq.FAR ∧ retransR2 self ≤ elapsed) := by
              intro ⟨h1, h2⟩
              exact hexp (by simp [h1, show elapsed ≥ retransR2 self from h2])
            exact .r2_open hr1 (by simp [hpa]) hnf hel hne
  · intro h
    unfold arrive.Conn.check_retrans_r1_r2
    match h with
    | .within_r1 (le_r1 := hr1) =>
      simp only [hr1, ↓reduceIte]
    | .probe_answered (gt_r1 := hr1) (zwp := hzwp) (answered := hpa) =>
      have hz' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
          decide (self.incarnation.send.window = 0#u64)) && true) = true := by
        rw [hprobe_eq, hzwp]; rfl
      have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.Yes } } = self := by
        rw [← hpa]
      simp only [hr1, ↓reduceIte, hpa, bind_ok, uncurry_apply_pair, hz', hself]
    | .probe_at_far (gt_r1 := hr1) (zwp := hzwp) (unanswered := hpa) (at_far := hfar) =>
      have hfar' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
          decide (self.incarnation.send.window = 0#u64)) &&
          decide (r1r2RetransSince self = seq.FAR)) = true := by
        rw [hprobe_eq, hzwp, hfar]; simp
      have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.No } } = self := by
        rw [← hpa]
      simp only [hr1, ↓reduceIte, hpa, bind_ok, uncurry_apply_pair, Bool.and_false,
        Bool.false_eq_true, hsince_eq, hfar', hself]
    | .r2_expired (elapsed := elapsed) (gt_r1 := hr1) (not_ans := hna) (not_far := hnf)
        (elapsed_ok := hel) (r2_finite := hfin) (r2_reached := hreach) =>
      simp only [hr1, ↓reduceIte]
      have hexp : (decide (retransR2 self < seq.FAR) && decide (elapsed ≥ retransR2 self)) = true := by
        simp [hfin, show elapsed ≥ retransR2 self from hreach]
      have hfar' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
          decide (self.incarnation.send.window = 0#u64)) &&
          decide (r1r2RetransSince self = seq.FAR)) = false := by
        rw [hprobe_eq]
        cases hz : isZeroWindowProbe self
        · rfl
        · by_cases hf : r1r2RetransSince self = seq.FAR
          · exact absurd ⟨hz, hf⟩ hnf
          · simp [hf]
      cases hpa : self.incarnation.probe_answered with
      | No =>
        have hres : { self with incarnation := { self.incarnation with resend := conn.Resend.No, probe_answered := conn.Answered.No }, settings := self.settings } =
            { self with incarnation := { self.incarnation with resend := conn.Resend.No } } := by
          rw [← hpa]
        simp only [hpa, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hsince_eq, hfar', hel, hr2_eq, hexp, hres]
      | Yes =>
        have hz : isZeroWindowProbe self = false := by
          cases hz0 : isZeroWindowProbe self
          · rfl
          · exact absurd ⟨hz0, hpa⟩ hna
        have hz' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
            decide (self.incarnation.send.window = 0#u64)) && true) = false := by
          rw [hprobe_eq, hz]; rfl
        have hres : { self with incarnation := { self.incarnation with resend := conn.Resend.No, probe_answered := conn.Answered.Yes }, settings := self.settings } =
            { self with incarnation := { self.incarnation with resend := conn.Resend.No } } := by
          rw [← hpa]
        simp only [hpa, bind_ok, uncurry_apply_pair, hz', Bool.false_eq_true, ↓reduceIte,
          hsince_eq, hfar', hel, hr2_eq, hexp, hres]
    | .r2_open (elapsed := elapsed) (gt_r1 := hr1) (not_ans := hna) (not_far := hnf)
        (elapsed_ok := hel) (not_expired := hne) =>
      simp only [hr1, ↓reduceIte]
      have hexp : (decide (retransR2 self < seq.FAR) && decide (elapsed ≥ retransR2 self)) = false := by
        by_cases h1 : retransR2 self < seq.FAR
        · by_cases h2 : elapsed ≥ retransR2 self
          · exact absurd ⟨h1, h2⟩ hne
          · simp [h2]
        · simp [h1]
      have hfar' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
          decide (self.incarnation.send.window = 0#u64)) &&
          decide (r1r2RetransSince self = seq.FAR)) = false := by
        rw [hprobe_eq]
        cases hz : isZeroWindowProbe self
        · rfl
        · by_cases hf : r1r2RetransSince self = seq.FAR
          · exact absurd ⟨hz, hf⟩ hnf
          · simp [hf]
      cases hpa : self.incarnation.probe_answered with
      | No =>
        have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.No }, settings := self.settings } = self := by
          rw [← hpa]
        simp only [bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, hsince_eq, hfar', hel, hr2_eq, hexp, hself]
      | Yes =>
        have hz : isZeroWindowProbe self = false := by
          cases hz0 : isZeroWindowProbe self
          · rfl
          · exact absurd ⟨hz0, hpa⟩ hna
        have hz' : ((decide (¬ self.incarnation.send.una = self.incarnation.send.iss) &&
            decide (self.incarnation.send.window = 0#u64)) && true) = false := by
          rw [hprobe_eq, hz]; rfl
        have hself : { self with incarnation := { self.incarnation with probe_answered := conn.Answered.Yes }, settings := self.settings } = self := by
          rw [← hpa]
        simp only [bind_ok, uncurry_apply_pair, hz', Bool.false_eq_true, ↓reduceIte,
          hsince_eq, hfar', hel, hr2_eq, hexp, hself]

end TcpEffect
