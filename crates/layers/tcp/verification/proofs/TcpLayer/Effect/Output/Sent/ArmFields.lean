import TcpLayer.Effect.Output.Sent.Helpers

/-! # The retransmission timer and limits one send writes, field by field

`sentArmFields` computes them together. These equations give the deadline, the
retry clock and count, the wire clock, the R1 mark and the probe fields each on their own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- The send arms the retransmission timer: it takes sequence space, and the timer is stopped
or nothing was outstanding. -/
def SentArms (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : Prop :=
  endSeq ≠ plan.seq ∧ (self5.incarnation.timers.retransmit = seq.FAR ∨
    self.incarnation.send.max = self5.incarnation.send.una)

/-- The send resends the head of the window. -/
def SentHead (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) : Prop :=
  endSeq ≠ plan.seq ∧ plan.seq = self5.incarnation.send.una ∧
    plan.seq < self.incarnation.send.max

theorem sentNeedsRetrans_iff (self self5 : conn.Conn B E) (plan : output.Plan) (endSeq : U64) :
    sentNeedsRetrans self self5 plan endSeq = true ↔
      plan.text > 0#u64 ∨ SentArms self self5 plan endSeq ∨ SentHead self self5 plan endSeq := by
  simp only [sentNeedsRetrans, SentArms, SentHead, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, or_assoc, and_assoc]

variable (self self5 mid : conn.Conn B E) (plan : output.Plan) (endSeq now rto : U64) (changed : Bool)

private theorem arms_eq : ((endSeq != plan.seq) &&
    (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
      decide (self.incarnation.send.max = self5.incarnation.send.una))) = true ↔
    SentArms self self5 plan endSeq := by
  simp only [SentArms, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]

private theorem head_eq : (((endSeq != plan.seq) && decide (plan.seq = self5.incarnation.send.una)) &&
    decide (plan.seq < self.incarnation.send.max)) = true ↔ SentHead self self5 plan endSeq := by
  simp only [SentHead, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, and_assoc]

open Classical in
/-- The deadline. A deferred first segment under the ECN hold keeps the old one. -/
theorem sentArmFields_retransAt :
    (sentArmFields self self5 mid plan endSeq now rto changed).retransAt =
      if SentArms self self5 plan endSeq then
        let next := if mid.incarnation.retrans.first_handoff = .Deferred ∧
            mid.incarnation.ecn.timer_hold = true then mid.incarnation.timers.retransmit
          else core.num.U64.saturating_add now rto
        if (mid.incarnation.timers.retransmit = seq.FAR ∧ mid.incarnation.ecn.timer_hold = false) ∨
            next > mid.incarnation.timers.retransmit then next
        else mid.incarnation.timers.retransmit
      else if SentHead self self5 plan endSeq ∧
          core.num.U64.saturating_add now rto > mid.incarnation.timers.retransmit then
        core.num.U64.saturating_add now rto
      else mid.incarnation.timers.retransmit := by
  rw [← arms_eq, ← head_eq]
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

open Classical in
/-- The retry clock and count start again when a send arms the timer, nothing was outstanding,
the timer was stopped or held, and the first segment was not deferred. -/
theorem sentArmFields_retry :
    let out := (sentArmFields self self5 mid plan endSeq now rto changed).retrans
    (out.retry_since, out.retransmissions) =
      if SentArms self self5 plan endSeq ∧ mid.incarnation.retrans.first_handoff = .None ∧
          (mid.incarnation.timers.retransmit = seq.FAR ∨ mid.incarnation.ecn.timer_hold = true) ∧
          self.incarnation.send.max = mid.incarnation.send.una then (now, 0#u8)
      else (mid.incarnation.retrans.retry_since, mid.incarnation.retrans.retransmissions) := by
  rw [← arms_eq]
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

open Classical in
/-- The wire clock starts again when a send arms the timer with nothing outstanding and goes past
SND.MAX. -/
theorem sentArmFields_unaSince :
    (sentArmFields self self5 mid plan endSeq now rto changed).retrans.una_since =
      if SentArms self self5 plan endSeq ∧
          self.incarnation.send.max = mid.incarnation.send.una ∧
          endSeq > self.incarnation.send.max then now
      else mid.incarnation.retrans.una_since := by
  rw [← arms_eq]
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

open Classical in
/-- The R1 mark is cleared when the retry clock starts again. -/
theorem sentArmFields_advised :
    (sentArmFields self self5 mid plan endSeq now rto changed).retrans.r1_advised =
      if SentArms self self5 plan endSeq ∧ mid.incarnation.retrans.first_handoff = .None ∧
          (mid.incarnation.timers.retransmit = seq.FAR ∨ mid.incarnation.ecn.timer_hold = true) ∧
          self.incarnation.send.max = mid.incarnation.send.una then false
      else mid.incarnation.retrans.r1_advised := by
  rw [← arms_eq]
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

/-- Arming the timer writes no probe field. -/
theorem sentArmFields_probe :
    let out := (sentArmFields self self5 mid plan endSeq now rto changed).retrans
    out.probe_since = mid.incarnation.retrans.probe_since ∧
      out.probe_seen = mid.incarnation.retrans.probe_seen ∧
      out.probe_ms = mid.incarnation.retrans.probe_ms ∧
      out.probe_owed = mid.incarnation.retrans.probe_owed := by
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

theorem sentArmFields_r2 :
    (sentArmFields self self5 mid plan endSeq now rto changed).retrans.r2_syn_ms =
      mid.incarnation.retrans.r2_syn_ms := by
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

/-- When the step says that no timer moved, the retransmission deadline is the old one. -/
theorem sentArmFields_unmoved
    (still : (sentArmFields self self5 mid plan endSeq now rto changed).timerChanged = false) :
    (sentArmFields self self5 mid plan endSeq now rto changed).retransAt =
      mid.incarnation.timers.retransmit ∧ changed = false := by
  unfold sentArmFields at still ⊢
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] at still ⊢ <;> grind

end TcpEffect
