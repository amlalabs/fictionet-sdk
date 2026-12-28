import TcpLayer.Effect.Output.Sent.ArmFields

/-! # The first handoff mark one send writes, and a send that takes no sequence space -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type} (self self5 mid : conn.Conn B E) (plan : output.Plan) (endSeq now rto : U64)
  (changed : Bool)

private theorem arms_eq : ((endSeq != plan.seq) &&
    (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
      decide (self.incarnation.send.max = self5.incarnation.send.una))) = true ↔
    SentArms self self5 plan endSeq := by
  simp only [SentArms, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]

open Classical in
/-- The first handoff is no longer deferred when a send arms the timer and goes past SND.MAX. -/
theorem sentArmFields_handoff :
    (sentArmFields self self5 mid plan endSeq now rto changed).retrans.first_handoff =
      if SentArms self self5 plan endSeq ∧ endSeq > self.incarnation.send.max then .None
      else mid.incarnation.retrans.first_handoff := by
  rw [← arms_eq]
  unfold sentArmFields
  cases marker : mid.incarnation.retrans.first_handoff <;>
    cases hold : mid.incarnation.ecn.timer_hold <;> simp only [marker, hold] <;> grind

/-- A send that takes no sequence space writes neither the deadline nor the retry limits. -/
theorem sentArmFields_empty (empty : endSeq = plan.seq) :
    (sentArmFields self self5 mid plan endSeq now rto changed).retransAt =
        mid.incarnation.timers.retransmit ∧
      (sentArmFields self self5 mid plan endSeq now rto changed).retrans =
        mid.incarnation.retrans := by
  unfold sentArmFields
  simp [empty]

end TcpEffect
