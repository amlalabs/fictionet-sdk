import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits

/-! # What a segment put off leaves waiting

A segment whose timer or count starts (`ArmsDeferred`) carries text or the FIN once the SYN is acknowledged. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitResidual

variable {B E : Type} {row : conn.Conn B E} {plan : output.Plan}

/-- Text or the FIN is still to go. -/
theorem waits_of_arms (why : TcpEffect.ArmsDeferred row plan) (flags : PlanFlagFacts row plan)
    (span : TcpLayerSegmentFin.PlanTextSpan row plan) (finOk : TcpLayerSegmentFin.FinOk row plan)
    (unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (acked : row.incarnation.send.una ≠ row.incarnation.send.iss) : TcpLayerTopTimersWaits.Waits row := by
  have flat := congrArg UScalar.val why.empty
  have waits := why.waits
  unfold TcpEffect.armDeferredFirstWaits at waits
  split at waits
  case isFalse => exact (TcpEffect.probing_iff_waits.mp waits).2.2.2
  next here =>
  have start := congrArg UScalar.val here
  rcases Bool.or_eq_true_iff.mp waits with text | bits
  · have some_ : 0 < plan.text.val := Nat.pos_of_ne_zero fun zero => bne_iff_ne.mp text (UScalar.eq_of_val_eq zero)
    have := span some_
    exact .of_text (by omega)
  cases syn : plan.flags.val.testBit 1 with
  | true => exact absurd (here.symm.trans (flags.syn_at_iss syn).1) acked
  | false =>
    cases fin : plan.flags.val.testBit 0 with
    | false => exact absurd (no_syn_fin_of_bits _ fin syn) (bne_iff_ne.mp bits)
    | true =>
      cases phase : row.incarnation.send.fin with
      | None => exact absurd phase (finOk fin).1
      | Queued => exact .of_queued phase
      | Sent at_ =>
        have : row.incarnation.send.next.val ≤ at_.val := by
          have := flags.fin_sent_at_ge fin at_ phase
          omega
        exact .inr (by rw [TcpEffect.finUnsent, phase]; exact decide_eq_true this)

/-- With the window closed the row probes. -/
theorem probing_of_arms (why : TcpEffect.ArmsDeferred row plan) (flags : PlanFlagFacts row plan)
    (span : TcpLayerSegmentFin.PlanTextSpan row plan) (finOk : TcpLayerSegmentFin.FinOk row plan)
    (issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (unaNext : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (nextMax : row.incarnation.send.next.val ≤ row.incarnation.send.max.val)
    (shut : TcpLayerRetransmitTimeout.zeroWindow row = true) : TcpEffect.probing row = true := by
  have acked : row.incarnation.send.una ≠ row.incarnation.send.iss := by
    simpa using (Bool.and_eq_true_iff.mp shut).1
  exact TcpEffect.probing_iff_waits.mpr ⟨TcpEffect.window_of_zeroWindow shut, why.empty,
    issUna.lt_of_ne fun same => acked (UScalar.eq_of_val_eq same.symm),
    waits_of_arms why flags span finOk unaNext nextMax acked⟩

end TcpLayerTopTimersRowEmitResidual
