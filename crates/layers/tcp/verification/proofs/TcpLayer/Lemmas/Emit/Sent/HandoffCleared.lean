import TcpLayer.Effect.Output.Sent.ArmHandoff
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Mid
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix

/-! # `Conn::sent` ends a deferred first handoff -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurstSent

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A segment that uses sequence space from SND.UNA on, sent with nothing outstanding, ends
any deferred first handoff. -/
theorem sent_handoff_cleared (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent)
    (idle : old.incarnation.send.una = old.incarnation.send.max)
    (occ : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (seqGe : old.incarnation.send.una.val ≤ built.plan.seq.val) :
    sent.incarnation.retrans.first_handoff = .None := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 self6 self7 idleOn tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState endVal occupied _next _max _acked _unacked
    retransRun controlRun tailRun _cold1
  have una5 : self5.incarnation.send.una = old.incarnation.send.una := by
    rw [shape5, shape4, shape3, shape2, shape1]
  have other := occupied.mpr occ
  have arms : TcpEffect.SentArms old self5 built.plan end1 :=
    ⟨other, .inr (by rw [una5]; exact idle.symm)⟩
  have past : end1 > old.incarnation.send.max := by
    have atMax := congrArg UScalar.val idle
    have apart : end1.val ≠ built.plan.seq.val := fun same => other (UScalar.eq_of_val_eq same)
    have beyond : built.plan.seq.val ≤ end1.val := by rw [endVal]; omega
    exact (UScalar.lt_equiv _ _).mpr (by omega)
  have cleared : self6.incarnation.retrans.first_handoff = .None := by
    rcases sent_mid retransRun with ⟨skipped, _⟩ | ⟨rto, mid, changedMid, _, _, rfl⟩
    · exact Bool.noConfusion (skipped.symm.trans
        ((TcpEffect.sentNeedsRetrans_iff _ _ _ _).mpr (.inr (.inl arms))))
    · exact (TcpEffect.sentArmFields_handoff old self5 mid built.plan end1 now rto changedMid).trans
        (ite_eq_left ⟨arms, past⟩)
  have cleared7 : self7.incarnation.retrans.first_handoff = .None :=
    (sent_control_kept controlRun).2.2.2.1.trans cleared
  rcases sent_tail_clocks tailRun with kept | ⟨_, _, early, _⟩
  · rw [kept]; exact cleared7
  · have una7 : self7.incarnation.send.una = old.incarnation.send.una := by
      rw [sent_control_frame controlRun, sent_retrans_frame retransRun]
      exact una5
    rw [una7] at early
    exact absurd ((UScalar.lt_equiv _ _).mp early) (Nat.not_lt.mpr seqGe)

end TcpLayerTopRowEmitRecords
