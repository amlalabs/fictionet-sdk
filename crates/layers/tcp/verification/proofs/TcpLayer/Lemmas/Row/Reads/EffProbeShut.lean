import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Row.Reads.ProbeSync
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff

/-! # An effective probe on record finds the window closed

A probe is effective only while the adopted window is zero (`isEffProbe`), and the ACK that opens the window ends the
record (`opensWindow`, RFC 9293 section 3.8.6.1). -/

open TcpProtoSpec
open TcpLayerTopDataGeneralGoProcAlive (effProbeSent effProbeSent_snoc isEffProbeEv)
open TcpLayerTopCloseArriveCommon (sndState_snoc_eq)

set_option autoImplicit false

namespace TcpLayerTopRowReads

/-- An arrival that is no processed ACK leaves a closed window closed. -/
private theorem adoptedZero_snoc_received {a : Agreed} {p : List Event} {r : Rx} (zero : adoptedZero a p = true)
    (other : ¬ (r.seg.header.flags.ack = true ∧ r.d.action = .process)) :
    adoptedZero a (p ++ [.received r]) = true := by
  have updated : (sndState a p).wnd.isNone = false := by
    cases h : (sndState a p).wnd with
    | none => simp [adoptedZero, effectiveWindow, h] at zero
    | some _ => rfl
  have same : sndState a (p ++ [.received r]) = sndState a p := by
    rw [sndState_snoc_eq]
    simp only [sndStep, updated, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ite_eq_right fun taken => other (by simp_all)
  simpa only [adoptedZero, effectiveWindow, same] using zero

/-- With an effective probe on record the adopted window is zero. -/
theorem adoptedZero_of_effProbeSent {a : Agreed} {p : List Event} (sent : effProbeSent a p = true) :
    adoptedZero a p = true := by
  induction p using List.reverseRecOn with
  | nil => cases sent
  | append_singleton p e before =>
    rw [effProbeSent_snoc] at sent
    cases e with
    | sent x =>
      rw [TcpLayerTopTimersRowEmitActive.adoptedZero_snoc_sent]
      rcases Bool.or_eq_true_iff.mp sent with probe | old
      · exact (Bool.and_eq_true_iff.mp probe).2
      · exact before (Bool.and_eq_true_iff.mp old).2
    | received r =>
      simp only [isEffProbeEv, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at sent
      by_cases taken : r.seg.header.flags.ack = true ∧ r.d.action = .process
      · simpa [opensWindow, taken] using sent.1
      · exact adoptedZero_snoc_received (before sent.2) taken
    | _ =>
      have zero := before (by simpa [isEffProbeEv, opensWindow] using sent)
      simpa only [adoptedZero, effectiveWindow, sndState_snoc_eq, sndStep] using zero

end TcpLayerTopRowReads
