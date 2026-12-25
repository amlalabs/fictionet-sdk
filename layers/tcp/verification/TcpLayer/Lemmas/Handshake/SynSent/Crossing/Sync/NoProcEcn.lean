import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp

/-! # Before a segment is processed no ECN is agreed (RFC 3168 section 6.1.1) -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCrossingSync

/-- No processed segment: no received segment is a peer SYN. -/
theorem peerSyns_noProc {p : List Event} (hp : NoProc p) : peerSyns p = [] := by
  have h1 : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hp r hr h.2
  have hnone : ∀ (f : List Event × Event → Option Segment),
      (∀ pe ∈ withPrefix p, f pe = none) → (withPrefix p).findSome? f = none :=
    fun f hf => List.findSome?_eq_none_iff.mpr hf
  unfold peerSyns
  dsimp only
  rw [hnone _ ?side, h1]
  try rfl
  case side =>
    intro pe hpe
    have hnp := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hp hpe
    have hnp1 := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_fst_of_mem_withPrefix hp hpe
    cases he : pe.2 with
    | received r =>
      have hr : r.d.action ≠ .process := by
        rw [he] at hnp; exact noProc_snoc_received hnp
      have hc := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none
        (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp1) r
      simp [hr, hc]
    | _ => rfl

/-- No processed segment: ECT may not be set yet (no ECN-setup SYN received,
RFC 3168 section 6.1.1). -/
theorem ecnMayMark_noProc {p : List Event} (hp : NoProc p) : ecnMayMark p = false := by
  unfold ecnMayMark
  rw [peerSyns_noProc hp]
  simp

end TcpLayerTopHandshakeSynSentCrossingSync
