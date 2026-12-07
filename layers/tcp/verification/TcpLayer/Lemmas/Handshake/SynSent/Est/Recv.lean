import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Recv

/-! # SYN-SENT: the decision on a `<SYN,ACK>` that acknowledges our SYN

RFC 9293 section 3.10.7.3, SYN-SENT: the first check passes (the ACK is
acceptable, `SND.UNA < SEG.ACK =< SND.NXT`, here `SEG.ACK = ISS + 1`), the
second (no RST), and the fourth processes the segment (SYN set). Before the
peer's SYN the connection is not synchronized, so the segment is judged by its
SYN bit alone (in window, accepted), and its Timestamps value is the one of
the handshake `<SYN,ACK>` (RFC 7323 section 3.2).

* `peerSyns_nil_of_noProc`: before any processed arrival the log holds no
  peer SYN of either kind.
* `recvOk_synAck`: `RecvOk` of such a processed `<SYN,ACK>` on a SYN-SENT log
  in which no arrival was processed, for every `Agreed`: the `RecvOk` input
  of `TcpLayerTopHandshakeSynSentEstHost.synAck_trace`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedEventCommon (noProc_of_mem_withPrefix noProc_fst_of_mem_withPrefix)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstRecv

/-- Before any processed arrival, `peerSyns` is empty: no initial SYN was
processed, and no SYN,ACK was processed or crossed (a crossing SYN,ACK needs a
processed initial SYN). -/
theorem peerSyns_nil_of_noProc {p : List Event} (hnp : NoProc p) : peerSyns p = [] := by
  have hfind : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hnp r hr h.2
  unfold peerSyns
  dsimp only
  rw [hfind, List.findSome?_eq_none_iff.mpr ?side]
  · rfl
  case side =>
    intro pe hpe
    have hnp1 := noProc_fst_of_mem_withPrefix hnp hpe
    have hnp2 := noProc_of_mem_withPrefix hnp hpe
    cases he : pe.2 with
    | received r =>
      have hr : r.d.action ≠ .process := by
        rw [he] at hnp2; exact noProc_snoc_received hnp2
      have hc := TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none
        (peerSyn_none_of_noProc hnp1) r
      have hb : (r.d.action == .process) = false := beq_false_of_ne hr
      simp only [hb, hc, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl

theorem le32_succ_self_false (u : UInt32) : le32 (u + 1) u = false := by
  have hne : (u + 1 == u) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h2 := congrArg UInt32.toNat h
    rw [UInt32.toNat_add, UInt32.toNat_one] at h2
    have hu := u.toNat_lt
    omega
  have hlt : lt32 (u + 1) u = false := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    have hs : (u - (u + 1)).toNat = 2 ^ 32 - 1 := by
      have hu := u.toNat_lt
      rw [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_one]
      omega
    simp [hs]
  unfold le32
  rw [hne, hlt]
  rfl

/-- `RecvOk` of a processed `<SYN,ACK>` without RST whose ACK acknowledges
exactly our SYN (SND.UNA = ISS, SND.NXT = ISS + 1, SEG.ACK = ISS + 1), on a log
where no arrival was processed (SYN-SENT): accepted, in window, its Timestamps
value chosen from the segment, nothing invalidated or queued, no RTT sample, no
CE honored, no RST echo. -/
theorem recvOk_synAck (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hnp : NoProc p) (hph : phase a p = .synSent)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1)
    (hact : x.d.action = .process) (hver : x.d.verdict = .accept)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrtt : x.d.rttSampleTicks = none) (hre : x.d.rstEcho = none)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = true)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hack : x.seg.header.flags.ack = true)
    (hrec : Received net x.bytes (.accept x.seg))
    (hadmit : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hts : OptionChoice (x.seg.tsValues.map Prod.fst) x.d.tsVal)
    (hnoUnsent : cfg.checkSynSentTsEcho = true → synSentUnsentEcho cfg p x = false) :
    RecvOk net cfg a p x := by
  have hps := peerSyn_none_of_noProc hnp
  have hsy := TcpLayerTopHandshakeSynSentRecv.synced_false_of_peerSyn_none (a := a) hps
  have hpb : (x.d.action == .process) = true := by rw [hact]; rfl
  have hhs : isHandshakeSyn p x = true := by
    unfold isHandshakeSyn
    rw [hpb, peerSyns_nil_of_noProc hnp]
    simp [hrst, Segment.isInitialSyn, Segment.isSynAck, hsyn, hack]
  have hgood : ¬ (x.seg.header.flags.ack = true ∧
      (le32 x.seg.header.ack ((sndState a p).iss.getD 0) = true ∨
        lt32 (sndState a p).nxt x.seg.header.ack = true)) := by
    rw [hak, hiss, hnxt]
    simp [le32_succ_self_false, TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  unfold RecvOk
  dsimp only
  refine ⟨hrec, by simp [hrst, hre], by simp [hhs, hts], Or.inl ?_, ?_, ?_, by simp [RttmOk, hrtt],
    ?_, (fun h => by rw [hce] at h; cases h), (fun _ => by simp [hiw, Segment.isSyn, hsyn]),
    (fun h => by rw [hsy] at h; cases h)⟩
  · unfold rxEffect
    simp [hps, Segment.isSyn, hsyn, hpb, hver]
  · unfold InvalidateOk
    rw [TcpLayerTopHandshakeSynSentDropRow.tsState_none_of_peerSyn_none a p hps]
    exact hinv
  · unfold ReceiveQueueOk
    split <;> simp [hq]
  · rw [hadmit]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ActionOk
    rw [hph]
    dsimp only
    have hnotUnsent : ¬ (cfg.checkSynSentTsEcho = true ∧ x.seg.header.flags.ack = true ∧
        synSentUnsentEcho cfg p x = true) :=
      synSentUnsentEcho_guard_false hnoUnsent
    rw [ite_eq_right (by simp [hrst]), ite_eq_right hgood, ite_eq_right hnotUnsent,
      ite_eq_right (by simp [hrst]), ite_eq_left hsyn]
    exact Or.inl hact

#print axioms peerSyns_nil_of_noProc
#print axioms le32_succ_self_false
#print axioms recvOk_synAck

end TcpLayerTopHandshakeSynSentEstRecv
