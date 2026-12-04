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
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Handshake.SynSent.Recv

/-! # SYN-SENT: the decision on a crossing `<SYN>` (simultaneous open)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK is processed. Before the peer's SYN the connection is not
synchronized, so the segment is judged by its SYN bit alone (in window,
accepted), and its Timestamps value is the one of the handshake SYN (RFC 7323
section 3.2).

`recvOk_crossingSyn`: `RecvOk` of such a processed arrival on a SYN-SENT log
in which no arrival was processed, for every `Agreed`. This is the `RecvOk`
input of `TcpLayerTopHandshakeSynSentSynTrace.endpointTraceUntimed_crossingSyn`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingRecv

/-- Before any processed arrival, the peer has no initial SYN on the log: the
only SYNs `peerSyns` could hold then are SYN,ACKs. -/
theorem peerSyns_no_initial_of_noProc {p : List Event} (hnp : NoProc p) :
    (peerSyns p).any (·.isInitialSyn) = false := by
  have hfind : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hnp r hr h.2
  unfold peerSyns
  simp only [hfind, Option.map_none]
  rw [List.any_eq_false]
  intro s hs
  simp only [List.filterMap_cons, id, List.filterMap_nil] at hs
  split at hs
  · simp at hs
  · rename_i b hsa
    simp only [List.mem_singleton] at hs
    subst hs
    obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some hsa
    rcases pe with ⟨q, e⟩
    cases e with
    | received r =>
      simp only at hpe
      split at hpe
      · rename_i hc
        obtain rfl := Option.some.inj hpe
        simp only [Segment.isSynAck, Bool.and_eq_true] at hc
        simp [Segment.isInitialSyn, hc.1.2]
      · cases hpe
    | _ => simp at hpe

/-- `RecvOk` of a processed `<SYN>` without ACK or RST on a log where no
arrival was processed (`peerSyn p = none`, so phase `.start` or `.synSent`):
accepted, in window, its Timestamps value chosen from the segment, nothing
invalidated or queued, no RTT sample. -/
theorem recvOk_crossingSyn_of_peerSyn_none (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (x : Rx) (hnp : NoProc p) (hps : peerSyn p = none)
    (hact : x.d.action = .process) (hver : x.d.verdict = .accept)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrtt : x.d.rttSampleTicks = none) (hre : x.d.rstEcho = none)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = true)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hack : x.seg.header.flags.ack = false)
    (hrec : Received net x.bytes (.accept x.seg))
    (hadmit : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hts : OptionChoice (x.seg.tsValues.map Prod.fst) x.d.tsVal) :
    RecvOk net cfg a p x := by
  have hsy := TcpLayerTopHandshakeSynSentRecv.synced_false_of_peerSyn_none (a := a) hps
  have hpb : (x.d.action == .process) = true := by rw [hact]; rfl
  have hhs : isHandshakeSyn p x = true := by
    unfold isHandshakeSyn
    rw [hpb, peerSyns_no_initial_of_noProc hnp]
    simp [hrst, Segment.isInitialSyn, hsyn, hack]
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
    rcases TcpLayerTopHandshakeSynSentOwed.phase_ne_synced_of_peerSyn_none (a := a) hps with hph | hph <;>
      (rw [hph]; simp [hrst, hack, hsyn, hact])

/-- `RecvOk` of a processed `<SYN>` without ACK or RST on a log where no
arrival was processed (SYN-SENT): accepted, in window, its Timestamps value
chosen from the segment, nothing invalidated or queued, no RTT sample. -/
theorem recvOk_crossingSyn (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hnp : NoProc p) (hps : peerSyn p = none) (_hph : phase a p = .synSent)
    (hact : x.d.action = .process) (hver : x.d.verdict = .accept)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrtt : x.d.rttSampleTicks = none) (hre : x.d.rstEcho = none)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = true)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hack : x.seg.header.flags.ack = false)
    (hrec : Received net x.bytes (.accept x.seg))
    (hadmit : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hts : OptionChoice (x.seg.tsValues.map Prod.fst) x.d.tsVal) :
    RecvOk net cfg a p x :=
  recvOk_crossingSyn_of_peerSyn_none net cfg a p x hnp hps hact hver hinv hq hrtt hre hce hiw
    hsyn hrst hack hrec hadmit hts

#print axioms recvOk_crossingSyn

end TcpLayerTopHandshakeSynSentCrossingRecv
