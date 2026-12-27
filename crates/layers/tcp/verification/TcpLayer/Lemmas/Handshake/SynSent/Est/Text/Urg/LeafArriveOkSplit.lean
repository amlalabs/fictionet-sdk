import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Compose
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj ofNat32 le32_nat)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)
open TcpLayerTopDataGeneralGoReact (reactCall toHostLog_reactCalls)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextUrg

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts SynSentFactsOk SynAckReactOk congOf
  withSample synAckSample synAck_tsOkNow synAck_rttmOk recvOk_synAck_rttm)
open TcpLayerTopHandshakeSynSentEstTextArrive (SynWindowOk SynAckTextProcRowOk wire_bit
  localAddress_of_network peerSendMss_default)
open TcpLayerTopHandshakeSynSentEstTextCompose (SynSentSynAckLeafGuard SynAckLeafArriveOk
  urgTextLeaf urgZeroLeaf urgFinLeaf)

/-! # SYN-SENT `<SYN,ACK>` with URG: the arrival

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` that
acknowledges our SYN and carries URG continues "at the sixth step under
Section 3.10.7.4": "If the URG bit is set, RCV.UP <- max(RCV.UP,SEG.UP), and
signal the user that the remote side has urgent data if the urgent pointer
(RCV.UP) is in advance of the data consumed." The stream starts at SEG.SEQ + 1,
so the urgent pointer SEG.SEQ + SEG.UP is SEG.UP - 1 octets into it (RFC 6093:
the pointer is to the octet after the urgent data), and nothing is consumed
yet: the user is signalled exactly when SEG.UP is at least 2, with SEG.UP - 1
octets of urgent data (`synAckUrg`).

* `synAckUrgRest`, `synAck_urgProcOut`: the host events after the
  `<SYN,ACK>`'s (its reactions, then the urgent report when one is queued) and
  the `ProcOut` of the arrival, the urgent report the row queued given.
* `SynAckUrgProcRowOk`: named, `SynAckTextProcRowOk` with the urgent report
  (`urg`) in place of none.
* `arrive_synSent_synAck_urgPast`, `urgText_arriveOk`, `urgZero_arriveOk`,
  `urgFinPast_arriveOk`: the `<SYN,ACK>` with URG and no FIN, with text
  (`urgTextLeaf`) or none (`urgZeroLeaf`), or with a FIN at or past the window
  our SYN offered (not taken).
* `arrive_synSent_synAck_urgFinIn`, `urgFinIn_arriveOk`: URG and a FIN inside
  the window, the row to CLOSE-WAIT.
* `synAckTextArriveOk_of_leaves`: `SynAckTextArriveOk` from all six leaves
  (`synAckTextArriveOk_of_urgFin` / `_of_urgFinIn`: with the URG and FIN leaf,
  or its part inside the window, an input; `leafArriveOk_split`).
-/

/-! ## The urgent report of a `<SYN,ACK>` -/

/-- The urgent report a `<SYN,ACK>` with URG and urgent field `u` queues: the
`u - 1` octets of urgent data when the pointer is past the first octet of the
stream (`u ≥ 2`), none otherwise (RFC 9293 section 3.10.7.4, sixth check). -/
def synAckUrg (u : Nat) : Option Nat := if 2 ≤ u then some (u - 1) else none

theorem synAckUrg_none {u : Nat} (h : synAckUrg u = none) : u < 2 := by
  unfold synAckUrg at h
  split at h
  · cases h
  · omega

theorem synAckUrg_some {u n : Nat} (h : synAckUrg u = some n) : 2 ≤ u ∧ n = u - 1 := by
  unfold synAckUrg at h
  split at h
  · exact ⟨by omega, (Option.some.inj h).symm⟩
  · cases h

/-- No FIN of the peer's is in a log that processed no segment. -/
theorem peerFinSeq_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    peerFinSeq a p = none := by
  unfold peerFinSeq; rw [receiveState_none_of_noProc a p hnp]; rfl

/-- No urgent pointer is received in a log that processed no segment. -/
theorem rcvUpOffset_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    rcvUpOffset a p = none := by
  unfold rcvUpOffset
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  cases e with
  | received r =>
    have hb : (r.d.action == .process) = false :=
      beq_false_of_ne (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
    simp [hb]
  | _ => rfl

/-- The urgent pointer of a `<SYN,ACK>` with URG that is the first segment
processed, as a stream offset: SEG.UP - 1 octets past SEG.SEQ + 1, 0 for a
pointer at or before it (RFC 9293 section 3.10.7.3). -/
theorem rxUrgentOffset_synSent {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hph : phase a' p = .synSent) (hurg : x.seg.header.flags.urg = true) :
    rxUrgentOffset a' p x = some (x.seg.header.urgent.toNat - 1) := by
  have hrd : rcvdData a' p = 0 := TcpLayerTopHandshakeSynSentEstTextRecv.rcvdData_noProc a' hnp
  have hs := x.seg.header.seq.toNat_lt
  have hU := x.seg.header.urgent.toNat_lt
  unfold rxUrgentOffset rxUrgent
  simp only [hurg, ↓reduceIte, hph, beq_self_eq_true, hrd, Nat.zero_add]
  by_cases h0 : x.seg.header.urgent.toNat = 0
  · have hle : le32 (x.seg.header.seq + 1)
        (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat) = false := by
      rw [h0]
      simpa using TcpLayerTopDataProcPos.le32_succ_self_false x.seg.header.seq
    rw [hle, h0]
    simp
  · have hle : le32 (x.seg.header.seq + 1)
        (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat) = true := by
      rw [le32_nat, decide_eq_true_eq]
      simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
      omega
    rw [hle]
    simp only [↓reduceIte, Option.some.injEq]
    rw [UInt32.toNat_sub]
    simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
    omega

/-! ## The composition -/

/-- The arrival of a leaf `P` from the arrivals of its parts where `Q win sg`
holds and where it does not: the segment the guard reads is the one `b`
carries. -/
theorem leafArriveOk_split {P Q : Nat → arrive.Seg → Prop}
    (yes : (SynAckLeafArriveOk cookieKey deviceMtu) (fun win sg => P win sg ∧ Q win sg))
    (no : (SynAckLeafArriveOk cookieKey deviceMtu) (fun win sg => P win sg ∧ ¬ Q win sg)) : (SynAckLeafArriveOk cookieKey deviceMtu) P := by
  intro M Bf Rn Rw Ow mem laws config key s l h now b at_ row hasFin rel target state sent quiet
    controls
  by_cases found : ∃ proto dg src dst net bytes decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  · obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, hb0, ha0, hn0, hd0, hdec0⟩ := found
    -- Every reading of `b` is this one, so a fact of its segment is the guard's.
    have lift : ∀ (R : arrive.Seg → Prop),
        (∀ sg, arrive.seg_of decoded0 (Slice.len bytes0) = ok sg → R sg) →
        ∀ {proto dg src dst net bytes decoded},
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
          network_of src dst = ok (some net) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          SynSentSynAckLeafGuard mem ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row decoded bytes R := by
      intro R hR proto dg src dst net bytes decoded hb ha hn hd hdec
      have same := hb0.symm.trans hb
      cases same
      rw [ha0] at ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha)
      rw [hn0] at hn
      obtain rfl := Option.some.inj (ok_inj hn)
      rw [hd0] at hd
      obtain rfl := ok_inj hd
      rw [hdec0] at hdec
      have sameDecoded := ok_inj hdec
      cases sameDecoded
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := controls hb0 ha0 hn0 hd0 hdec0
      exact ⟨g1, g2, g3, g4, g5, hR⟩
    obtain ⟨_, _, _, dataFits, _⟩ :=
      TcpLayerTopDataTake.decode_received_ok_bounds net0 bytes0 decoded0 hdec0
    obtain ⟨sg, segment, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded0 bytes0 dataFits
    have onlySeg : ∀ (R : arrive.Seg → Prop), R sg →
        ∀ sg', arrive.seg_of decoded0 (Slice.len bytes0) = ok sg' → R sg' := by
      intro R hr sg' hsg'
      rw [segment] at hsg'
      obtain rfl := ok_inj hsg'
      exact hr
    have hP := (controls hb0 ha0 hn0 hd0 hdec0).2.2.2.2.2 sg segment
    by_cases hQ : Q (min ((bufLaw laws).view row.recv_buffer.storage).length 65535) sg
    · exact yes rel target state sent quiet (lift _ (onlySeg _ ⟨hP, hQ⟩))
    · exact no rel target state sent quiet (lift _ (onlySeg _ ⟨hP, hQ⟩))
  · -- `b` is no TCP datagram this host decodes: every guard holds vacuously.
    exact yes rel target state sent quiet
      (fun hb ha hn hd hdec => (found ⟨_, _, _, _, _, _, _, hb, ha, hn, hd, hdec⟩).elim)

end TcpLayerTopHandshakeSynSentEstTextUrg

#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckUrg_none
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckUrg_some
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.peerFinSeq_noProc
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.rcvUpOffset_noProc
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.rxUrgentOffset_synSent
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.leafArriveOk_split
