import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept

/-! # SYN-SENT `<SYN,ACK>`: the readings of the log after it (`TcpLayerTopHandshakeSynSentEstLog`)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: "SND.UNA should be
advanced to equal SEG.ACK (if there is an ACK), and any segments on the
retransmission queue that are thereby acknowledged should be removed." With
only our SYN sent (SND.UNA = ISS, SND.NXT = ISS + 1) the acceptable SEG.ACK is
ISS + 1. The window is taken from the `<SYN,ACK>` unscaled (RFC 7323 section
2.2: "The Window field in a SYN (i.e., a <SYN> or <SYN,ACK>) segment itself is
never scaled"), and SND.WL1, SND.WL2 are set from SEG.SEQ and SEG.ACK
(section 3.10.7.4, fifth check).

* `sndState_synAck`: the send variables of the log after the `<SYN,ACK>`,
  under any `Agreed`.
* `outstanding_synAck`: nothing is outstanding after it.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc sndState_agreed_noProc sndShiftNow_noProc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstLog

theorem le32_self (u : UInt32) : le32 u u = true := by
  unfold le32; simp

theorem le32_succ (u : UInt32) : le32 u (u + 1) = true := by
  unfold le32; simp [TcpLayerTopHandshakeSynSentEstKept.lt32_succ]

/-- The send variables after a `<SYN,ACK>` whose SEG.ACK acknowledges only our
SYN. -/
theorem sndState_synAck {a a' : Agreed} {p : List Event} {x : Rx}
    (hnp : NoProc p) (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hsa : (sndState a p).synAcked = false)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1) :
    sndState a' (p ++ [.received x]) =
      { sndState a p with
        una := (sndState a p).una + 1
        synAcked := true
        wnd := some (x.seg.header.seq, (sndState a p).una + 1, peerWindow x.seg 0)
        effWnd := peerWindow x.seg 0
        maxWnd := max (sndState a p).maxWnd (peerWindow x.seg 0) } := by
  have hs : sndState a' p = sndState a p := (sndState_agreed_noProc a a' p hnp).symm
  have hiss' : (sndState a' p).iss.isSome = true := by rw [hs, hiss]; rfl
  have hafter := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack a' p x hact
    hackf hiss'
  dsimp only at hafter
  rw [hafter, sndShiftNow_noProc a' hnp, hs, hak, hnxt]
  simp [TcpLayerTopHandshakeSynSentEstKept.lt32_succ, le32_self, le32_succ, hsa, hiss, hnxt]

/-- Nothing is outstanding once SND.UNA reaches SND.NXT. -/
theorem outstanding_of_una_eq_nxt {st : SndState} (h : st.una = st.nxt) (y : UInt32) :
    outstanding st y = false := by
  unfold outstanding inRange32
  rw [h]
  have h0 : (st.nxt - st.nxt).toNat = 0 := by simp
  rw [h0]
  cases SerialArithmetic.distance SerialArithmetic.tcpBits st.nxt.toNat y.toNat <;> simp

/-- A `<SYN,ACK>` whose only octet is its SYN offers no receive position. -/
theorem receivePositions_synAck_bare {a : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hlen : x.seg.segLen = 1) : receivePositions a p x = [] := by
  unfold receivePositions
  rw [hlen, TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp]
  simp

/-- The receive state after a taken `<SYN,ACK>` whose only octet is its SYN:
RCV.NXT = SEG.SEQ + 1 (RFC 9293 section 3.10.7.3), no FIN. -/
theorem receiveState_synAck_bare {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hlen : x.seg.segLen = 1) :
    receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false } := by
  have hpos := receivePositions_synAck_bare (a := a') hnp hlen
  have h0 : receiveState a' p = none :=
    TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' p hnp
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp [receiveStep, receiveArrival, htaken, hpos, consumePositions]

/-- No data octet has been received after such a `<SYN,ACK>`. -/
theorem rcvdData_synAck_bare {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hlen : x.seg.segLen = 1) :
    rcvdData a' (p ++ [.received x]) = 0 := by
  unfold rcvdData
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append]
  refine Nat.add_eq_zero_iff.mpr ⟨?_, ?_⟩
  · apply List.sum_eq_zero
    intro n hn
    obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      dsimp only
      rw [TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' _ hq]
      cases receiveState a' q <;> rfl
    | _ => rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [receiveState_synAck_bare hnp htaken hlen,
      TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' p hnp]
    simp

/-- `UnackedRxLe` right after the first processed arrival of a log with none processed before
(`TcpLayerTopInv.unackedRxLe_first_syn`). -/
theorem unackedRxLe_noProc_syn {st : fictionet_layer_tcp.conn.State} {nx ed : Nat} {a' : Agreed}
    {p : List Event} {x : Rx} {qd : List UInt32} {fn : Option UInt32} {fd : Bool}
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc p)
    (hrs : receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := qd, fin := fn, finDone := fd })
    (hst : st ≠ .SynSent) :
    TcpLayerTopInv.UnackedRxLe st nx ed a' (p ++ [.received x]) :=
  TcpLayerTopInv.unackedRxLe_first_syn hnp
    (TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc a' _ hnp) hrs hst

end TcpLayerTopHandshakeSynSentEstLog

#print axioms TcpLayerTopHandshakeSynSentEstLog.sndState_synAck
#print axioms TcpLayerTopHandshakeSynSentEstLog.outstanding_of_una_eq_nxt
#print axioms TcpLayerTopHandshakeSynSentEstLog.receiveState_synAck_bare
#print axioms TcpLayerTopHandshakeSynSentEstLog.rcvdData_synAck_bare
