import TcpSerialEquivalence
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
import TcpLayer.Lemmas.Arrive.AckCheckUna
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Scoreboard

/-! # The fifth check before this end's SYN,ACK has gone, in `rfc/tcp` (`TcpLayerTopHandshakeSynRecvUnsentRfc`)

A SYN-RECEIVED log with no SYN of ours (`ourSyns p = []`, which
`RowMatchesInc.unsent_syn_no_syns` gives while SND.MAX = ISS) has
`sndState a p = SndState.init`: SND.UNA = SND.NXT = 0 and MAX.SND.WND = 0
(`TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil`). Against those,
RFC 9293 section 3.10.7.4's fifth check in SYN-RECEIVED with the RFC 5961
section 5.2 ACK test (`ackAction`) answers SEG.ACK = 0 with
`<SEQ=SEG.ACK><CTL=RST>` and every other SEG.ACK with an ACK
(`ackAction_unsent`), as the native `ack_before_syn_ack` does
(`TcpLayerTopHandshakeSynRecvUnsentRun.ack_before_syn_ack_eq`).
`syncedActionOk_unsent_ack` is that decision for an `<ACK>` with no RST that
is past the fourth check (`PastSynCheck`).

With no SYN of ours the handshake has not been seen (`handshakeSeen_unsent`):
Timestamps are not in force (`tsOkNow_unsent`) and no window scaling is
(`rcvShiftNow_unsent`). The receiver's decision on such a log reads the row
with Timestamps off (`offRow`): no TSval for PAWS, no invalidation, and the
verdict is the window's alone (`rxVerd_off`), as the native arrival skips the
missing-TSopt drop and PAWS before the SYN,ACK has gone.
`tsState_snoc_unsent`: a received segment only moves the timestamp state's
last-segment time. `recvOk_unsent`: `RecvOk` of that decision for a segment
that is not processed.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvUnsentRfc

/-- The fifth check against SND.UNA = SND.NXT = 0 and MAX.SND.WND = 0, in
SYN-RECEIVED with the RFC 5961 ACK test: SEG.ACK = 0 is answered with
`<SEQ=SEG.ACK><CTL=RST>`, every other SEG.ACK with an ACK. -/
theorem ackAction_unsent (ack : UInt32) :
    ackAction true true 0 0 0 ack = if ack = 0 then .replyRst else .replyAck := by
  have key : ∀ s t : UInt32, lt32 s t =
      (decide (0 < (t - s).toNat) && decide ((t - s).toNat < 2 ^ 31)) := by
    intro s t
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    rfl
  by_cases h0 : ack = 0
  · subst h0
    decide
  · have hs := ack.toNat_lt
    have hn : ack.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp (by rw [e]; rfl))
    have d1 := UInt32.toNat_sub ack (0 - UInt32.ofNat 0)
    have d2 := UInt32.toNat_sub (0 : UInt32) ack
    have z1 : (0 - UInt32.ofNat 0 : UInt32).toNat = 0 := by decide
    have z2 : (0 : UInt32).toNat = 0 := rfl
    have notBoth : ¬ (le32 (0 - UInt32.ofNat 0) ack = true ∧ le32 ack 0 = true) := by
      unfold le32
      rw [key, key]
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      rintro ⟨h1 | ⟨_, h1⟩, h2 | ⟨_, h2⟩⟩
      all_goals first
        | (have e := congrArg UInt32.toNat h1; omega)
        | (have e := congrArg UInt32.toNat h2; omega)
        | omega
    unfold ackAction
    rw [ite_eq_left ⟨rfl, notBoth⟩, ite_eq_right h0]

/-- An `<ACK>` with no RST, past the SYN check, on a SYN-RECEIVED log with no SYN of
ours: the decision is `<SEQ=SEG.ACK><CTL=RST>` for SEG.ACK = 0 and an ACK
otherwise (bad-ACK pacing does not apply before our SYN is sent). -/
theorem syncedActionOk_unsent_ack (rb : Aeneas.Std.Usize) (key : Aeneas.Std.Array Aeneas.Std.U8 32#usize)
    (a : Agreed) (p : List Event) (x : Rx) (act : RxAction)
    (hph : phase a p = .synReceived) (hsyns : ourSyns p = [])
    (hrst : x.seg.header.flags.rst = false)
    (past : TcpLayerTopHandshakeSynRecvClassifyRfc.PastSynCheck a p x)
    (hack : x.seg.header.flags.ack = true) :
    SyncedActionOk (tcpLocalConfigOf rb deviceMtu key) a p x act ↔
      act = if x.seg.header.ack = 0 then .replyRst else .replyAck := by
  have hst := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil a p hsyns
  have e : ackAction (tcpLocalConfigOf rb deviceMtu key).rfc5961Ack (phase a p == .synReceived)
      (ackCheckUna (tcpLocalConfigOf rb deviceMtu key) a p) (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb deviceMtu key) a p) x.seg.header.ack =
      if x.seg.header.ack = 0 then .replyRst else .replyAck := by
    rw [ackCheckUna_of_synReceived _ a p hph]
    unfold ackReach
    rw [hst, hph]
    exact ackAction_unsent _
  unfold SyncedActionOk
  have active : ¬(x.seg.header.flags.syn = true ∧ relistens a p = false ∧
      (tcpLocalConfigOf rb deviceMtu key).rfc5961Syn = true) := by
    rcases past with syn | ⟨listens, -, -⟩ <;> simp [*]
  have window : ¬(x.seg.header.flags.syn = true ∧ synInWindow a p x = true) := by
    rcases past with syn | ⟨-, -, before⟩ <;> simp [*]
  simp only [hrst, active, window, hack, past.no_retry, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    hsyns, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_and]
  rw [e]

/-! ## The log before this end's SYN,ACK -/

/-- No SYN of ours: the handshake has not been seen. -/
theorem handshakeSeen_unsent (p : List Event) (hsyns : ourSyns p = []) :
    handshakeSeen p = false := by
  unfold handshakeSeen; rw [hsyns]; simp

/-- No SYN of ours: Timestamps are not in force (RFC 7323 section 3.2). -/
theorem tsOkNow_unsent (a : Agreed) (p : List Event) (hsyns : ourSyns p = []) :
    tsOkNow a p = false := by
  unfold tsOkNow; rw [handshakeSeen_unsent p hsyns]; simp

/-- No SYN of ours: no window scaling is in force (RFC 7323 section 2.2). -/
theorem rcvShiftNow_unsent (a : Agreed) (p : List Event) (hsyns : ourSyns p = []) :
    rcvShiftNow a p = 0 := by
  unfold rcvShiftNow; rw [handshakeSeen_unsent p hsyns]; simp

/-- A received segment on a SYN-RECEIVED log with no SYN of ours moves only
the last-segment time of the timestamp state. -/
theorem tsState_snoc_unsent (a : Agreed) (p : List Event) (x : Rx)
    (hps : (peerSyn p).isSome = true) (hsyns : ourSyns p = []) :
    tsState a (p ++ [.received x]) = (tsState a p).map (fun tc => { tc with lastSegmentMs := x.t }) := by
  rw [TcpLayerTopDataGeneralRx.tsState_snoc_received]
  unfold rxEffect
  have hn : (peerSyn p).isNone = false := by
    cases h : peerSyn p with
    | none => rw [h] at hps; cases hps
    | some _ => rfl
  have h1 : tsOkNow a p = false := tsOkNow_unsent a p hsyns
  have h2 : tsOkNow a (p ++ [.received x]) = false := by
    apply tsOkNow_unsent
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received, hsyns]
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  cases tsState a p with
  | none => simp [h2]
  | some tc => simp [h1]

/-- No SYN of ours: no segment is the SYN,ACK crossing our SYN. -/
theorem crossingSynAck_unsent (p : List Event) (x : Rx) (hsyns : ourSyns p = []) :
    crossingSynAck p x = false := by
  apply crossingSynAck_false_of_tests
  have hnone : (txs p).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht hI
    have hmem : t.seg ∈ ourSyns p := by
      unfold ourSyns
      simp only [List.mem_filter, List.mem_map]
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      simp only [Segment.isInitialSyn, Bool.and_eq_true] at hI
      exact hI.1
    rw [hsyns] at hmem
    cases hmem
  unfold crossingSynAckTests
  rw [hnone]

/-! ## The decision read with Timestamps off -/

variable {B E : Type}

/-- The row read with Timestamps off: what the receiver's decision on a log
before this end's SYN,ACK reads (no TSval for PAWS, no invalidation, no
missing-TSopt drop). -/
def offRow (c : conn.Conn B E) : conn.Conn B E :=
  { c with incarnation.agreed.stamps := .Off }

open TcpLayerTopDataGeneralRx

@[simp] theorem rxTsOn_off (c : conn.Conn B E) : rxTsOn (offRow c) = false := rfl

@[simp] theorem rxRcvNxt_off (c : conn.Conn B E) : rxRcvNxt (offRow c) = rxRcvNxt c := rfl

@[simp] theorem rxRcvWnd_off (c : conn.Conn B E) : rxRcvWnd (offRow c) = rxRcvWnd c := rfl

@[simp] theorem rxInWin_off (c : conn.Conn B E) (s : Segment) :
    rxInWin (offRow c) s = rxInWin c s := rfl

/-- With Timestamps off the verdict is the window's. -/
theorem rxVerd_off (c : conn.Conn B E) (s : Segment) :
    rxVerd (offRow c) s = if rxInWin c s then .accept else .outsideWindow := by
  cases h : rxInWin c s <;> simp [rxVerd, rxPawsRej, h]

theorem rxVerd_off_ne_reject (c : conn.Conn B E) (s : Segment) :
    rxVerd (offRow c) s ≠ .rejectSendAck := by
  rw [rxVerd_off]; split <;> simp

theorem rxVerd_off_ne_missing (c : conn.Conn B E) (s : Segment) :
    rxVerd (offRow c) s ≠ .dropMissingTs := by
  rw [rxVerd_off]; split <;> simp

/-- `RecvOk` of the decision read with Timestamps off, for a segment that is
not processed, on a SYN-RECEIVED log with no SYN of ours. -/
theorem recvOk_unsent (net : Network) (rb : Usize) (key : Std.Array U8 32#usize)
    (a : Agreed) (p : List Event) (c : conn.Conn B E)
    (t : Nat) (bts : Bytes) (arv : Arrival) (act : RxAction) (ceHon throttled : Bool)
    (rs : ReceiveState)
    (hrecv : Received net bts (.accept arv.segment))
    (hph : phase a p = .synReceived) (hsyns : ourSyns p = [])
    (hpaws : a.pawsEnabled = true)
    (hlr_le : ∀ tc, tsState a p = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs)
    (ht : t = c.now.val)
    (hrs : receiveState a p = some rs) (hnext : rs.next = rxRcvNxt c)
    (hwins : ∀ sa ∈ sentAcks a p, ∀ w, remainingWindow (rxRcvNxt c) sa = some w →
      w.1 = rxRcvNxt c ∧ w.2 ≤ rxRcvWnd c)
    (hwnd : rxRcvWnd c < 65536)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hne : act ≠ .process)
    (hce1 : ceHon = true → arv.ce = true ∧ arv.segment.header.flags.rst = false)
    (hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (openRxWithThrottle (offRow c) t bts arv act ceHon rs.queued none throttled)) :
    RecvOk net (tcpLocalConfigOf rb deviceMtu key) a p
      (openRxWithThrottle (offRow c) t bts arv act ceHon rs.queued none throttled) := by
  have hts0 : tsOkNow a p = rxTsOn (offRow c) := by rw [tsOkNow_unsent a p hsyns]; rfl
  refine TcpLayerTopHandshakeSynRecvClassifyRfc.recvOk_sr net rb key a p (offRow c) t bts arv act
    ceHon rs.queued none throttled rs hrecv
    (TcpLayerTopHandshakeSynRecvClassifyRfc.synced_of_sr a p hph)
    (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr a p hph) hpaws hts0
    (fun h => by simp at h) (fun h => by simp at h) hlr_le ht hrs hnext
    (TcpLayerTopDataProcRecvOk.inWindowOk_of_remainingWindow_le _ _ hwins)
    (by rw [rcvShiftNow_unsent a p hsyns]; simpa using hwnd) ?_ hdisc
    hact
    (TcpLayerTopDataGeneralRxRecv.receiveQueueOk_unprocessed a p _ rs hrs hne rfl)
    (TcpLayerTopDataGeneralRxRecv.rttmOk_none net _ a p _ rfl) hce1
    (fun _ _ h => absurd h hne)
  have hb : (act == .process) = false := by simpa using hne
  unfold isHandshakeSyn
  rw [crossingSynAck_unsent p _ hsyns]
  show ((act == .process || false) && _ && _) = false
  rw [hb]; rfl

#print axioms ackAction_unsent
#print axioms syncedActionOk_unsent_ack
#print axioms handshakeSeen_unsent
#print axioms tsOkNow_unsent
#print axioms rcvShiftNow_unsent
#print axioms tsState_snoc_unsent
#print axioms crossingSynAck_unsent
#print axioms rxVerd_off
#print axioms recvOk_unsent

end TcpLayerTopHandshakeSynRecvUnsentRfc
