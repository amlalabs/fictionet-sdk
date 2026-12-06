import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Arrive
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Text.Open.AdvancingAckJoinsRetainedFin
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpProtoSpec.HostCalls (tcpLocalConfigOf)
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerTopDataGeneralOpenBranch (recvColdText recvTextFields)
open TcpLayerTopCloseArriveTextSpec (TextHostFrame)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOpen

/-- A no-FIN data segment can finish an already queued FIN by filling
the gap to its backing run. The completed FIN is not a receive-ring byte. -/
theorem text_open_fin_from_queue {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {position textPosition : U64}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx} {rs : ReceiveState}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (noFin : x.seg.header.flags.fin = false)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (oldNext : rs.next = UInt32.ofNat c.recv.next.val)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val))
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (liftable : 4294967296 ≤ c.recv.next.val)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (pos : textPosition.val = lifted c.recv.next.val sg.seq.val)
    (queued : ∀ y, y ∈ rs.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ∨
        y = UInt32.ofNat c.recv_cold.early_fin.val)
    (acks : ∀ w ∈ sentAcks a p, ∀ y, le32 (UInt32.ofNat c.recv.next.val) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat c.recv.next.val) (c.recv.edge.val - c.recv.next.val) y = true)
    (remainder : ∀ sa ∈ sentAcks a p, ∀ w,
      remainingWindow (UInt32.ofNat c.recv.next.val) sa = some w →
      w.1 = UInt32.ofNat c.recv.next.val ∧ w.2 ≤ c.recv.edge.val - c.recv.next.val)
    (hbuf : RecvBufAt lwB c a p dl) (hearly : RecvEarlyAt lwB lwE c a p)
    (nativeState : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (positionRun : seq.lift_seq c.recv.next sg.seq = ok position)
    (textPositionRun : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
        held.1 ≤ c.recv.next.val + min
          (min (min (sg.text.val - (c.recv.next.val - textPosition.val)) (c.recv.edge.val - c.recv.next.val))
            ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
          (c.recv_cold.early_fin.val - c.recv.next.val))
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view c6.early.rows) c6.early.len))
    (run : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c6) :
    ReceiveQueueOk a p x ∧
    RcvSyncAt lwE c6 a (p ++ [.received x]) ∧ RecvBufAt lwB c6 a (p ++ [.received x]) dl ∧
    RecvEarlyAt lwB lwE c6 a (p ++ [.received x]) := by
  have noNativeFin : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hseg.flags]; exact noFin)
  obtain ⟨beforeFin, afterFin, actual, call, _, _, _, _, _, finished, finalNext,
      take, sameRing, emptyRuns, sameEdge, sameIrs, _⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes bR bM eR eM lwB lwE c sg bytes
      position textPosition c.recv.next.val nativeState mask ring runs kept edge oldFin positionRun
      textPositionRun inOrder newText noNativeFin fit backed
  rw [run] at call
  obtain rfl := TcpLayerArrive.ok_inj call
  exact receive_from_completed_retained_fin lwB lwE hseg hdata noSyn (Or.inl noFin) verdict action
    rxNext receiveWindow peer establishedAfter before oldNext pending marker oldFin kept liftable
    span pos queued acks remainder hbuf hearly runs outputQueue finished finalNext take
    sameRing emptyRuns sameEdge sameIrs

/-- The pure advancing ACK at RCV.NXT keeps the backed FIN in the actual
output row when its segment carries no sequence space. -/
theorem advancing_ack_without_text {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (flags : (sg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (position : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (empty : ¬ sg.text > 0#usize) :
    c2.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv = c.recv ∧ final.recv_buffer = c.recv_buffer ∧ final.early = c.early ∧
    final.recv_cold.early_fin = c.recv_cold.early_fin := by
  obtain ⟨una, noReply, input, output, state, recv, buffer, early, cold, _, _, text, finalState,
    finalRecv, finalRing, finalEarly, finalCold, _, _, _, _, _, _, _, _, _⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have same := TcpLayerTopDataGeneralPredictedSpec.arrive_text_empty_eq iR iM eR eM input sg bytes
    (Or.inl state) (TcpLayerTopDataGeneralPredictedSpec.pred_has sg.flags flags).1
    (TcpLayerTopDataGeneralPredictedSpec.pred_has sg.flags flags).2.2.1
    (TcpLayerTopDataGeneralPredictedSpec.pred_has sg.flags flags).2.2.2.1
    (by rw [recv]; exact position) empty
  have bounded : ¬ input.recv.next ≥ seq.LIMIT := by
    change ¬ seq.LIMIT.val ≤ input.recv.next.val
    rw [recv]
    exact Nat.not_le_of_gt env.next_lim
  rw [ite_eq_right bounded, text] at same
  obtain rfl := TcpLayerArrive.ok_inj same
  exact ⟨una, noReply, finalState.trans state, finalRecv.trans recv, finalRing.trans buffer,
    finalEarly.trans early, congrArg (fun fields => fields.1.1) (finalCold.trans cold)⟩

#print axioms advancing_ack_without_text
/-- An advancing ACK with an accepted segment builds a valid receive event
from the queue positions that the native text stage retained. -/
theorem recvOk_of_advancing_ack {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {ack : U64} {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (segment : SegRel sg arv.segment)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (noRst : arv.segment.header.flags.rst = false) (noSyn : arv.segment.header.flags.syn = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (rx : Received net bts (.accept arv.segment))
    (dispatched : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (ce : Bool) (ceForward : ce = true → arv.ce = true)
    (ceBack : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (ecn : ecnRequired p = true → c.agreed.ecn = .On)
    (queue : List UInt32) (sample : Option UInt32)
    (sampleOk : ∀ value, sample = some value →
      tsOkNow a p = true ∧
      acksNew a p (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
        (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) queue sample) = true ∧
      ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
        value = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) queue sample
    ReceiveQueueOk a p x → RecvOk net (tcpLocalConfigOf rb key) a p x := by
  intro x queueOk
  have unaLower : 4294967296 ≤ c.send.una.val := by
    have lower := env.iss_lo.trans env.iss_le_una
    rw [show seq.CYCLE.val = 4294967296 by rewrite [seq.CYCLE_eq]; decide] at lower
    exact lower
  have unaLimit : c.send.una.val < 2 ^ 62 := by
    have bound := env.una_le_max.trans_lt env.max_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at bound
    exact bound
  obtain ⟨selected, lift, liftedAck⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack unaLimit)
  rw [liftAck] at lift
  obtain rfl := TcpLayerArrive.ok_inj lift
  have bounds : TcpEffect.ackLow c ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    ⟨(TcpEffect.ackLow_le_una c).trans advancing.le, sent⟩
  have processAck : ackAction true false (sndState a p).una (sndState a p).nxt
      (ackReach (tcpLocalConfigOf rb key) a p) arv.segment.header.ack = .process := by
    rw [env.ackReach_eq rb key, env.snd_una, env.snd_nxt, segment.ack]
    rw [TcpLayerTopDataGeneralClassify.ackAction_open_low _ _ _ _ unaLower env.una_le_max
      (by have := env.flight_le; have := env.una_le_max; omega) (TcpEffect.ackLow_le_una c)
      (by
        have h1 := TcpEffect.window_low_le_ackLow c
        have h2 : c.incarnation.send.max_window.val ≤ 1073725440 := env.max_window_le
        have h3 : c.send.una.val = c.incarnation.send.una.val := rfl
        omega)
      (by simpa using sg.ack.hBounds), ← liftedAck]
    exact ite_eq_left_of_eq_true _ _ (eq_true bounds)
  open TcpLayerTopDataGeneralRx in
  have inWindow : rxInWin c arv.segment = true := by
    cases missing : rxMissing c arv.segment <;> cases paws : rxPawsRej c arv.segment <;>
      cases window : rxInWin c arv.segment <;>
      first | rfl | simp [rxVerd, missing, paws, window] at verdict
  have keepDecision : x.d.verdict ≠ .rejectSendAck := by
    show TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ _
    rw [verdict]; intro h; cases h
  have hasStamp : x.d.verdict ≠ .dropMissingTs := by
    show TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ _
    rw [verdict]; intro h; cases h
  have action : ActionOk (tcpLocalConfigOf rb key) a p x :=
    TcpLayerTopDataGeneralRxAction.actionOk_synced rb key a p x env.phase env.time_wait
      keepDecision hasStamp (Or.inr (Or.inl inWindow))
      (TcpLayerTopDataGeneralRxAction.synced_ack rb key a p x _ env.phase
        noRst noSyn hasAck processAck.symm)
  exact TcpLayerTopDataGeneralGoTextRecv.recvOk_go rb key net env c.now.val bts arv rx rfl
    dispatched hasStamp noRst noSyn hasAck ce ceForward (fun h0 _ => ceBack h0) ecn queue sample action queueOk sampleOk

#print axioms recvOk_of_advancing_ack

/-- An accepted advancing ACK that fills the gap to a retained FIN
produces a CLOSE-WAIT row and the receive decision for that row. -/
theorem advancing_ack_receives_retained_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {bts : Bytes} {arv : Arrival}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (establishedRow : c.state = .Established)
    (establishedHistory : established inc.agreed inc.proto = true)
    (segment : SegRel sg arv.segment)
    (data : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noRst : arv.segment.header.flags.rst = false)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - lifted c.recv.next.val sg.seq.val < sg.text.val)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - lifted c.recv.next.val sg.seq.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val))
    (rx : Received net bts (.accept arv.segment))
    (dispatched : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (ceForward : ce = true → arv.ce = true)
    (ceBack : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (sample : Option UInt32)
    (sampleOk : ∀ value, sample = some value →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
          (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) [] sample) = true ∧
      ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
        value = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2) :
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .CloseWait ∧
    final.ack_owed = true ∧ final.owes = true ∧
    final.timers.retransmit = afterAck.timers.retransmit ∧ final.now = afterAck.now ∧ final.rtt = afterAck.rtt ∧
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) [] sample
    RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x ∧
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvBufAt lwB final inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    needsAck inc.agreed inc.proto x = true ∧
    (∀ (m : RecvMore) (rest : List (Entry Msg)),
      (∀ e ∈ rest, TcpLayerTopDataGeneralGoLog.BurstEntry e) →
      (∀ e ∈ rest, ∀ y m', e ≠ .received y m') →
      let inc' := TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: rest)
      RcvSyncAt lwE final inc'.agreed inc'.proto ∧
      RecvBufAt lwB final inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
      RecvEarlyAt lwB lwE final inc'.agreed inc'.proto) := by
  open TcpLayerTopDataGeneralRx in
  have noMissing : rxMissing c arv.segment = false := by
    cases h : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h] at verdict
  open TcpLayerTopDataGeneralRx in
  have noPaws : rxPawsRej c arv.segment = false := by
    cases h : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, noMissing, h] at verdict
  open TcpLayerTopDataGeneralRx in
  have inWindow : rxInWin c arv.segment = true := by
    cases h : rxInWin c arv.segment
    · simp [rxVerd, noMissing, noPaws, h] at verdict
    · rfl
  have nextLimit : c.recv.next.val < 2 ^ 62 := by
    have bound := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at bound
    exact bound
  have receiveChecks :
      TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
    refine ⟨?_, ?_, ?_⟩
    · rw [missingStamp_eq c segment noRst]; exact noMissing
    · rw [pawsRejects_eq c segment]; exact noPaws
    · intro L W accepted _ length window acceptable _
      obtain ⟨W', computed, width⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
      rw [window] at computed
      obtain rfl := TcpLayerArrive.ok_inj computed
      rw [acceptable_eq c segment env.next_lo nextLimit env.wnd_le L W accepted length width acceptable]
      exact Or.inl inWindow
  have synFlag : (Flags.ofNat sg.flags.val).syn = false := segment.flags ▸ noSyn
  have finFlag : (Flags.ofNat sg.flags.val).fin = false := segment.flags ▸ noFin
  have noSynBit := and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) synFlag
  have noFinBit := and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) finFlag
  obtain ⟨position, positionRun, positionLifted⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq nextLimit)
  have noAdvance : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok position := by
    rw [noSynBit]
    change position + 0#u64 = ok position
    obtain ⟨sum, run, value⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := position) (y := 0#u64) (by
        have zero : (0#u64).val = 0 := rfl
        rw [zero, Nat.add_zero]
        scalar_tac))
    have same : sum = position := UScalar.eq_of_val_eq (by simpa using value)
    simpa only [same] using run
  obtain ⟨una, noReply, closed, consumed, next, empty, edgeFrame, irs, ackOwed, owes,
    timer, clock, rtt, _, _, beforeFin, _, _, _, _, _, _, _, received, ringFrame⟩ :=
    advancing_ack_joins_retained_fin lwB lwE env establishedRow run
      (segment.flags ▸ noRst) receiveChecks.1 receiveChecks.2 synFlag
      (segment.flags ▸ hasAck) go liftAck advancing sent ring runs kept edge fresh positionRun
      noAdvance (positionLifted.symm ▸ inOrder) (positionLifted.symm ▸ newText)
      noFinBit fit (positionLifted.symm ▸ backed)
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
    (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) [] sample
  have receiveProof := retained_fin_receive_of_row lwB lwE (bts := bts) env rowMatch establishedRow
    (Bool.or_eq_true_iff.mpr (Or.inl establishedHistory)) segment data noSyn (Or.inl noFin) verdict fresh kept positionLifted runs consumed next
    received ringFrame empty edgeFrame irs (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c) sample
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  obtain ⟨queueOk, sync, buffer, early⟩ := receiveProof
  refine ⟨una, noReply, closed, ackOwed, owes,
    timer, clock, rtt, ?_, queueOk, sync, buffer, early, ?_, ?_⟩
  · exact recvOk_of_advancing_ack rb key net env segment verdict noRst noSyn hasAck liftAck
      advancing sent rx dispatched ce ceForward ceBack (fun h0 => (rowMatch.ecn_sync connected).2.2.1 h0 env.peer_syn)
      [] sample sampleOk queueOk
  · obtain ⟨after, afterState, afterNext, _⟩ := sync
    have taken : x.taken = true := by
      have accepted : x.d.verdict = .accept := verdict
      unfold Rx.taken
      rw [accepted]
      rfl
    have lower : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
    have upper : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
    have span : c.recv_cold.early_fin.val + 1 - c.recv.next.val < 2147483648 := by
      have width := env.wnd_le
      omega
    rw [needsAck_of_receiveState _ _ _ env.rcv afterState, taken, Bool.true_and, env.rcv_next,
      afterNext, next, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    change TcpProtoSpec.Before.lt32 (UInt32.ofNat c.recv.next.val)
      (UInt32.ofNat (c.recv_cold.early_fin.val + 1)) = true
    have distance := ofNat32_sub_toNat (a := c.recv.next.val) (b := c.recv_cold.early_fin.val + 1)
      (by omega) (by omega)
    unfold TcpProtoSpec.Before.lt32
    rw [distance]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    omega
  · intro m rest burst noReceive
    exact TcpLayerTopDataGeneralGoTextRecv.rx_payload_procInc
      (c6 := final) (c' := final) burst noReceive rfl rfl rfl rfl sync buffer early

/-- An accepted pure advancing ACK leaves its backed FIN pending in both
the row returned by general arrival and the RFC receive state. -/
theorem advancing_empty_ack_keeps_retained_fin {B E Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {nm : Nat}
    {inc : TcpProtoSpec.HostForm.Inc Msg} {rs : ReceiveState}
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {wireNet : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {key : Std.Array U8 32#usize}
    {ce : Bool} {reply : arrive.Reply} {ack : U64}
    {bts : Bytes} {arv : Arrival}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (rowMatch : RowMatchesInc lwB lwE l nm c inc)
    (history : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed inc.proto)
    (established : c.state = .Established)
    (segment : SegRel sg arv.segment)
    (empty : arv.segment.data = [])
    (noRst : arv.segment.header.flags.rst = false)
    (noSyn : arv.segment.header.flags.syn = false) (noFin : arv.segment.header.flags.fin = false)
    (hasAck : arv.segment.header.flags.ack = true)
    (verdict : TcpLayerTopDataGeneralRx.rxVerd c arv.segment = .accept)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of wireNet sourcePort destPort = ok ends)
    (run : arrive_row_with iR iM eR eM original key decoded sg bytes wireNet
      sourcePort destPort ce now = ok (reply, final))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (pureAck : (sg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (atNext : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (sample : Option UInt32) :
    ∃ sacks sackLen marked afterAck,
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked = ok (reply, final) ∧
    arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv_buffer = c.recv_buffer ∧
    let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c)
      (boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ++
        [UInt32.ofNat c.recv_cold.early_fin.val]) sample
    ReceiveQueueOk inc.agreed inc.proto x ∧
    RcvSyncAt lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    RecvEarlyAt lwB lwE final inc.agreed (inc.proto ++ [.received x]) ∧
    needsAck inc.agreed inc.proto x = false := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes wireNet sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  have connected : HasFourTuple c.state := by rw [established]; trivial
  have markerPresent : (keptPeerFin c).isSome = true := by
    rw [keptPeerFin, ite_eq_left ⟨fresh, kept.1, kept.2⟩]
    rfl
  have backing := rowMatch.kept_fin_backed connected markerPresent
  obtain ⟨sacks, sackLen, marked, afterAck, native, go, _, _, _, _, _⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backing liftAck advancing sent run
  have noText : ¬ sg.text > 0#usize := by
    change ¬ 0 < sg.text.val
    rw [segment.text, empty]
    exact Nat.lt_irrefl 0
  obtain ⟨una, noReply, state, recv, buffer, early, marker⟩ :=
    advancing_ack_without_text lwB lwE env established native (segment.flags ▸ noRst) stamp checks
      (segment.flags ▸ noSyn) (segment.flags ▸ hasAck) go liftAck advancing sent pureAck atNext noText
  obtain ⟨accepted, noPositions⟩ := empty_accept_taken (now := c.now.val) (bts := bts)
    (ceHonored := ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn c)
    (queue := boardSeqs (boardOf (lwE.view c.early.rows) c.early.len) ++
      [UInt32.ofNat c.recv_cold.early_fin.val]) (sample := sample)
    (a := inc.agreed) (p := inc.proto) verdict empty noSyn noFin
  obtain ⟨queueOk, sync, held, needs, -⟩ := retained_fin_queue_without_new_positions env rowMatch
    (Or.inl established) history fresh kept runs recv buffer early marker accepted noFin noPositions rfl
    (fun y => by
      show y ∈ _ ++ [_] ↔ _
      rw [List.mem_append, List.mem_singleton])
  exact ⟨sacks, sackLen, marked, afterAck, native, go, una, noReply, state, buffer,
    queueOk, sync, held, needs⟩

#print axioms text_open_fin_from_queue
#print axioms advancing_ack_receives_retained_fin
#print axioms advancing_empty_ack_keeps_retained_fin

end TcpLayerTopDataGeneralGoTextOpen
