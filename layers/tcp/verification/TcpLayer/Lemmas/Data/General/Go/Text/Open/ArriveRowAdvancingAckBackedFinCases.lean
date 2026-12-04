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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.PendingFin
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.Go.Text.Open.AdvancingAckJoinsRetainedFin
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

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

/-- The actual advancing-ACK continuation keeps its pending FIN when
in-order text leaves the established receive phase open. -/
theorem advancing_ack_keeps_fin_after_inorder_text {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c afterAck final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, afterAck))
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (remains : final.state = .Established ∨
      TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition) :
    afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
    final.recv.fin = false ∧ final.recv_cold.early_fin = c.recv_cold.early_fin ∧
    final.recv.next.val < c.recv_cold.early_fin.val ∧
    (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
      held.2 = c.recv_cold.early_fin.val) ∧
    TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
    recvColdText final.recv_cold = recvColdText c.recv_cold ∧
    final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧ TextHostFrame c final ∧
    final.ack_owed = true ∧ final.owes = true ∧ ColdMaskSound final ∧
    final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
  obtain ⟨una, noReply, input, output, state, recv, buffer, early, cold, inputHost, mask, textRun, stateAfter,
    finalRecv, finalRing, finalEarly, finalCold, finalHost, finalAck, finalOwes, _, _, _, _, _, _, finalSound⟩ :=
    advancing_ack_text_stage lwB lwE env established run noRst stamp checks noSyn hasAck
      go liftAck advancing sent
  have marker : input.recv_cold.early_fin = c.recv_cold.early_fin := congrArg (fun fields => fields.1.1) cold
  have finalMarker : final.recv_cold.early_fin = output.recv_cold.early_fin := congrArg (fun fields => fields.1.1) finalCold
  have keptInput : TcpLayerArrive.KeptFin input := by
    change input.recv.next.val ≤ input.recv_cold.early_fin.val ∧
      input.recv_cold.early_fin.val < input.recv.edge.val
    rw [recv, marker]
    exact kept
  have backedInput : ∃ held ∈ boardOf (lwE.view input.early.rows) input.early.len,
      held.2 = input.recv_cold.early_fin.val := by
    rw [early, marker]
    exact backed
  have staysOpen : output.state = input.state ∨
      TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE input sg textPosition :=
    remains.imp (fun h => (stateAfter.symm.trans h).trans state.symm) (by
      intro short
      unfold TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun at *
      rw [recv, buffer, early, marker]
      exact short)
  obtain ⟨stillOpen, pending, held, pointer, reports, textHost, _, preserved, textSound⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_inorder_keeps_pending_fin iR iM eR eM lwB lwE
      (Or.inl state) mask (by rw [buffer]; exact ring) (by rw [early, recv, buffer]; exact runs)
      (by rw [recv]; exact fresh) keptInput (by rw [recv]; exact edge)
      (by rw [recv]; exact lifted) textLifted (by rw [recv]; exact inOrder)
      (by rw [recv]; exact newText) noFin noUrg fit textRun staysOpen
  obtain ⟨below, stillBacked, octets, ack, counted⟩ := preserved backedInput
  have textFields : recvTextFields output = recvTextFields input := by
    unfold recvTextFields
    rw [held, reports]
  have fields := finalCold.trans (textFields.trans cold)
  have live : final.state ≠ .Closed := by
    rw [stateAfter, stillOpen, state]
    intro impossible
    cases impossible
  refine ⟨una, noReply, (stateAfter.trans stillOpen).trans state, by rw [finalRecv]; exact pending,
    finalMarker.trans ((congrArg conn.RecvCold.early_fin held).trans marker), ?_, ?_, ?_,
    congrArg Prod.fst fields, by rw [finalRecv, pointer, recv], congrArg Prod.snd fields,
    (inputHost.trans textHost).trans finalHost, finalAck ack, finalOwes live ack, finalSound textSound,
    by rw [finalRecv, counted, recv]⟩
  · rw [finalRecv, ← marker]
    exact below
  · rw [finalEarly, ← marker]
    exact stillBacked
  · unfold TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes at *
    rw [finalRecv, finalRing, finalEarly, ← recv, ← buffer, ← early]
    exact octets

#print axioms advancing_ack_keeps_fin_after_inorder_text

/-- An established row with a backed FIN selects its advancing ACK from
the options actually read by the row arrival. In-order text that stops short
keeps the marker and its backing run in the selected row. -/
theorem arrive_row_advancing_ack_keeps_pending_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (key : Std.Array U8 32#usize)
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of net sourcePort destPort = ok ends)
    (run : arrive_row_with iR iM eR eM original key decoded sg bytes net
      sourcePort destPort ce now = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (remains : final.state = .Established ∨
      TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked =
        ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      afterAck.send.una = ack ∧ reply = .None ∧ final.state = .Established ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) ∧
      final.recv.fin = false ∧ final.recv_cold.early_fin = c.recv_cold.early_fin ∧
      final.recv.next.val < c.recv_cold.early_fin.val ∧
      (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
        held.2 = c.recv_cold.early_fin.val) ∧
      TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
      recvColdText final.recv_cold = recvColdText c.recv_cold ∧
      final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧ TextHostFrame c final ∧
      final.ack_owed = true ∧ final.owes = true ∧ ColdMaskSound final ∧
      final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes net sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  obtain ⟨sacks, sackLen, marked, afterAck, general, go, _, _, _, ceForward, ceBack⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backed liftAck advancing sent run
  obtain ⟨una, quiet, stillOpen, active, marker, below, held, octets, cold, pointer, reports, host,
    finalAck, finalOwes, finalMask, counted⟩ :=
    advancing_ack_keeps_fin_after_inorder_text
    lwB lwE env established general noRst stamp checks noSyn hasAck go liftAck advancing sent
    ring runs kept edge backed fresh lifted textLifted inOrder newText noFin noUrg fit remains
  exact ⟨sacks, sackLen, marked, afterAck, general, go, una, quiet, stillOpen, ceForward, ceBack,
    active, marker, below, held, octets, cold, pointer, reports, host, finalAck, finalOwes, finalMask, counted⟩

#print axioms arrive_row_advancing_ack_keeps_pending_fin

/-- An actual row arrival that advances SND.UNA and fills the gap to the
stored FIN returns CLOSE-WAIT with its ACK owed and its received octets
before the FIN available in the ring. -/
theorem arrive_row_advancing_ack_joins_retained_fin {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (key : Std.Array U8 32#usize)
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of net sourcePort destPort = ok ends)
    (run : arrive_row_with iR iM eR eM original key decoded sg bytes net
      sourcePort destPort ce now = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length)
    (reaches : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked =
        ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) ∧
      afterAck.send.una = ack ∧ reply = .None ∧ final.state = .CloseWait ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      final.early.len = 0#usize ∧ final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
      final.ack_owed = true ∧ final.owes = true ∧
      final.timers.retransmit = afterAck.timers.retransmit ∧ final.now = afterAck.now ∧ final.rtt = afterAck.rtt ∧
      ∃ beforeFin,
        TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition ∧
        final.recv_buffer = beforeFin.recv_buffer := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM original c key
    decoded sg bytes net sourcePort destPort ce now ends ready (Or.inr (Or.inl established))
    endpoints] at run
  have backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val := by
    obtain ⟨held, member, marker, _⟩ := reaches
    exact ⟨held, member, marker⟩
  obtain ⟨sacks, sackLen, marked, afterAck, general, go, _, _, _, ceForward, ceBack⟩ :=
    TcpLayerTopDataGeneralClassifyRun.arrive_open_options_advancing_ack_with_backed_fin
      lwB lwE env established backed liftAck advancing sent run
  obtain ⟨una, quiet, closed, consumed, next, cleared, edgeFrame, irs, ackOwed, owes, timer, clock, rtt,
    _, _, beforeFin, _, _, _, _, _, _, _, octets, sameRing⟩ := advancing_ack_joins_retained_fin
      lwB lwE env established general noRst stamp checks noSyn hasAck go liftAck advancing sent
      ring runs kept edge fresh lifted textLifted inOrder newText noFin fit reaches
  exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet, closed,
    consumed, next, cleared, edgeFrame, irs, ackOwed, owes, timer, clock, rtt, beforeFin, octets, sameRing⟩

#print axioms arrive_row_advancing_ack_joins_retained_fin

/-- The capped text and the backing run select whether an actual advancing
ACK completes the pending FIN or keeps it for a subsequent arrival. -/
theorem arrive_row_advancing_ack_backed_fin_cases {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (key : Std.Array U8 32#usize)
    {original c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ends : conn.Ends} {now : U64}
    {net : fictionet_proto_tcp.segment.Network} {sourcePort destPort : U16}
    {ce : Bool} {reply : arrive.Reply} {ack position textPosition : U64}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE c a p rs)
    (established : c.state = .Established)
    (ready : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM original now = ok c)
    (endpoints : ends_of net sourcePort destPort = ok ends)
    (arrival : arrive_row_with iR iM eR eM original key decoded sg bytes net
      sourcePort destPort ce now = ok (reply, final))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (stamp : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (liftAck : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (sent : ack.val ≤ c.send.max.val)
    (ring : RingWf lwB c.recv_buffer)
    (runs : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (backed : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val)
    (fresh : c.recv.fin = false)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (noFin : (sg.flags &&& arrive.FIN) = 0#u8) (noUrg : (sg.flags &&& arrive.URG) = 0#u8)
    (fit : sg.at.val + sg.text.val ≤ bytes.length) :
    ∃ sacks sackLen marked afterAck,
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sacks sackLen marked =
        ok (reply, final) ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c sg sacks sackLen = ok (.Go, afterAck) ∧
      (marked = true → ce = true) ∧ (ce = true → c.agreed.ecn = .On → marked = true) ∧
      afterAck.send.una = ack ∧ reply = .None ∧
      ((final.state = .Established ∧ final.recv.fin = false ∧
        final.recv_cold.early_fin = c.recv_cold.early_fin ∧ final.recv.next.val < c.recv_cold.early_fin.val ∧
        (∃ held ∈ boardOf (lwE.view final.early.rows) final.early.len,
          held.2 = c.recv_cold.early_fin.val) ∧
        TcpLayerTopCloseArriveTextSpec.PendingFinReceiveBytes iR iM eR eM lwB lwE c final sg bytes textPosition ∧
        recvColdText final.recv_cold = recvColdText c.recv_cold ∧
        final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧ TextHostFrame c final) ∨
       (final.state = .CloseWait ∧ final.recv.fin = true ∧
        final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ final.early.len = 0#usize ∧
        final.ack_owed = true ∧ final.owes = true ∧ final.timers.retransmit = afterAck.timers.retransmit ∧
        final.now = afterAck.now ∧ final.rtt = afterAck.rtt ∧
        ∃ beforeFin,
          TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes textPosition ∧
          final.recv_buffer = beforeFin.recv_buffer)) := by
  obtain ⟨run, member, endAt⟩ := backed
  let stop := c.recv.next.val + min
    (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
      (c.recv.edge.val - c.recv.next.val))
      ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    (c.recv_cold.early_fin.val - c.recv.next.val)
  by_cases reaches : run.1 ≤ stop
  · obtain ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      closed, consumed, next, cleared, _, _, ackOwed, owes, timer, clock, rtt, beforeFin, octets, ring⟩ :=
      arrive_row_advancing_ack_joins_retained_fin lwB lwE key env established ready endpoints
        arrival noRst stamp checks noSyn hasAck liftAck advancing sent ring runs kept edge fresh
        lifted textLifted inOrder newText noFin fit ⟨run, member, endAt, reaches⟩
    exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      Or.inr ⟨closed, consumed, next, cleared, ackOwed, owes, timer, clock, rtt, beforeFin, octets, ring⟩⟩
  · have gap : TcpLayerTopCloseArriveTextSpec.CappedTextBeforeFinRun iR iM eR eM lwB lwE c sg textPosition :=
      ⟨run, member, endAt, Nat.lt_of_not_ge reaches⟩
    obtain ⟨sacks, sackLen, marked, afterAck, general, go, una, quiet, stillOpen, ceForward,
      ceBack, fresh, marker, below, held, octets, cold, pointer, reports, host, _, _, _, _⟩ :=
      arrive_row_advancing_ack_keeps_pending_fin lwB lwE key
          env established ready endpoints arrival noRst stamp checks noSyn hasAck liftAck advancing sent
          ring runs kept edge ⟨run, member, endAt⟩ fresh lifted textLifted inOrder newText noFin noUrg fit (Or.inr gap)
    exact ⟨sacks, sackLen, marked, afterAck, general, go, ceForward, ceBack, una, quiet,
      Or.inl ⟨stillOpen, fresh, marker, below, held, octets, cold, pointer, reports, host⟩⟩

#print axioms arrive_row_advancing_ack_backed_fin_cases

end TcpLayerTopDataGeneralGoTextOpen
