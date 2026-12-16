import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedPlan
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinClientAckReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAckIngress

/-! The first close ACK on the same concrete released socket set. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem lift_fin_ack_of_one (base next : U64) (wire : U32)
    (bound : base.val < 2 ^ 62) (step : next.val = base.val + 1)
    (encoded : seq.wire next = ok wire) :
    seq.lift_seq base wire = ok next := by
  obtain ⟨value, run, read⟩ :=
    TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec base wire bound)
  rw [run]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [read]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  rw [TcpEffect.wire_val encoded, step]
  have distance : ((base.val + 1) % 4294967296 + 4294967296 - base.val % 4294967296) %
      4294967296 = 1 := by omega
  rw [distance]
  simp

/-- The peer's actual second poll ACK moved the original client to
FinWait2 on the released table. The host readback is the actual ingress. -/
structure LoopbackReleasedFirstAck
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    (released : LoopbackTcpEchoAcceptedRelease two server) where
  after : LoopbackTcpRow
  flows : Array (Array U32 4#usize) 256#usize
  state : after.incarnation.state = .FinWait2
  una : after.incarnation.send.una = two.first.sent.incarnation.send.max
  next : after.incarnation.send.next = two.first.sent.incarnation.send.max
  fin : after.incarnation.send.fin = two.first.sent.incarnation.send.fin
  fields : LoopbackFirstFinClientAckFields two.first.sent
  receiveSpace : 2 ^ 32 ≤ two.first.sent.incarnation.recv.next.val
  sendBound : two.first.sent.incarnation.send.max.val < seq.LIMIT.val
  readback : LoopbackFinWaitTwoAckReadback two.first.sent after
  ingress :
    let sockets := released.release.released
    let row : LoopbackTcpRow := { after with owes := true }
    let host : AppVecTcpHost := { sockets.tcp.host with
      rows := loopbackTcpRowsOf (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) row extra
      reports_owed := sockets.tcp.host.reports_owed || row.reports.pending
      flows }
    iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
      (vecUdpSocketsMemory .Off) two.second.ifcAfter loopbackZeroInstant
      ⟨[two.second.frame], none⟩ sockets =
      ok (true, two.second.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets sockets host)

/-- Derive both wire lifts from the actual peer rows. The ACK covers exactly
one sequence number, including when its 32-bit wire value wraps. -/
theorem LoopbackTcpEchoAcceptedRelease.takeFirstAck
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    (released : LoopbackTcpEchoAcceptedRelease two server) {spareEntry : Option sockets.TcpEntry}
    (fixture : LoopbackTcpReleasedFixturePlan released spareEntry)
    (portsNe : echo.receiver.incarnation.ends.remote_port ≠ echo.receiver.incarnation.ends.local_port)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen) :
    Nonempty (LoopbackReleasedFirstAck released) := by
  have sendBound := two.ready.recvBound
  rw [← echo.peerSendNext] at sendBound
  have recvBound := two.ready.sendBound
  rw [← echo.peerRecvNext] at recvBound
  have limit := seq.LIMIT_val
  have fields := echo.first_fin_client_ack_fields two.first (by omega) (by omega)
  have frame := two.first.sentReadback
  have recv : two.first.sent.incarnation.recv.next = echo.receiver.incarnation.recv.next := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.recv.next) frame.row
    exact kept
  have una : two.first.sent.incarnation.send.una = echo.receiver.incarnation.send.next :=
    frame.una.trans echo.receiverFields.drained.symm
  have sequence : seq.wire two.first.sent.incarnation.recv.next = ok two.second.sequence := by
    rw [recv, echo.peerRecvNext, ← two.ready.sendDrained, ← two.received.sendMax]
    exact two.second.seqWire
  have sequenceSpace : 2 ^ 32 ≤ two.first.sent.incarnation.recv.next.val := by
    rw [recv, echo.peerRecvNext]
    exact two.ready.sendSpace
  have seqHi : two.first.sent.incarnation.recv.next.val < 2 ^ 62 := recv ▸ recvBound
  obtain ⟨position, run, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec two.first.sent.incarnation.recv.next two.second.sequence seqHi)
  have same : position = two.first.sent.incarnation.recv.next :=
    UScalar.eq_of_val_eq (value.trans (TcpLayerTopDataGeneralPredicted.lifted_self _ _ sequenceSpace sequence))
  have seqLift := run.trans (congrArg ok same)
  have step : two.first.sent.incarnation.send.max.val = echo.receiver.incarnation.send.next.val + 1 :=
    frame.step
  have ackAt : two.first.sent.incarnation.send.max = two.receiver.incarnation.recv.next :=
    UScalar.eq_of_val_eq (step.trans (by rw [two.received.next, echo.peerSendNext]))
  have ackLift : seq.lift_seq two.first.sent.incarnation.send.una two.second.acknowledgment =
      ok two.first.sent.incarnation.send.max :=
    lift_fin_ack_of_one _ _ _ (by rw [una]; omega) (by rw [una]; exact step)
      ((congrArg seq.wire ackAt).trans two.second.ackWire)
  have serverEnds := two.readback.arrival.ends.trans echo.serverPeer
  have clientEnds : two.first.sent.incarnation.ends = {
      network := loopbackFinalAckNet
      local_port := echo.receiver.incarnation.ends.local_port
      remote_port := echo.receiver.incarnation.ends.remote_port } := by
    have preserved : two.first.sent.incarnation.ends = echo.receiver.incarnation.ends := by
      have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.ends) frame.row
      exact kept
    have network : echo.receiver.incarnation.ends.network = loopbackFinalAckNet :=
      echo.receiverFields.network
    rw [preserved]
    cases ends : echo.receiver.incarnation.ends with
    | mk net localPort remotePort =>
      rw [ends] at network
      exact congrArg (fun n => conn.Ends.mk n localPort remotePort) network
  have rows := congrArg (fun host : AppVecTcpHost => host.rows) released.release.host
  have clock : released.release.released.tcp.host.clock = 0#u64 := by
    rw [released.release.host]; exact two.second.clock
  have cookie : released.release.released.tcp.host.cookie_sent_at = none := by
    rw [released.release.host]
    exact two.second.cookie.trans (two.first.cookie.trans echo.finalCookie)
  have count : released.release.released.tcp.count ≠ 0#usize := by
    intro zero
    have positive := fixture.count
    rw [zero] at positive
    change 0 = _ at positive
    omega
  obtain ⟨after, flows, state, afterUna, next, fin, _, readback, ingress⟩ :=
    bare_ip_loopback_tcp_first_fin_ack_ingress_of_sockets_with_quiet two.second
      released.release.released (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver))
      echo.receiver.incarnation.ends.local_port echo.receiver.incarnation.ends.remote_port
      rows (congrArg conn.Ends.local_port serverEnds) (congrArg conn.Ends.local_port serverEnds)
      (congrArg conn.Ends.remote_port serverEnds) (congrArg conn.Ends.network serverEnds)
      (show two.first.sent.incarnation.state = .FinWait1 from frame.state) clientEnds portsNe listener fields.prediction fields.advancing fields.empty
      clock cookie count sequence seqLift ackLift
  exact ⟨⟨after, flows, state, afterUna, next, fin, fields, sequenceSpace,
    by rw [step]; exact sendBound, readback fields.quietInput, ingress⟩⟩

#print axioms LoopbackTcpEchoAcceptedRelease.takeFirstAck

end StackGlue.Poll
