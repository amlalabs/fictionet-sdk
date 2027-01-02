import StackProofs.Top.Glue.PollPublicTcpLoopbackLift
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedThirdReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinNormalPull
import TcpLayer.Top.Wake.Far

/-! # Exact fourth-wire receipt and native close report pull -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

def loopbackLastAckReceivedHost (before : AppVecTcpHost) (closed receiver : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (flows : Array (Array U16 4#usize) 256#usize) : AppVecTcpHost :=
  { before with rows := loopbackTcpRowsOf closed (loopbackPureAckSentRow receiver) extra
                reports_owed := true
                flows }

structure LoopbackReleasedLastAckPull
    {ifc : ifaceOn! lm im} {ss : AppVecSockets} {packet : Slice U8}
    {server receiver : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (fourth : LoopbackTcpFourthClosePoll ifc ss packet server receiver extra) where
  closed : LoopbackTcpRow
  flows : Array (Array U16 4#usize) 256#usize
  state : closed.incarnation.state = .Closed
  finalFin : closed.incarnation.send.fin = .None
  reset : closed.reset = .None
  noOwes : closed.owes = false
  wake : 0#u64 < closed.incarnation.timers.wake
  generation : closed.generation = server.generation
  recvCapacity : LoopbackRing closed.recv_buffer
  sendCapacity : LoopbackRing closed.send_buffer
  early : LoopbackRuns closed.early
  report : LoopbackSoleNormalReport closed
  clientQuiet : (loopbackPureAckSentRow receiver).reports.pending = false ∧
    0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.wake
  udpErr : fourth.socketsAfter.udp.udp.send_error = none
  noUdp : NoUdpSocket fourth.socketsAfter.udp
  sequenceWire : seq.wire server.incarnation.recv.next = ok fourth.sequence
  sequenceLift : seq.lift_seq server.incarnation.recv.next fourth.sequence = ok server.incarnation.recv.next
  acknowledgmentLift : seq.lift_seq server.incarnation.send.una fourth.acknowledgment =
    ok server.incarnation.send.max
  receive :
    let host := loopbackLastAckReceivedHost fourth.socketsAfter.tcp.host closed receiver extra flows
    iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory
      udpSockMem fourth.ifcAfter loopbackZeroInstant ⟨[fourth.frame], none⟩ (tableClocked fourth.socketsAfter 0#u64) =
      ok (true, fourth.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets fourth.socketsAfter host)
  pull :
    let host := loopbackLastAckReceivedHost fourth.socketsAfter.tcp.host closed receiver extra flows
    let received := loopbackPeerFinReceivedSockets fourth.socketsAfter host
    iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpSockMem fourth.ifcAfter received =
      ok (true, fourth.ifcAfter,
        loopbackNormalReportPulledSockets received closed (loopbackPureAckSentRow receiver) extra)

/-- Consume the exact ACK emitted by the fourth actual close poll and pull the
resulting Normal report while retaining the same released socket table. -/
theorem LoopbackReleasedFirstAck.takeLastAckAndPull
    {ifc : ifaceOn! lm im} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {released : LoopbackTcpEchoAcceptedRelease two server} {spareEntry : Option sockets.TcpEntry}
    {serverPort clientPort : U16} {serverSeq clientNext : U64}
    (ack : LoopbackReleasedFirstAck released) (fixture : LoopbackTcpReleasedFixturePlan released spareEntry)
    (original : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext)
    (third : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
      (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) { ack.after with owes := false } extra)
    (sentRead : LoopbackFinSentReadback (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) third.sent)
    {receiver : LoopbackTcpRow}
    (received : LoopbackReverseFinReceived { ack.after with owes := false } receiver)
    (timers : LoopbackReverseFinTimers { ack.after with owes := false } receiver)
    (receiverEnds : receiver.incarnation.ends = ack.after.incarnation.ends)
    (fourth : LoopbackTcpFourthClosePoll third.ifcAfter third.socketsAfter third.frame third.sent receiver extra)
    (portsNe : echo.receiver.incarnation.ends.remote_port ≠ echo.receiver.incarnation.ends.local_port)
    (listener : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (spareReports : ∀ spare, extra = some spare → spare.reports.pending = false) :
    Nonempty (LoopbackReleasedLastAckPull fourth) := by
  let queued := loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)
  have ready := loopback_reverse_fin_ready_after_release fixture.plan.ready
  have last := third.final_ack_server_inputs ready (two.released_server_last_ack_before_fin_actual original) sentRead
  have firstRecv : two.first.sent.incarnation.recv.next = echo.receiver.incarnation.recv.next := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.recv.next) two.first.sentReadback.row
    exact kept
  have firstEnds : two.first.sent.incarnation.ends = echo.receiver.incarnation.ends := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.ends) two.first.sentReadback.row
    exact kept
  have ends := receiverEnds.trans (ack.readback.ends.trans firstEnds)
  have sameServerEnds : third.sent.incarnation.ends = queued.incarnation.ends := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.ends) sentRead.row
    exact kept
  have serverEnds := sameServerEnds.trans (two.readback.arrival.ends.trans echo.serverPeer)
  have clientSeq : receiver.incarnation.send.max = third.sent.incarnation.recv.next := by
    have sentStep : two.first.sent.incarnation.send.max.val = echo.receiver.incarnation.send.next.val + 1 :=
      two.first.sentReadback.step
    have maxAt : two.first.sent.incarnation.send.max = two.receiver.incarnation.recv.next :=
      UScalar.eq_of_val_eq (sentStep.trans (by rw [two.received.next, echo.peerSendNext]))
    exact received.sendMax.trans (ack.readback.sendMax.trans (maxAt.trans third.sentRecvNext.symm))
  have ackAt : receiver.incarnation.recv.next = third.sent.incarnation.send.max := by
    apply UScalar.eq_of_val_eq
    have recvAdvance : receiver.incarnation.recv.next.val = ack.after.incarnation.recv.next.val + 1 := received.next
    have sentStep : third.sent.incarnation.send.max.val = two.receiver.incarnation.send.next.val + 1 := sentRead.step
    rw [recvAdvance, ack.readback.recv, firstRecv, echo.peerRecvNext, echo.serverUna,
      sentStep, two.received.sendNext, echo.serverNext]
  have sequence := (congrArg seq.wire clientSeq.symm).trans fourth.seqWire
  have seqSpace : 2 ^ 32 ≤ third.sent.incarnation.recv.next.val := by
    have floor := two.ready.recvSpace
    rw [third.sentRecvNext]
    change 2 ^ 32 ≤ two.receiver.incarnation.recv.next.val
    rw [two.received.next]
    omega
  have limit := seq.LIMIT_val
  have seqBound : third.sent.incarnation.recv.next.val < 2 ^ 62 := by
    have bound := last.advancing.recvBound
    omega
  obtain ⟨pos, readSeq, posVal⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec third.sent.incarnation.recv.next fourth.sequence seqBound)
  have posEq : pos = third.sent.incarnation.recv.next := UScalar.eq_of_val_eq
    (posVal.trans (TcpLayerTopDataGeneralPredicted.lifted_self _ _ seqSpace sequence))
  have seqLift := readSeq.trans (congrArg ok posEq)
  have ackLift := loopback_lift_next third.sent.incarnation.send.una third.sent.incarnation.send.max
    fourth.acknowledgment (by
      have step := last.advancing.unitFlight
      have bound := last.advancing.maxBound
      omega)
    last.advancing.unitFlight ((congrArg seq.wire ackAt.symm).trans fourth.ackWire)
  have cookie : fourth.socketsAfter.tcp.host.cookie_sent_at = none := by
    rw [fourth.cookie, third.cookie, released.release.host]
    exact two.second.cookie.trans (two.first.cookie.trans echo.finalCookie)
  have count : fourth.socketsAfter.tcp.count ≠ 0#usize := by
    intro zero
    have live := fixture.count
    rw [← third.count, ← fourth.count, zero] at live
    change 0 = _ at live
    omega
  obtain ⟨closed, flows, closedState, fin, _, _, _, frame, native⟩ :=
    bare_ip_loopback_tcp_last_ack_ingress_with_row_frame fourth
      echo.receiver.incarnation.ends.remote_port echo.receiver.incarnation.ends.local_port
      (congrArg conn.Ends.local_port ends) (congrArg conn.Ends.remote_port ends)
      ((congrArg conn.Ends.network ends).trans echo.receiverFields.network)
      third.sentState serverEnds portsNe listener last.prediction last.advancing last.empty fourth.hostClock cookie count
      sequence seqLift ackLift
  have report := frame.soleNormalReport last.urgent last.icmp last.r1 last.abandoned
  have entries : fourth.socketsAfter.tcp.entries.val =
      loopbackEntriesList (loopbackServerLeavingEntry released.entry) fixture.plan.clientEntry spareEntry :=
    (congrArg (fun es => es.val) (fourth.entries.trans third.entries)).trans fixture.plan.entries
  have entryAt : fourth.socketsAfter.tcp.entries.val[0]? = some (loopbackServerLeavingEntry released.entry) := by
    rw [entries]
    cases spareEntry <;> rfl
  have clientReports : (loopbackPureAckSentRow receiver).reports.pending = false :=
    (congrArg conn.Reports.pending received.reports).trans ack.readback.noReports
  have clientWake : 0#u64 < (loopbackPureAckSentRow receiver).incarnation.timers.wake := by
    change (0#u64 : U64).val < receiver.incarnation.timers.wake.val
    rw [timers.wake, timers.deadline]
    change 0 < min (ack.after.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val
    have duration : 0 < 2 * TcpProtoSpec.mslMs := by decide
    have far : 0 < seq.FAR.val := by rw [TcpLayerTop.far_eq]; decide
    exact Nat.lt_min.mpr ⟨by omega, far⟩
  have udpEq := fourth.udp.trans (third.udp.trans (released.release.udp.trans (two.second.udp.trans two.first.udp)))
  have udpErr := (congrArg (fun u => u.udp.send_error) udpEq).trans echo.finalUdpErr
  have noUdp := (congrArg NoUdpSocket udpEq).mpr echo.finalNoUdp
  have pulled := bare_ip_loopback_tcp_last_ack_pull fourth closed flows (loopbackServerLeavingEntry released.entry)
    entryAt fourth.hostClock report clientReports spareReports udpErr noUdp native
  have reset := frame.reset.trans last.reset
  have noOwes : closed.owes = false := by rw [frame.owes, last.reset]; rfl
  have wake : 0#u64 < closed.incarnation.timers.wake := by
    rw [frame.timers, conn.Timers.NONE_eq]
    change 0 < seq.FAR.val
    rw [TcpLayerTop.far_eq]
    decide
  have sentRecv : third.sent.recv_buffer = echo.serverAcked.recv_buffer := by
    rw [sentRead.row]; exact two.received.recvRing.trans rfl
  have sentSend : third.sent.send_buffer = echo.serverAcked.send_buffer := by
    rw [sentRead.row]; exact two.received.sendRing.trans rfl
  exact ⟨{
    closed, flows, state := closedState
    recvCapacity := by rw [frame.recvRing, sentRecv, echo.serverRecvBuffer]; exact original.recvBufCap
    sendCapacity := frame.sendCapacity (sentSend ▸ echo.serverReadback.sendCapacity original.sendCapacity)
    early := by
      rw [frame.early, sentRead.row]
      exact ⟨two.readback.arrival.early, by
        change two.receiver.early.rows.val.length = 8
        rw [two.readback.arrival.runs, echo.serverReadback.early]
        exact original.early.stored⟩
    finalFin := fin, reset, noOwes, wake
    generation := frame.generation, report, clientQuiet := ⟨clientReports, clientWake⟩
    udpErr, noUdp, sequenceWire := sequence, sequenceLift := seqLift, acknowledgmentLift := ackLift
    receive := native, pull := pulled.2.1 }⟩

#print axioms LoopbackReleasedFirstAck.takeLastAckAndPull

end StackGlue.Poll
