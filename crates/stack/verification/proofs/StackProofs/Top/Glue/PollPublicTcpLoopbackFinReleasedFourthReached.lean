import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedThirdReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinClientReverseReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseAckReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFourthPoll
import StackProofs.Lemmas.StandardMessages

/-! The server's reverse FIN reaches the original client on the released table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The actual FIN from the third public poll enters the client row left by
the earlier ACK. Its ACK covers exactly the client's one-byte FIN. -/
theorem LoopbackReleasedFirstAck.takeReverseFinWithAckFields
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {released : LoopbackTcpEchoAcceptedRelease two server} {spareEntry : Option sockets.TcpEntry}
    (ack : LoopbackReleasedFirstAck released) (fixture : LoopbackTcpReleasedFixturePlan released spareEntry)
    (third : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
      (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) { ack.after with owes := false } extra)
    (sentRead : LoopbackFinSentReadback (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) third.sent)
    (portsNe : echo.receiver.incarnation.ends.remote_port ≠ echo.receiver.incarnation.ends.local_port)
    (endBound : serverEnd.val + 1 < seq.LIMIT.val) :
    let clientRow : LoopbackTcpRow := { ack.after with owes := false }
    ∃ after, LoopbackReverseFinReceived clientRow after ∧ LoopbackReverseFinTimers clientRow after ∧
      after.incarnation.ends = ack.after.incarnation.ends ∧ LoopbackFinAckNativeFields after ∧
      let host := loopbackReverseFinHost third.socketsAfter.tcp.host third.sent clientRow after extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
        (vecUdpSocketsMemory .Off) third.ifcAfter loopbackZeroInstant ⟨[third.frame], none⟩ (tableClocked third.socketsAfter 0#u64) =
        ok (true, third.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets third.socketsAfter host) := by
  let clientRow : LoopbackTcpRow := { ack.after with owes := false }
  let serverRow := loopbackPureAckSentRow two.receiver
  have firstRecv : two.first.sent.incarnation.recv.next = echo.receiver.incarnation.recv.next := by
    have preserved := congrArg (fun r : LoopbackTcpRow => r.incarnation.recv.next) two.first.sentReadback.row
    exact preserved
  have firstEnds : two.first.sent.incarnation.ends = echo.receiver.incarnation.ends := by
    have preserved := congrArg (fun r : LoopbackTcpRow => r.incarnation.ends) two.first.sentReadback.row
    exact preserved
  have recvEnd : two.first.sent.incarnation.recv.next = serverEnd :=
    firstRecv.trans (echo.peerRecvNext.trans echo.serverUna)
  have ready := loopback_reverse_fin_receive_ready_after_client_ack ack.fields ack.readback ack.receiveSpace
    (by rw [recvEnd]; exact endBound) ack.sendBound
  have clock : clientRow.now = 0#u64 := by
    have preserved := congrArg (fun r : LoopbackTcpRow => r.now) two.first.sentReadback.row
    exact ack.readback.now.trans (preserved.trans echo.receiverFields.now)
  have cookie : third.socketsAfter.tcp.host.cookie_sent_at = none := by
    rw [third.cookie, released.release.host]
    exact two.second.cookie.trans (two.first.cookie.trans echo.finalCookie)
  have count : third.socketsAfter.tcp.count ≠ 0#usize := by
    intro zero
    have positive := fixture.count
    rw [← third.count, zero] at positive
    change 0 = _ at positive
    omega
  have serverEnds : serverRow.incarnation.ends = _ :=
    two.readback.arrival.ends.trans echo.serverPeer
  have clientEnds : clientRow.incarnation.ends =
      { network := loopbackFinalAckNet, local_port := serverRow.incarnation.ends.remote_port,
        remote_port := serverRow.incarnation.ends.local_port } := by
    change ack.after.incarnation.ends = _
    rw [ack.readback.ends, firstEnds, serverEnds]
    have network : echo.receiver.incarnation.ends.network = loopbackFinalAckNet := echo.receiverFields.network
    cases h : echo.receiver.incarnation.ends with
    | mk net localPort remotePort =>
      rw [h] at network
      exact congrArg (fun net => conn.Ends.mk net localPort remotePort) network
  have sentPort : third.sent.incarnation.ends.local_port = serverRow.incarnation.ends.local_port := by
    have preserved := congrArg (fun r : LoopbackTcpRow => r.incarnation.ends.local_port) sentRead.row
    exact preserved
  have sequenceAt : seq.wire clientRow.incarnation.recv.next = ok third.sequence := by
    change seq.wire ack.after.incarnation.recv.next = _
    rw [ack.readback.recv]
    have peer : two.first.sent.incarnation.recv.next = two.receiver.incarnation.send.next :=
      recvEnd.trans (two.received.sendNext.trans echo.serverNext).symm
    exact (congrArg seq.wire peer).trans third.seqWire
  have acknowledgmentAt : seq.wire clientRow.incarnation.send.una = ok third.acknowledgment := by
    have sentStep : two.first.sent.incarnation.send.max.val = echo.receiver.incarnation.send.next.val + 1 :=
      two.first.sentReadback.step
    have maxAt : two.first.sent.incarnation.send.max = two.receiver.incarnation.recv.next :=
      UScalar.eq_of_val_eq (sentStep.trans (by rw [two.received.next, echo.peerSendNext]))
    change seq.wire ack.after.incarnation.send.una = _
    rw [ack.una, maxAt]
    exact third.ackWire
  obtain ⟨after, received, timers, frame, fin, iss, ingress⟩ :=
    bare_ip_loopback_tcp_reverse_fin_ingress_of_sockets_with_frame third.ifcAfter third.socketsAfter third.frame
    third.datagram third.sequence third.acknowledgment serverRow third.sent clientRow extra third.quiet third.rows
    third.frameLength third.ipv4 third.ihl third.total third.tos third.mf third.offset third.protocol third.source
    third.destination third.payload ready _ (ack.fin.trans two.first.sentFin) third.clock clock ack.readback.quiet.wake
    cookie (congrArg conn.Ends.network serverEnds) clientEnds sentPort
    (by rw [serverEnds]; exact portsNe) sequenceAt acknowledgmentAt count
  have input := loopback_reverse_fin_ack_input_after_client_ack ack.fields ack.readback
  have fields := loopback_reverse_fin_time_wait_ack_fields ready input received timers frame fin iss
  exact ⟨after, received, timers, frame.ends, fields, ingress⟩

theorem LoopbackReleasedFirstAck.takeReverseFin
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {released : LoopbackTcpEchoAcceptedRelease two server} {spareEntry : Option sockets.TcpEntry}
    (ack : LoopbackReleasedFirstAck released) (fixture : LoopbackTcpReleasedFixturePlan released spareEntry)
    (third : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
      (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) { ack.after with owes := false } extra)
    (sentRead : LoopbackFinSentReadback (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) third.sent)
    (portsNe : echo.receiver.incarnation.ends.remote_port ≠ echo.receiver.incarnation.ends.local_port)
    (endBound : serverEnd.val + 1 < seq.LIMIT.val) :
    let clientRow : LoopbackTcpRow := { ack.after with owes := false }
    ∃ after, LoopbackReverseFinReceived clientRow after ∧ LoopbackReverseFinTimers clientRow after ∧
      let host := loopbackReverseFinHost third.socketsAfter.tcp.host third.sent clientRow after extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
        (vecUdpSocketsMemory .Off) third.ifcAfter loopbackZeroInstant ⟨[third.frame], none⟩ (tableClocked third.socketsAfter 0#u64) =
        ok (true, third.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets third.socketsAfter host) := by
  obtain ⟨after, received, timers, _, _, ingress⟩ :=
    ack.takeReverseFinWithAckFields fixture third sentRead portsNe endBound
  exact ⟨after, received, timers, ingress⟩

/-- The released server stays LastAck while the actual fourth poll emits
the original client's final ACK. The same Leaving entry survives finish. -/
theorem LoopbackReleasedFirstAck.fourthPoll
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {client : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    {echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra client out serverEnd}
    {two : LoopbackTcpEchoFirstTwoClose echo} {server : sockets.TcpHandle}
    {released : LoopbackTcpEchoAcceptedRelease two server} {spareEntry : Option sockets.TcpEntry}
    (ack : LoopbackReleasedFirstAck released) (fixture : LoopbackTcpReleasedFixturePlan released spareEntry)
    (third : LoopbackTcpThirdReleasedPoll two.second.ifcAfter released.release.released two.second.frame
      (loopbackServerReleasedRow (loopbackPureAckSentRow two.receiver)) { ack.after with owes := false } extra)
    (receiver : LoopbackTcpRow)
    (readback : LoopbackReverseFinReceived { ack.after with owes := false } receiver)
    (fields : LoopbackFinAckNativeFields receiver)
    (receive :
      let row : LoopbackTcpRow := { ack.after with owes := false }
      let host := loopbackReverseFinHost third.socketsAfter.tcp.host third.sent row receiver extra
      iface.ingress.InterfaceOf.receive_frames true false bareIpLoopbackDevice vecTcpSocketsMemory
        (vecUdpSocketsMemory .Off) third.ifcAfter loopbackZeroInstant ⟨[third.frame], none⟩ (tableClocked third.socketsAfter 0#u64) =
        ok (true, third.ifcAfter, ⟨[], none⟩, loopbackPeerFinReceivedSockets third.socketsAfter host)) :
    Nonempty (LoopbackTcpFourthClosePoll third.ifcAfter third.socketsAfter third.frame third.sent receiver extra) := by
  let row : LoopbackTcpRow := { ack.after with owes := false }
  have clock : row.now = 0#u64 := by
    have preserved := congrArg (fun r : LoopbackTcpRow => r.now) two.first.sentReadback.row
    exact ack.readback.now.trans (preserved.trans echo.receiverFields.now)
  have leaving : LoopbackFinStillLeaving third.socketsAfter extra := {
    serverEntry := loopbackServerLeavingEntry released.entry
    clientEntry := fixture.plan.clientEntry
    spareEntry
    shape := fixture.plan.spareShape.symm
    entries := (congrArg (·.val) third.entries).trans fixture.plan.entries
    serverLeaving := rfl
    clientNamed := by rw [fixture.plan.clientNamed]; intro impossible; cases impossible
    spareNamed := fixture.plan.spareLive }
  have udp : third.socketsAfter.udp = echo.fifth.socketsAfter.udp :=
    third.udp.trans (released.release.udp.trans (two.second.udp.trans two.first.udp))
  exact bare_ip_loopback_tcp_fourth_close_poll_of_sockets third.ifcAfter third.socketsAfter third.frame
    third.sent row extra third.quiet third.turn third.sentState third.sentWake third.sentOwes
    receiver readback.state readback.ack fields receive clock third.hostMicros third.owed third.deferred third.reports
    ack.readback.noReports ((congrArg conn.Reports.pending readback.reports).trans ack.readback.noReports) third.room (.inr ⟨leaving⟩)
    third.now third.changed third.config
    ((congrArg (fun u => u.udp.send_error) udp).trans echo.finalUdpErr)
    ((congrArg (fun u => u.count) udp).trans echo.finalUdpCount) third.udpQuiet echo.spareQuiet

#print axioms LoopbackReleasedFirstAck.takeReverseFinWithAckFields
#print axioms LoopbackReleasedFirstAck.takeReverseFin
#print axioms LoopbackReleasedFirstAck.fourthPoll

end StackGlue.Poll
