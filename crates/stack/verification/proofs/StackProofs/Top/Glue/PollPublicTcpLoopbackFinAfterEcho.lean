import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinFieldsReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinSecondReached
import StackProofs.Lemmas.StandardMessages

/-! The actual client FIN and the server's public ACK after the complete echo. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The two public close polls share the socket set, interface and first FIN
frame produced by the actual fifth echo. -/
structure LoopbackTcpEchoFirstTwoClose
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {handle : sockets.TcpHandle} {out : Slice U8} {serverEnd : U64}
    (echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra handle out serverEnd) where
  first : LoopbackTcpFirstClosePoll echo.fourth.ifcAfter echo.fifth.socketsAfter
    handle echo.serverAcked (loopbackEchoClientDrained echo.receiver) extra
  ready : LoopbackFinReceiveReady echo.serverAcked
  peer : LoopbackFinPeerBeforeFields echo.serverAcked
  pastIss : echo.serverAcked.incarnation.send.iss < echo.serverAcked.incarnation.send.next
  serverRtoPositive : 0#u64 < TcpEffect.rtoMs echo.serverAcked
  receiver : LoopbackTcpRow
  received : LoopbackFinReceived echo.serverAcked receiver
  noReports : receiver.reports.pending = false
  readback : LoopbackFinOpenReadback echo.serverAcked receiver
  second : LoopbackTcpSecondClosePoll first.ifcAfter first.socketsAfter first.frame
    receiver first.sent extra

/-- Use the exact drained native server row to take the first FIN and
produce the real 8185-window ACK in the next public poll. -/
theorem LoopbackTcpEchoFourthFifth.firstTwoClose
    {ifc : ifaceOn! lm R0 MB0} {ss : AppVecSockets} {packet : Slice U8}
    {sent : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {handle : sockets.TcpHandle} {out : Slice U8} {serverPort clientPort : U16}
    {serverSeq serverEnd clientNext : U64}
    (echo : LoopbackTcpEchoFourthFifth ifc ss packet sent extra handle out serverEnd)
    (original : LoopbackEchoServerFinalAckFields sent serverPort clientPort serverSeq serverEnd clientNext)
    (frame : LoopbackEchoServerFinBeforeAck sent) :
    Nonempty (LoopbackTcpEchoFirstTwoClose echo) := by
  let row := echo.serverAcked
  have ack := echo.serverReadback
  have ready : LoopbackFinReceiveReady row := {
    state := ack.state.trans original.state
    recvFin := by rw [echo.serverRecv]; exact frame.recvFin
    recvEdge := by rw [echo.serverRecv, original.recvNextEq]; exact original.recvEdge
    recvSpace := by rw [echo.serverRecv]; exact frame.recvSpace
    recvBound := by rw [echo.serverRecv]; exact frame.recvBound
    synAcked := by
      rw [ack.iss, echo.serverUna, original.endVal]
      exact Nat.lt_of_lt_of_le original.issBelow (Nat.le_add_right _ _)
    sendSpace := by rw [echo.serverUna, ← original.sendMax]; exact frame.sendSpace
    sendBound := by rw [echo.serverUna, ← original.sendMax]; exact frame.sendBound
    sendDrained := echo.serverMax.trans echo.serverUna.symm
    sendWindow := ack.window
    sendShift := by rw [ack.agreed]; exact original.sendShift
    sendEmpty := echo.serverSentEmpty
    finSent := .of_none (ack.fin.trans original.sendFin)
    stamps := by rw [ack.agreed]; exact original.stampsOff
    ecn := by rw [ack.agreed]; exact frame.ecnOff
    idle := ack.idle.trans original.idle
    lastKeepAlive := ack.lastKeepAlive.trans original.keepAliveFar }
  have pastIss : row.incarnation.send.iss < row.incarnation.send.next := by
    change echo.serverAcked.incarnation.send.iss.val < echo.serverAcked.incarnation.send.next.val
    rw [ack.iss, echo.serverNext, original.endVal]
    exact Nat.lt_of_lt_of_le original.issBelow (Nat.le_add_right _ _)
  have peer : LoopbackFinPeerBeforeFields row := {
    past := Ne.symm (ne_of_lt pastIss)
    drained := echo.serverNext.trans echo.serverUna.symm
    fin := ack.fin.trans original.sendFin
    keepAlive := ack.keepAlive
    resend := ack.resend
    retry := ack.retry
    reset := ack.reset.trans frame.reset
    ackTimer := ack.ackTimer
    persistTimer := ack.persistTimer
    wake := echo.serverWake
    receiveShift := by rw [ack.agreed]; exact frame.receiveShift
    recvCap := by rw [echo.serverRecvBuffer]; exact original.recvBufCap
    recvLen := by rw [echo.serverRecvBuffer]; exact original.recvBufLen
    sendMss := by rw [ack.agreed]; exact frame.sendMss
    warm := ack.warm frame.coldTxClear
    network := congrArg conn.Ends.network (ack.ends.trans original.ends)
    checksum := by
      change TxChecksumAndMtuOk echo.serverAcked
      unfold TxChecksumAndMtuOk conn.Conn.ends conn.Conn.tx_base_sum conn.Conn.tx_max_len
      rw [ack.ends, original.ends, ack.txBaseSum, ack.txMaxLen]
      exact ⟨by simpa only [original.ends] using original.txBaseSum,
        by simpa only [original.ends] using original.txMaxLen⟩
    now := ack.now.trans original.now }
  obtain ⟨first⟩ := echo.firstClose
  obtain ⟨receiver, received, readback, ⟨second⟩⟩ :=
    bare_ip_loopback_tcp_second_close_poll_from_first first ready peer first.clock
      (first.cookie.trans echo.finalCookie) echo.receiverFields.network echo.serverPeer
      ((congrArg seq.wire echo.peerSendNext).symm.trans first.sequenceWire)
      ((congrArg seq.wire echo.peerRecvNext).symm.trans first.acknowledgmentWire)
      (by rw [first.count]; exact echo.finalCount)
      first.turn first.reports (by rw [ack.reports]; exact frame.reportsPending)
      first.now first.changed first.config (by rw [first.udp]; exact echo.finalUdpErr)
      (by rw [first.udp]; exact echo.finalUdpCount) echo.spareQuiet
  have rto := ack.rtoPositive frame.defaultRttConfig frame.initialRtoRange.1 frame.initialRtoRange.2
  have noReports : receiver.reports.pending = false := by
    rw [received.reports, ack.reports]
    exact frame.reportsPending
  exact ⟨⟨first, ready, peer, pastIss, rto, receiver, received, noReports, readback, second⟩⟩

#print axioms LoopbackTcpEchoFourthFifth.firstTwoClose

end StackGlue.Poll
