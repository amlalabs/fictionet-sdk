import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFirstPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll3Ack
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll3Three

/-! The native handshake and first public data send supply the row used by
the client's advancing ACK. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same row that the first public data poll leaves in slot 1 has the
native sequence, storage, timer and congestion state read by the incoming
advancing ACK. The prior pure ACK's field record comes from the handshake. -/
theorem loopback_echo_first_sent_client_ack_fields
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server quiet : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {cliIss cliNext srvIss srvNext srvEdge : U64}
    (opened : LoopbackClientQuietEstabFields quiet serverPort clientPort
      cliIss cliNext srvIss srvNext srvEdge)
    (hot : quiet.incarnation.cold_mask.val &&& 18 = 0)
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server
      { quiet with settings.ack_delay_ms := 0#u64 } extra
      clientPort serverPort cliNext srvNext) :
    LoopbackEchoClientAckRowFields first.sent clientPort serverPort cliNext first.endSeq srvNext := by
  have fields := first.sentPreserved
  have received := fields.receiveRing
  have sackEmpty : first.sent.sacked.len = 0#usize := by
    rw [fields.sacked]
    exact opened.sackedLen
  have timers := opened.timers
  refine {
    state := first.sentState
    now := fields.now.trans opened.now
    ends := fields.ends.trans opened.ends
    idle := fields.idle.trans opened.idle
    keepAliveFar := fields.lastKeepAlive.trans opened.keepAliveFar
    issCycle := ?_
    issBelow := ?_
    sendUna := first.sentUna
    sendNext := first.sentNext
    sendMax := first.sentMax
    endVal := first.sentEnd
    endLimit := by rw [first.sentEnd]; exact opened.sendAckBound
    sendFin := fields.sendFin.trans opened.sendFin
    sendWindow := LoopbackSendOpen.kept opened.sendWindow (first.sentUna.trans opened.sendUna.symm) fields.sendWindow
    recvNextEq := fields.receiveNext.trans opened.recvNext
    recvEdge := ?_
    recvBelowShift := opened.recvBound
    sendShift := ?_
    stampsOff := ?_
    ackDelayZero := ?_
    txBaseSum := ?_
    txMaxLen := ?_
    recvBufStart := ?_
    recvBufLen := ?_
    recvBufCap := ?_
    earlyLen := ?_
    sendBufLen := first.sentTxLen
    ackOwed := first.sentAckOwed
    resend := fields.resend.trans opened.resend
    keepAliveOwed := fields.keepAliveOwed.trans opened.keepAliveOwed
    owes := first.sentQuiet.2
    noPathRetry := ?_
    ackTimer := first.sentAckTimer
    persistTimer := first.sentPersist
    timeWaitTimer := ?_
    idleTimer := ?_
    wakeLater := first.sentQuiet.1
    timerHold := fields.timerHold.trans opened.noTimerHold
    coldHot := ?_
    congNone := ?_
    cold := fields.postColdSound opened.coldSound
    sendRing := first.sentTxWf
    flight := ?_
    sacked := ?_
    congestion := ?_
    rttConfig := ?_
    rtt := ?_ }
  · rw [fields.sendIss]
    change seq.CYCLE.val ≤ quiet.incarnation.send.iss.val
    rw [opened.sendIss]
    exact opened.issFloor
  · rw [fields.sendIss]
    change quiet.incarnation.send.iss.val < cliNext.val
    rw [opened.sendIss]
    exact opened.issBelow
  · rw [fields.receiveEdge]
    change quiet.incarnation.recv.edge.val = _
    rw [opened.recvEdge]
    exact opened.recvEdgeValue
  · rw [fields.agreed]
    exact opened.sendShift
  · rw [fields.agreed]
    exact opened.stamps
  · rw [fields.settings]
  · rw [fields.ends, fields.txBase, opened.ends]
    exact opened.txBaseSum
  · rw [fields.ends, fields.txMax, opened.ends, opened.txMaxLen]
    rfl
  · rw [received]
    exact opened.recvBufOrigin
  · rw [received]
    exact opened.recvBufLen
  · rw [received]
    change quiet.recv_buffer.storage.val.length = _
    rw [opened.recvBufStorage]
    exact loopback_tcp_buf_len
  · rw [fields.early]
    exact opened.earlyLen
  · rw [first.sentFlight]
    exact opened.retryEnd
  · rw [fields.timeWait]
    change quiet.incarnation.timers.time_wait = _
    rw [timers]
    unfold conn.Timers.NONE
    rfl
  · rw [fields.idleTimer]
    change quiet.incarnation.timers.idle = _
    rw [timers]
    unfold conn.Timers.NONE
    rfl
  · apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_or, fields.coldMask, conn.COLD_RX_val, conn.COLD_LIMITED_val]
    exact hot
  · rw [fields.congestion]
    exact opened.congestionRecovery
  · unfold RowFlightWf
    rw [first.sentFlight]
    exact opened.emptyFlight _ _ _ _
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [TcpLayerSackInv.boardOf, sackEmpty, TcpProtoSpec.SackRecovery.Apart]
  · unfold CongestionWf
    rw [fields.congestion]
    exact opened.congestionWf
  · rw [fields.rttConfig]
    exact opened.rttConfig
  · rw [fields.rtt]
    exact opened.rttBounded

/-- Two physical slots. The actual third handshake poll supplies the row
whose ACK delay is set to zero before the first public data poll. -/
theorem bare_ip_loopback_first_echo_client_ack_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    (p3 : BareIpLoopbackPoll3AckOutcome p2)
    {ss : AppVecSockets} {server : LoopbackTcpRow}
    (first : LoopbackTcpEchoFirstPoll p3.iface3 ss f.client server
      { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 } none
      clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64) :
    LoopbackEchoClientAckRowFields first.sent clientPort serverPort
      p2.cliNext64 first.endSeq p2.synAckTx.srvNext64 := by
  have nextEq : p1.synTx.next64 = p2.cliNext64 := by
    apply UScalar.eq_of_val_eq
    rw [p1.synTx.nextVal, p1.synTx.issVal, p2.cliNextVal, p2.cliIssVal]
  have quiet := p3.ackTx.clientFields
  rw [nextEq] at quiet
  exact loopback_echo_first_sent_client_ack_fields quiet
    (by rw [p3.ackTx.clientMask]; exact p3.clientAckMask) first

/-- Three physical slots. The same native client row proof applies with the
reached rearmed listener in the spare slot. -/
theorem bare_ip_loopback_three_first_echo_client_ack_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    {p2 : BareIpLoopbackThreePoll2Outcome p1}
    (p3 : BareIpLoopbackThreePoll3Outcome p2)
    {ss : AppVecSockets} {server spare : LoopbackTcpRow}
    (first : LoopbackTcpEchoFirstPoll p3.iface3 ss f.client server
      { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 } (some spare)
      clientPort serverPort p1.synTx.next64 p2.synAckTx.srvNext64) :
    LoopbackEchoClientAckRowFields first.sent clientPort serverPort
      p1.synTx.next64 first.endSeq p2.synAckTx.srvNext64 :=
  loopback_echo_first_sent_client_ack_fields p3.ackTx.clientFields
    (by rw [p3.ackTx.clientMask]; exact p3.clientAckMask) first

/-- The first data send's actual retransmit deadline is finite. The other
reply prerequisites come from the same native handshake row and sent frame. -/
theorem loopback_echo_first_sent_client_reply_before_ack
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server quiet : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {cliIss cliNext srvIss srvNext srvEdge sentSeq : U64}
    (opened : LoopbackClientQuietEstabFields quiet serverPort clientPort
      cliIss cliNext srvIss srvNext srvEdge)
    (firstData : sentSeq.val = cliIss.val + 1)
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server
      { quiet with settings.ack_delay_ms := 0#u64 } extra
      clientPort serverPort sentSeq srvNext) :
    LoopbackEchoClientReplyBeforeAck first.sent := by
  have kept := first.sentPreserved
  refine {
    retransmitActive := ?_
    coldTxClear := kept.coldMask ▸ opened.coldTxClear
    receiveShift := ?_
    sendMss := ?_
    reset := kept.reset.trans opened.reset
    owned := kept.orphaned.trans opened.owned
    noReports := by rw [kept.reports]; exact opened.reportsPending
    rttConfig := by rw [kept.rttConfig]; exact opened.rttConfigDefault
    rtoFloor := by rw [kept.rtt]; exact opened.rtoFloor
    rtoCap := by rw [kept.rtt]; exact opened.rtoCap
    recvFin := kept.receiveFin.trans opened.recvFin
    agreedEcn := by rw [kept.agreed]; exact opened.agreedEcn
    twAtFar := kept.twAtFar.trans opened.twAtFar
    emptyFlight := by rw [first.sentFlight]; exact opened.emptyFlight
    first := by
      rw [kept.sendIss]
      change _ ≤ quiet.incarnation.send.iss.val + 1
      rw [first.sentUna, opened.sendIss, firstData]
    generation := kept.rowGeneration.trans opened.generation
    cwndFloor := by
      rw [kept.congestion]
      change 1460 ≤ quiet.incarnation.congestion.cwnd.val
      rw [opened.cwnd]
      decide
    cwndCap := by
      rw [kept.congestion]
      change quiet.incarnation.congestion.cwnd.val ≤ _
      rw [opened.cwnd]
      decide
    sendCapacity := first.sentTxCapacity }
  · rw [first.sentRetransmit]
    change (if quiet.incarnation.ecn.timer_hold then seq.FAR else TcpEffect.rtoMs quiet) ≠ seq.FAR
    rw [opened.noTimerHold]
    intro equal
    have value := congrArg UScalar.val equal
    change (TcpEffect.rtoMs quiet).val = seq.FAR.val at value
    rw [TcpEffect.rtoMs_val, seq.FAR_val] at value
    have cap := opened.rtoCap
    have minCap := Nat.min_le_left quiet.incarnation.rtt.rto.val seq.FAR.val
    rw [seq.FAR_val] at minCap
    omega
  · rw [kept.agreed]
    exact opened.receiveShift
  · rw [kept.agreed]
    exact opened.sendMss

#print axioms loopback_echo_first_sent_client_reply_before_ack
#print axioms loopback_echo_first_sent_client_ack_fields
#print axioms bare_ip_loopback_first_echo_client_ack_fields
#print axioms bare_ip_loopback_three_first_echo_client_ack_fields

end StackGlue.Poll
