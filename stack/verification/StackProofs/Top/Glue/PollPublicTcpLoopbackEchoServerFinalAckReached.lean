import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoThirdPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerReceive
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Three

/-! Reached server fields for taking the fourth echo frame's advancing ACK. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- Transport the handshake facts over the exact native receive, bare ACK,
consume and third public send. The real receive edge has 8186 bytes left
after the six-byte request; the send window remained 8192 before the later ACK. -/
theorem loopback_echo_third_sent_server_final_ack_fields
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {base client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientNext : U64}
    (quiet : LoopbackFinalAckServerQuiet base)
    (ordinary : LoopbackFinalAckServerTimers base serverPort clientPort)
    (sendSeq : base.incarnation.send.una = serverSeq)
    (sendBound : serverSeq.val + 6 ≤ seq.LIMIT.val)
    (recvBound : clientNext.val < 2 ^ 61)
    (advanced : clientNext.val = base.incarnation.recv.next.val + 6)
    (rx : ring.Ring (alloc.vec.Vec U8)) (capacity : rx.storage.val.length = 8192)
    (line : U64 × U64)
    (third : LoopbackTcpEchoThirdPoll ifc ss packet host
      (loopbackEchoClearedReceive
        (loopbackPureAckSentRow (loopbackEchoReceivedRow
          { base with settings.ack_delay_ms := 0#u64 } rx clientNext line)))
      client extra serverPort clientPort serverSeq clientNext) :
    LoopbackEchoServerFinalAckFields third.sent serverPort clientPort serverSeq third.endSeq clientNext := by
  have before := third.sentPreserved
  have received := before.receiveRing
  have sackEmpty : third.sent.sacked.len = 0#usize := by
    rw [before.sacked]
    exact ordinary.reply.sackedLen
  refine {
    state := third.sentState
    now := before.now.trans quiet.now
    ends := before.ends.trans ordinary.ends
    idle := before.idle.trans ordinary.idle
    keepAliveFar := before.lastKeepAlive.trans ordinary.lastKeepAliveFar
    issCycle := ?_
    issBelow := ?_
    sendUna := third.sentUna
    sendNext := third.sentNext
    sendMax := third.sentMax
    endVal := third.endPosition
    endLimit := by rw [third.endPosition]; exact sendBound
    sendFin := before.sendFin.trans ordinary.sendFin
    sendWindow := LoopbackSendOpen.kept
      (before := (loopbackEchoReceivedRow { base with settings.ack_delay_ms := 0#u64 } rx clientNext line).incarnation.send)
      ⟨ordinary.sendWindow.1, loopback_received_row_open_first ordinary.sendWindow.2⟩
      (third.sentUna.trans sendSeq.symm) before.sendWindow
    recvNextEq := before.receiveNext
    recvEdge := ?_
    recvBelowShift := recvBound
    sendShift := ?_
    stampsOff := ?_
    ackDelayZero := ?_
    txBaseSum := ?_
    txMaxLen := ?_
    recvBufStart := ?_
    recvBufLen := ?_
    recvBufCap := ?_
    earlyLen := ?_
    sendBufLen := third.sentTxLen
    ackOwed := third.sentAckOwed
    resend := before.resend.trans ordinary.ordinary.resend
    keepAliveOwed := before.keepAliveOwed.trans ordinary.ordinary.keepAlive
    owes := third.sentQuiet.2
    noPathRetry := ?_
    ackTimer := third.sentAckTimer
    persistTimer := third.sentPersist
    timeWaitTimer := before.timeWait.trans ordinary.reply.timeWait
    idleTimer := before.idleTimer.trans ordinary.reply.idleTimer
    wakeLater := third.sentQuiet.1
    timerHold := before.timerHold.trans ordinary.reply.noTimerHold
    coldHot := ?_
    congNone := ?_
    cold := before.postColdSound ordinary.reply.coldSound
    sendRing := third.sentTxWf
    sentSegments := ?_
    sacked := ?_
    congestion := ?_
    rttConfig := ?_
    rtt := ?_
    emptyFlight := by rw [third.sentFlight]; exact ordinary.reply.emptyFlight
    noFar := before.twAtFar.trans quiet.twAtFar
    reports := before.reports.trans ordinary.reports }
  · rw [before.sendIss]
    exact ordinary.reply.issFloor
  · rw [before.sendIss, ← sendSeq]
    exact ordinary.reply.issBelow
  · rw [before.receiveEdge]
    change base.incarnation.recv.edge.val = _
    have edge := ordinary.recvEdge
    omega
  · rw [before.agreed]
    exact ordinary.sendShift
  · rw [before.agreed]
    exact ordinary.stamps
  · rw [before.settings]
    rfl
  · rw [before.ends, before.txBase]
    obtain ⟨pc, pseudo, sum⟩ := ordinary.txBaseSum
    refine ⟨pc, pseudo, ?_⟩
    rwa [ordinary.ends] at sum
  · rw [before.ends, before.txMax]
    exact ordinary.txMaxLen
  · rw [received]
    rfl
  · rw [received]
    rfl
  · rw [received]
    exact capacity
  · rw [before.early]
    exact ordinary.earlyLen
  · rw [third.sentFlight]
    exact ordinary.ordinary.retryEnd
  · apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_or, before.coldMask, conn.COLD_RX_val, conn.COLD_LIMITED_val]
    change base.incarnation.cold_mask.val &&& 18 = 0
    have allHot := ordinary.hotMask
    have projection :
        base.incarnation.cold_mask.val &&& 19 &&& 18 = base.incarnation.cold_mask.val &&& 18 := by
      rw [Nat.and_assoc, show (19 : Nat) &&& 18 = 18 by decide]
    rw [← projection, allHot, Nat.zero_and]
  · rw [before.congestion]
    exact ordinary.reply.recovery
  · unfold RowFlightWf
    rw [third.sentFlight]
    exact ordinary.reply.emptyFlight _ _ _ _
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [TcpLayerSackInv.boardOf, sackEmpty, TcpProtoSpec.SackRecovery.Apart]
  · unfold CongestionWf
    rw [before.congestion]
    exact ordinary.reply.congestionWf
  · rw [before.rttConfig]
    exact ordinary.reply.rttConfig
  · rw [before.rtt]
    exact ordinary.reply.rttBounded

private theorem server_final_ack_from_third
    {firstIfc thirdIfc : iface.InterfaceOf 7172#usize 6000#usize}
    {firstSockets thirdSockets : AppVecSockets} {clientHandle : sockets.TcpHandle} {packet : Slice U8}
    {host : AppVecTcpHost} {base client clientAcked : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} {serverPort clientPort : U16}
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (quiet : LoopbackFinalAckServerQuiet base)
    (ordinary : LoopbackFinalAckServerTimers base serverPort clientPort)
    (sendSeq : base.incarnation.send.una = pre.srvNext64)
    (recvSeq : base.incarnation.recv.next = pre.cliNext64)
    (first : LoopbackTcpEchoFirstPoll firstIfc firstSockets clientHandle
      { base with settings.ack_delay_ms := 0#u64 } client extra
      clientPort serverPort pre.cliNext64 pre.srvNext64)
    (received : LoopbackTcpEchoServerReceive first)
    (third : LoopbackTcpEchoThirdPoll thirdIfc thirdSockets packet host
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow
        { base with settings.ack_delay_ms := 0#u64 } received.rx received.next received.line)))
      clientAcked extra serverPort clientPort pre.srvNext64 received.next) :
    LoopbackEchoServerFinalAckFields third.sent serverPort clientPort pre.srvNext64
      third.endSeq received.next := by
  have sendBound : pre.srvNext64.val + 6 ≤ seq.LIMIT.val := by
    have bound := loopback_final_ack_server_next_le pre
    rw [seq.LIMIT_val]
    omega
  have recvBound : received.next.val < 2 ^ 61 := by
    have bound := loopback_final_ack_client_next_le pre
    have advanced := received.advance
    omega
  have advanced : received.next.val = base.incarnation.recv.next.val + 6 := by
    rw [recvSeq]
    exact received.advance
  have capacity := received.capacity
  have storage := (bufLaw vecTcpStorageLaws).as_ref received.rx.storage
  change ok received.rx.storage.slice = ok ((bufLaw vecTcpStorageLaws).view received.rx.storage) at storage
  rw [← Result.ok_injective storage] at capacity
  exact loopback_echo_third_sent_server_final_ack_fields quiet ordinary sendSeq sendBound recvBound
    advanced received.rx capacity received.line third

/-- The exact later ACK input on the original two-slot arena. -/
theorem bare_ip_loopback_third_echo_server_final_ack_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    {p3 : BareIpLoopbackPoll3AckOutcome p2}
    (p4 : BareIpLoopbackTcpEstablishedOutcome p3)
    {firstIfc thirdIfc : iface.InterfaceOf 7172#usize 6000#usize}
    {firstSockets thirdSockets : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {client clientAcked : LoopbackTcpRow}
    (first : LoopbackTcpEchoFirstPoll firstIfc firstSockets f.client
      { p4.server with settings.ack_delay_ms := 0#u64 } client none
      clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64)
    (received : LoopbackTcpEchoServerReceive first)
    (third : LoopbackTcpEchoThirdPoll thirdIfc thirdSockets packet host
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow
        { p4.server with settings.ack_delay_ms := 0#u64 } received.rx received.next received.line)))
      clientAcked none serverPort clientPort p2.synAckTx.srvNext64 received.next) :
    LoopbackEchoServerFinalAckFields third.sent serverPort clientPort p2.synAckTx.srvNext64
      third.endSeq received.next :=
  server_final_ack_from_third p2.finalAckPredecessor p4.serverQuiet p4.serverTimers
    p4.serverSendUna p4.serverRecvNext first received third

/-- The same exact later ACK input with the native rearmed listener
retained in the third physical slot. -/
theorem bare_ip_loopback_three_third_echo_server_final_ack_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    {p2 : BareIpLoopbackThreePoll2Outcome p1}
    {p3 : BareIpLoopbackThreePoll3Outcome p2}
    (p4 : BareIpLoopbackThreeTcpEstablishedOutcome p3)
    (timers : LoopbackFinalAckServerTimers p4.server serverPort clientPort)
    {firstIfc thirdIfc : iface.InterfaceOf 7172#usize 6000#usize}
    {firstSockets thirdSockets : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {client clientAcked spare : LoopbackTcpRow}
    (first : LoopbackTcpEchoFirstPoll firstIfc firstSockets f.client
      { p4.server with settings.ack_delay_ms := 0#u64 } client (some spare)
      clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64)
    (received : LoopbackTcpEchoServerReceive first)
    (third : LoopbackTcpEchoThirdPoll thirdIfc thirdSockets packet host
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow
        { p4.server with settings.ack_delay_ms := 0#u64 } received.rx received.next received.line)))
      clientAcked (some spare) serverPort clientPort p2.synAckTx.srvNext64 received.next) :
    LoopbackEchoServerFinalAckFields third.sent serverPort clientPort p2.synAckTx.srvNext64
      third.endSeq received.next :=
  server_final_ack_from_third p2.finalAckPredecessor p4.serverQuiet timers
    p4.serverSendUna p4.serverRecvNext first received third

#print axioms loopback_echo_third_sent_server_final_ack_fields
#print axioms bare_ip_loopback_third_echo_server_final_ack_fields
#print axioms bare_ip_loopback_three_third_echo_server_final_ack_fields

end StackGlue.Poll
