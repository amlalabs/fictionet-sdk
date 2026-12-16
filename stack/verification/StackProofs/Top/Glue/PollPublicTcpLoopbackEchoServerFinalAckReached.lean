import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoThirdPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckQuiet

/-! Reached server fields for taking the fourth echo frame's advancing ACK. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- Native established facts left by the server's SYN acknowledgment and
preserved through the actual echo receive, application calls and reply send. -/
structure LoopbackEchoServerFinalAckEstablished (row : LoopbackTcpRow) : Prop where
  issFloor : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  issBelow : row.incarnation.send.iss.val < row.incarnation.send.una.val
  timeWait : row.incarnation.timers.time_wait = seq.FAR
  idleTimer : row.incarnation.timers.idle = seq.FAR
  timerHold : row.incarnation.ecn.timer_hold = false
  cold : ColdMaskSound row
  emptyFlight : ∀ iss una maxBound textBound,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una maxBound textBound
  sackedLen : row.sacked.len = 0#usize
  recovery : row.incarnation.congestion.recovery = .None
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded

/-- Transport the handshake facts over the exact native receive, bare ACK,
consume and third public send. The real receive edge has 8186 bytes left
after the six-byte request; the send window remained 8192 before the later ACK. -/
theorem loopback_echo_third_sent_server_final_ack_fields
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {base client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {serverPort clientPort : U16} {serverSeq clientNext : U64}
    (quiet : LoopbackFinalAckServerQuiet base)
    (ordinary : LoopbackFinalAckServerTimers base serverPort clientPort)
    (native : LoopbackEchoServerFinalAckEstablished base)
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
    exact native.sackedLen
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
    sendWindow := before.sendWindow.trans ordinary.sendWindow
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
    timeWaitTimer := before.timeWait.trans native.timeWait
    idleTimer := before.idleTimer.trans native.idleTimer
    wakeLater := third.sentQuiet.1
    timerHold := before.timerHold.trans native.timerHold
    coldHot := ?_
    congNone := ?_
    cold := before.postColdSound native.cold
    sendRing := third.sentTxWf
    sentSegments := ?_
    sacked := ?_
    congestion := ?_
    rttConfig := ?_
    rtt := ?_ }
  · rw [before.sendIss]
    exact native.issFloor
  · rw [before.sendIss, ← sendSeq]
    exact native.issBelow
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
    exact native.recovery
  · unfold RowFlightWf
    rw [third.sentFlight]
    exact native.emptyFlight _ _ _ _
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [TcpLayerSackInv.boardOf, sackEmpty, TcpProtoSpec.SackRecovery.Apart]
  · unfold CongestionWf
    rw [before.congestion]
    exact native.congestion
  · rw [before.rttConfig]
    exact native.rttConfig
  · rw [before.rtt]
    exact native.rtt

#print axioms loopback_echo_third_sent_server_final_ack_fields

end StackGlue.Poll
