import TcpLayer.Effect.Conn.RtoMs
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceiveFields
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Client row fields read by the native advancing ACK

The fields of the reached client row, after its six-byte send, that the native
header-predicted pure-ACK branch of `Tcp::take_predicted`
(crates/layers/tcp/src/lib.rs 1287-1325) and `Conn::advance_una` read when the
server's pure ACK acknowledges the six octets. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reached client row, with `sendSeq` acknowledged and the six octets
`[sendSeq, endSeq)` in flight, as the native pure-ACK branch reads it. -/
structure LoopbackEchoClientAckRowFields (row : LoopbackTcpRow)
    (localPort remotePort : U16) (sendSeq endSeq recvNext : U64) : Prop where
  state : row.incarnation.state = .Established
  now : row.now = 0#u64
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := localPort, remote_port := remotePort }
  idle : row.incarnation.idle = .Off
  keepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  issCycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  issBelow : row.incarnation.send.iss.val < sendSeq.val
  sendUna : row.incarnation.send.una = sendSeq
  sendNext : row.incarnation.send.next = endSeq
  sendMax : row.incarnation.send.max = endSeq
  endVal : endSeq.val = sendSeq.val + 6
  endLimit : endSeq.val ≤ seq.LIMIT.val
  sendFin : row.incarnation.send.fin = .None
  sendWindow : row.incarnation.send.window = 8192#u64 ∧ LoopbackSendOpen row.incarnation.send
  recvNextEq : row.incarnation.recv.next = recvNext
  recvEdge : row.incarnation.recv.edge.val = recvNext.val + 8192
  recvBelowShift : recvNext.val < 2 ^ 61
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  stampsOff : row.incarnation.agreed.stamps = .Off
  ackDelayZero : row.settings.ack_delay_ms = 0#u64
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + localPort.val + remotePort.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
    ok row.incarnation.tx_max_len
  recvBufStart : row.recv_buffer.start = 0#usize
  recvBufLen : row.recv_buffer.len = 0#usize
  recvBufCap : row.recv_buffer.storage.val.length = 8192
  earlyLen : row.early.len = 0#usize
  sendBufLen : row.send_buffer.len = 6#usize
  ackOwed : row.incarnation.ack_owed = false
  resend : row.incarnation.resend = .No
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  owes : row.owes = false
  noPathRetry : row.flight.retry_end = 0#u64
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  timeWaitTimer : row.incarnation.timers.time_wait = seq.FAR
  idleTimer : row.incarnation.timers.idle = seq.FAR
  wakeLater : 0#u64 < row.incarnation.timers.wake
  timerHold : row.incarnation.ecn.timer_hold = false
  coldHot : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8
  congNone : row.incarnation.congestion.recovery = .None
  cold : ColdMaskSound row
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  flight : RowFlightWf (runsLaw vecTcpStorageLaws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked
    (row.incarnation.send.una.val + 1) row.incarnation.send.max.val
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded

/-- Facts on the actually sent client row needed for its later pure reply ACK. -/
structure LoopbackEchoClientReplyBeforeAck (row : LoopbackTcpRow) : Prop where
  retransmitActive : row.incarnation.timers.retransmit ≠ seq.FAR
  coldTxClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  reset : row.reset = .None
  owned : row.orphaned = false
  noReports : row.reports.pending = false
  rttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rtoFloor : 1000 ≤ row.incarnation.rtt.rto.val
  rtoCap : row.incarnation.rtt.rto.val ≤ 60000
  recvFin : row.incarnation.recv.fin = false
  agreedEcn : row.incarnation.agreed.ecn = .Off
  twAtFar : row.incarnation.tw_at_far = false
  emptyFlight : ∀ iss una top text,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una top text
  generation : row.generation = 2#u64
  first : row.incarnation.send.una.val ≤ row.incarnation.send.iss.val + 1
  cwndFloor : 1460 ≤ row.incarnation.congestion.cwnd.val
  cwndCap : row.incarnation.congestion.cwnd.val ≤ 1073725440
  sendCapacity : ((bufLaw vecTcpStorageLaws).view row.send_buffer.storage).length = 8192

/-- What the client's next six octets read of the row once its first six are acknowledged. -/
structure LoopbackEchoClientAgainFields (row : LoopbackTcpRow) : Prop where
  generation : row.generation = 2#u64
  initialClear : row.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0
  cwnd : 6 ≤ row.incarnation.congestion.cwnd.val
  sendStart : row.send_buffer.start = 0#usize
  sendCapacity : ((bufLaw vecTcpStorageLaws).view row.send_buffer.storage).length = 8192
  ackDelay : row.settings.ack_delay_ms = 0#u64
  timerHold : row.incarnation.ecn.timer_hold = false
  rttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rtoRange : 1000 ≤ row.incarnation.rtt.rto.val ∧ row.incarnation.rtt.rto.val ≤ 60000

/-- Native send and timer fields retained during receive and application read. -/
structure LoopbackEchoClientFinFields (row : LoopbackTcpRow) : Prop where
  cold : ColdMaskSound row
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  emptyFlight : ∀ iss una top text,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una top text
  sackedEmpty : row.sacked.len = 0#usize
  issCycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  recovery : row.incarnation.congestion.recovery = .None
  rttConfigValid : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded
  earlyLen : row.early.len = 0#usize
  lastKeepAlive : row.incarnation.last_keep_alive = seq.FAR
  twAtFar : row.incarnation.tw_at_far = false
  sendWindow : row.incarnation.send.window = 8186#u64 ∧ LoopbackSendOpen row.incarnation.send
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  recvFin : row.incarnation.recv.fin = false
  agreedEcn : row.incarnation.agreed.ecn = .Off
  again : LoopbackEchoClientAgainFields row

/-- Exact native bookkeeping after the server ACK drains the sent request. -/
structure LoopbackEchoClientReplyAfterAck (row : LoopbackTcpRow) : Prop where
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  drained : row.incarnation.send.next = row.incarnation.send.una
  empty : row.send_buffer.len = 0#usize
  keepAlive : row.incarnation.keep_alive_owed = .No
  resend : row.incarnation.resend = .No
  retry : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  wake : row.incarnation.timers.wake = seq.FAR
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  coldTxClear : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  coldRxClear : row.incarnation.cold_mask &&& conn.COLD_RX = 0#u8
  owned : row.orphaned = false
  noReports : row.reports.pending = false
  drainedMax : row.incarnation.send.max = row.incarnation.send.next
  seqBound : row.incarnation.send.next.val + 1 ≤ U64.max
  pastIss : row.incarnation.send.iss < row.incarnation.send.next
  planHot : row.incarnation.cold_mask.val &&& 17 = 0
  retransmit : row.incarnation.timers.retransmit = seq.FAR
  timeWait : row.incarnation.timers.time_wait = seq.FAR
  idleTimer : row.incarnation.timers.idle = seq.FAR
  rtoPositive : 0#u64 < TcpEffect.rtoMs row
  finFields : LoopbackEchoClientFinFields row

end StackGlue.Poll
