import TcpLayer.Effect.Conn.RtoMs
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceiveFields
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Server row fields read by the native later advancing ACK

The fields of the reached server row, after its six-byte reply, that the native
header-predicted pure-ACK branch of `Tcp::take_predicted`
(crates/layers/tcp/src/lib.rs 1287-1325) and `Conn::advance_una` read when the
client's pure ACK acknowledges the six reply octets. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- A reached row with six octets sent and unacknowledged: `serverSeq` is SND.UNA,
the reply octets `[serverSeq, endSeq)` are sent and unacknowledged, and the
request's six octets were received and read, so the receive ring is empty and
the retained right edge is 8186 past RCV.NXT. The client's row has the same
facts after its second six octets, with the send window its first ACK left. -/
structure LoopbackEchoFinalAckFields (row : LoopbackTcpRow)
    (serverPort clientPort : U16) (serverSeq endSeq clientNext : U64) (window : U64 := 8192#u64) : Prop where
  state : row.incarnation.state = .Established
  now : row.now = 0#u64
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      local_port := serverPort, remote_port := clientPort }
  idle : row.incarnation.idle = .Off
  keepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  issCycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  issBelow : row.incarnation.send.iss.val < serverSeq.val
  sendUna : row.incarnation.send.una = serverSeq
  sendNext : row.incarnation.send.next = endSeq
  sendMax : row.incarnation.send.max = endSeq
  endVal : endSeq.val = serverSeq.val + 6
  endLimit : endSeq.val ≤ seq.LIMIT.val
  sendFin : row.incarnation.send.fin = .None
  sendWindow : row.incarnation.send.window = window ∧ LoopbackSendOpen row.incarnation.send
  recvNextEq : row.incarnation.recv.next = clientNext
  recvEdge : row.incarnation.recv.edge.val = clientNext.val + 8186
  recvBelowShift : clientNext.val < 2 ^ 61
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  stampsOff : row.incarnation.agreed.stamps = .Off
  ackDelayZero : row.settings.ack_delay_ms = 0#u64
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + serverPort.val + clientPort.val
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
  sentSegments : RowFlightWf (runsLaw vecTcpStorageLaws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked
    (row.incarnation.send.una.val + 1) row.incarnation.send.max.val
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded
  noFar : row.incarnation.tw_at_far = false

/-- The reached server row after its six-byte reply, whose send window is still the whole buffer. -/
structure LoopbackEchoServerFinalAckFields (row : LoopbackTcpRow)
    (serverPort clientPort : U16) (serverSeq endSeq clientNext : U64) : Prop
    extends LoopbackEchoFinalAckFields row serverPort clientPort serverSeq endSeq clientNext where
  reports : row.reports = conn.Reports.EMPTY
  sendCapacity : row.send_buffer.storage.val.length = 8192

/-- Row-local facts returned by the native advancing ACK after the echo. -/
structure LoopbackEchoServerAckReadback (before after : LoopbackTcpRow) (window : U64 := 8186#u64) : Prop where
  state : after.incarnation.state = before.incarnation.state
  now : after.now = before.now
  ends : after.incarnation.ends = before.incarnation.ends
  agreed : after.incarnation.agreed = before.incarnation.agreed
  iss : after.incarnation.send.iss = before.incarnation.send.iss
  fin : after.incarnation.send.fin = before.incarnation.send.fin
  window : after.incarnation.send.window = window ∧ LoopbackSendOpen after.incarnation.send
  idle : after.incarnation.idle = before.incarnation.idle
  lastKeepAlive : after.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  keepAlive : after.incarnation.keep_alive_owed = .No
  resend : after.incarnation.resend = .No
  retry : after.flight.retry_end = 0#u64
  reset : after.reset = before.reset
  ownership : after.orphaned = before.orphaned
  generation : after.generation = before.generation
  reports : after.reports = before.reports
  ackTimer : after.incarnation.timers.ack = seq.FAR
  persistTimer : after.incarnation.timers.persist = seq.FAR
  retransmit : after.incarnation.timers.retransmit = seq.FAR
  timeWait : after.incarnation.timers.time_wait = seq.FAR
  idleTimer : after.incarnation.timers.idle = seq.FAR
  limitedClear : after.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0
  rtoPositive : before.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
    1000 ≤ before.incarnation.rtt.rto.val → before.incarnation.rtt.rto.val ≤ 60000 →
    0#u64 < TcpEffect.rtoMs after
  txBaseSum : after.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMaxLen : after.incarnation.tx_max_len = before.incarnation.tx_max_len
  warm : before.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 → coldTx after = false
  cold : ColdMaskSound after
  sendRing : RingWf (bufLaw vecTcpStorageLaws) after.send_buffer
  sendCapacity : after.send_buffer.storage.val.length = before.send_buffer.storage.val.length
  flight : RowFlightWf (runsLaw vecTcpStorageLaws) after
  sackedEmpty : after.sacked.len = 0#usize
  congestion : CongestionWf after.incarnation.congestion after.incarnation.cc.cubic
  rttConfig : (RttProofs.config after.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp after.incarnation.rtt).Bounded
  early : after.early.len = 0#usize
  noFar : after.incarnation.tw_at_far = false
  settings : after.settings = before.settings
  ackOwed : after.incarnation.ack_owed = false
  timerHold : after.incarnation.ecn.timer_hold = false
  recovery : after.incarnation.congestion.recovery = .None
  wakeFar : before.incarnation.timers.retransmit ≠ seq.FAR → after.incarnation.timers.wake = seq.FAR
  hot : before.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 →
    after.incarnation.cold_mask.val &&& (conn.COLD_TX.val ||| conn.COLD_RX.val) = 0

end StackGlue.Poll
