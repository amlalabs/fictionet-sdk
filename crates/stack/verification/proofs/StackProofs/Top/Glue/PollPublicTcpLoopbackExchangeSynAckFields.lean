import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRxNative
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- Readback of the server row committed by native SYN-ACK emission. -/
structure BareIpLoopbackServerSynAckFields
    (before after : LoopbackTcpRow) (serverNext : U64) : Prop where
  generation : after.generation = 1#u64
  owned : after.orphaned = false
  now : after.now = 0#u64
  idle : after.incarnation.idle = .Off
  earlyLen : after.early.len = before.early.len
  lastKeepAlive : after.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  mask : after.incarnation.cold_mask = before.incarnation.cold_mask
  nativeColdTx : TcpLayerTopInv.coldTx after = TcpLayerTopInv.coldTx before
  nativeColdRx : TcpLayerTopInv.coldRx after = TcpLayerTopInv.coldRx before
  stamps : after.incarnation.agreed.stamps = .Off
  sendShift : after.incarnation.agreed.send_shift = 0#u8
  sendWindow : after.incarnation.send.window = 8192#u64
  sendFin : after.incarnation.send.fin = .None
  sendBuffer : after.send_buffer = before.send_buffer
  recvBuffer : after.recv_buffer = before.recv_buffer
  recvBufStart : after.recv_buffer.start = 0#usize
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const after.incarnation.ends.network = ok pc ∧
    after.incarnation.tx_base_sum.val =
      pc.val + after.incarnation.ends.local_port.val + after.incarnation.ends.remote_port.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len after.incarnation.ends.network =
    ok after.incarnation.tx_max_len
  recvBufStorage : after.recv_buffer.storage = loopbackTcpBuf
  recvBufLen : after.recv_buffer.len = 0#usize
  recvFin : after.incarnation.recv.fin = false
  recvEdgeOffset : after.incarnation.recv.edge.val = after.incarnation.recv.next.val + 8192
  sacked : after.sacked = before.sacked
  flight : after.flight = before.flight
  rtt : after.incarnation.rtt = before.incarnation.rtt
  rttConfig : after.incarnation.rtt_config = before.incarnation.rtt_config
  rttConfigDefault : after.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rttInitial : after.incarnation.rtt.rto = 1000#u128
  karn : after.incarnation.karn = { before.incarnation.karn with
    seq := serverNext, sent_at := 0#u64, active := true }
  retransmit : after.incarnation.timers.retransmit = 1000#u64
  timers : after.incarnation.timers =
    { conn.Timers.NONE with retransmit := 1000#u64, wake := 1000#u64 }
  sendBufLen : after.send_buffer.len = 0#usize
  flightRetryEnd : after.flight.retry_end = 0#u64
  recovery : after.incarnation.congestion.recovery = .None
  ackOwed : after.incarnation.ack_owed = false
  resend : after.incarnation.resend = .No
  keepAliveOwed : after.incarnation.keep_alive_owed = .No
  noTimerHold : after.incarnation.ecn.timer_hold = false
  receiveShift : after.incarnation.agreed.receive_shift = 0#u8
  sendMss : after.incarnation.agreed.send_mss = 1460#u64
  reset : after.reset = .None
  cwnd : after.incarnation.congestion.cwnd.val = 4380
  sendBufStorage : after.send_buffer.storage = loopbackTcpBuf
  iwSentZero : after.incarnation.send_cold.iw_sent = 0#u64

/-- The send ring, flight, SACK scoreboard and RTT state read by the native
sequence advancement on the server. -/
structure BareIpLoopbackServerAckStorage (row : LoopbackTcpRow) : Prop where
  ring : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  flight : RowFlightWf (runsLaw vecTcpStorageLaws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked
    (row.incarnation.send.una.val + 1) row.incarnation.send.max.val
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded

end StackGlue.Poll
