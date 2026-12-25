import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynTxFields
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # The client's row once it took the server's SYN,ACK over loopback -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv
set_option autoImplicit false

namespace StackGlue.Poll

/-- Field summary of client `row 1` in `Established` right after taking the
server's 32-byte loopback SYN-ACK at `now = 0` (before emitting the bare ACK). -/
structure LoopbackClientEstabFields (row : LoopbackTcpRow)
    (serverPort clientPort : U16)
    (cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 : U64) : Prop where
  state : row.incarnation.state = .Established
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := clientPort, remote_port := serverPort }
  sendIss : row.incarnation.send.iss = cliIss64
  sendUna : row.incarnation.send.una = cliNext64
  sendNext : row.incarnation.send.next = cliNext64
  sendMax : row.incarnation.send.max = cliNext64
  sendFin : row.incarnation.send.fin = .None
  sendWindow : row.incarnation.send.window = 8192#u64 ∧ LoopbackSendOpen row.incarnation.send
  recvIrs : row.incarnation.recv.irs = srvIss64
  recvNext : row.incarnation.recv.next = srvNext64
  recvEdge : row.incarnation.recv.edge = srvEdge64
  recvFin : row.incarnation.recv.fin = false
  ackOwed : row.incarnation.ack_owed = true
  owes : row.owes = true
  generation : row.generation = 2#u64
  owned : row.orphaned = false
  now : row.now = 0#u64
  timers : row.incarnation.timers = conn.Timers.NONE
  twAtFar : row.incarnation.tw_at_far = false
  idle : row.incarnation.idle = .Off
  karnActive : row.incarnation.karn.active = false
  stamps : row.incarnation.agreed.stamps = .Off
  scaling : row.incarnation.agreed.scaling = .On
  sack : row.incarnation.agreed.sack = .On
  agreedEcn : row.incarnation.agreed.ecn = .Off
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  receiveMss : row.incarnation.agreed.receive_mss = 1460#u64
  ecn : row.incarnation.ecn = conn.EcnState.OFF
  urgentActive : row.incarnation.send_cold.urgent_active = false
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
  recvBufLen : row.recv_buffer.len = 0#usize
  recvBufOrigin : row.recv_buffer.start = 0#usize
  emptyFlight : ∀ iss una maxBound textBound,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una maxBound textBound
  sackedLen : row.sacked.len = 0#usize
  coldSound : ColdMaskSound row
  congestionWf : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  congestionRecovery : row.incarnation.congestion.recovery = .None
  issFloor : seq.CYCLE.val ≤ cliIss64.val
  issBelow : cliIss64.val < cliNext64.val
  sendAckBound : cliNext64.val + 6 ≤ seq.LIMIT.val
  recvEdgeValue : srvEdge64.val = srvNext64.val + 8192
  recvBound : srvNext64.val < 2 ^ 61
  sendBufLen : row.send_buffer.len = 0#usize
  sendBufOrigin : row.send_buffer.start = 0#usize
  sendBufStorage : row.send_buffer.storage = loopbackTcpBuf
  initialWndSent : row.incarnation.send_cold.iw_sent = 0#u64
  cwnd : row.incarnation.congestion.cwnd = 4380#u64
  rtoFloor : 1000 ≤ row.incarnation.rtt.rto.val
  rtoCap : row.incarnation.rtt.rto.val ≤ 60000
  keepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  earlyLen : row.early.len = 0#usize
  retryEnd : row.flight.retry_end = 0#u64
  resend : row.incarnation.resend = .No
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  reset : row.reset = .None
  reportsPending : row.reports.pending = false
  initialWindow : (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
  coldTxClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  rttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rttBounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  settings : row.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 }
  changed : row.changed = true
  txBaseSum : ∃ pc : U64,
    fictionet_proto_tcp.segment.pseudo_const
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + clientPort.val + serverPort.val
  txMaxLen : row.incarnation.tx_max_len = 65515#usize

end StackGlue.Poll
