import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptionsPair
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFirstPoll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
variable {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
variable {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
variable {p1 : BareIpLoopbackPoll1SynOutcome opened}
variable {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}

/-- The native pure ACK leaves the exact client row fields needed for the
first data send. Updating ACK delay preserves each of these fields. -/
theorem loopback_echo_initial_client_fields
    {c : LoopbackTcpRow} {serverPort clientPort : U16}
    {cliIss cliNext srvIss srvNext srvEdge : U64}
    (row : LoopbackClientQuietEstabFields c serverPort clientPort cliIss cliNext srvIss srvNext srvEdge)
    (sendSeqBound : cliNext.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (prior : cliIss.val < cliNext.val) (edge : srvEdge.val = srvNext.val + 8192) :
    let client := { c with settings.ack_delay_ms := 0#u64 }
    LoopbackTcpEchoInitialFields client clientPort serverPort cliNext srvNext ∧
      0#u64 < rtoMs client := by
  let client := { c with settings.ack_delay_ms := 0#u64 }
  have earlier : client.incarnation.send.iss.val < cliNext.val := by
    change c.incarnation.send.iss.val < cliNext.val
    rwa [row.sendIss]
  have initial : (client.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 := by
    intro bit
    have readback := congrArg UScalar.val bit
    rw [UScalar.val_and] at readback
    change (c.incarnation.cold_mask.val &&& conn.COLD_IW.val) = 0 at readback
    rw [row.initialWindow] at readback
    exact (by unfold conn.COLD_IW; decide : conn.COLD_IW.val ≠ 0) readback
  have timerFar : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
  have rto : 0#u64 < rtoMs client := by
    change 0 < (rtoMs client).val
    rw [rtoMs_val]
    have floor : 1000 ≤ client.incarnation.rtt.rto.val := row.rtoFloor
    exact Nat.lt_min.mpr ⟨by omega, timerFar⟩
  have fields : LoopbackTcpEchoInitialFields client clientPort serverPort
      cliNext srvNext := by
    refine {
      sent := ⟨sendSeqBound, row.sendNext, row.sendMax, row.sendUna, row.recvNext, ?_,
        row.receiveShift, row.resend, row.idle, ?_, ?_, row.state, row.keepAliveOwed,
        row.reset, row.sendFin, row.retryEnd, earlier, row.sendBufLen, row.emptyFlight _ _ _ _⟩
      now := row.now
      wake := ?_
      ends := row.ends
      txBaseSum := ?_
      txMaxLen := ?_
      recvCap := ?_
      recvLen := row.recvBufLen
      stampsOff := row.stamps
      sendWindow := row.sendWindow
      sendMss := row.sendMss
      windowRoom := by rw [row.sendWindow.1]; decide
      cwndRoom := by rw [row.cwnd]; decide
      cwnd := ?_
      issBound := ?_
      nextNeIss := ?_
      txWarm := row.coldTxClear
      initial := initial
      countZero := row.initialWndSent
      sackedEmpty := row.sackedLen }
    · change c.incarnation.recv.edge.val = _
      rw [row.recvEdge, edge]
      rfl
    · change c.incarnation.timers.persist = _
      rw [row.timers]; unfold conn.Timers.NONE; rfl
    · change c.incarnation.timers.retransmit = _
      rw [row.timers]; unfold conn.Timers.NONE; rfl
    · change c.incarnation.timers.wake = _
      rw [row.timers]; unfold conn.Timers.NONE; rfl
    · rw [row.ends]
      exact row.txBaseSum
    · rw [row.ends, row.txMaxLen]
      unfold fictionet_proto_tcp.segment.max_segment_len
      rfl
    · change c.recv_buffer.storage.val.length = _
      rw [row.recvBufStorage]
      exact loopback_tcp_buf_len
    · change 1460 ≤ c.incarnation.congestion.cwnd.val
      rw [row.cwnd]
      decide
    · have seqLimit : seq.LIMIT.val ≤ U64.max := by rw [seq.LIMIT_val, U64.max_eq]; decide
      omega
    · have clientNext : client.incarnation.send.next = cliNext := row.sendNext
      intro eq
      have same := congrArg UScalar.val (eq.symm.trans clientNext)
      omega
  exact ⟨fields, rto⟩

/-- The first public echo poll uses the actual established pair and both
native zero-delay options calls. No native queue or poll answer is assumed. -/
theorem bare_ip_loopback_tcp_echo_first_after_established_with_server_name
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3) :
    ∃ serverEntry clientEntry : sockets.TcpEntry,
      let before := p4.polled.ss4
      let server := { p4.server with settings.ack_delay_ms := 0#u64 }
      let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
      let serverSet := loopbackEchoOptionsWriteback before.tcp 0#usize serverEntry server p3.ackTx.clientQuiet
      let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before.tcp f.server loopbackEchoTcpOptions =
        ok (.Ok (), serverSet) ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet f.client loopbackEchoTcpOptions =
        ok (.Ok (), bothSet) ∧
      LoopbackEchoServerName bothSet f.server server.generation ∧
      Nonempty (LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
        server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64) := by
  obtain ⟨serverEntry, clientEntry, _, serverRun, clientRun, clientLookup, serverName⟩ :=
    bare_ip_loopback_tcp_echo_options_pair_with_server_name p3 p4
  let before := p4.polled.ss4
  let server := { p4.server with settings.ack_delay_ms := 0#u64 }
  let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
  let serverSet := loopbackEchoOptionsWriteback before.tcp 0#usize serverEntry server p3.ackTx.clientQuiet
  let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
  have row := p3.ackTx.clientFields
  have sameSeq : p1.synTx.next64 = p2.cliNext64 := by
    apply UScalar.eq_of_val_eq
    rw [p1.synTx.nextVal, p1.synTx.issVal, p2.cliNextVal, p2.cliIssVal]
  have sendSeqBound : p2.cliNext64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [p2.cliNextVal, p2.cliIssVal, seq.CYCLE_val, seq.LIMIT_val]
    have wire := p1.synTx.iss32.hBounds
    change p1.synTx.iss32.val < 4294967296 at wire
    omega
  have earlier : client.incarnation.send.iss.val < p2.cliNext64.val := by
    change p3.ackTx.clientQuiet.incarnation.send.iss.val < p2.cliNext64.val
    rw [row.sendIss, ← sameSeq, p1.synTx.nextVal]
    omega
  have nativeBound : p1.synTx.next64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rwa [sameSeq]
  have prior : p1.synTx.iss64.val < p1.synTx.next64.val := by rw [p1.synTx.nextVal]; omega
  obtain ⟨fields, rto⟩ := loopback_echo_initial_client_fields row nativeBound prior p3.srvEdgeVal
  rw [sameSeq] at fields
  have timerFar : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
  have establishedClock : before.tcp.host = p4.host := p4.polled.tcpHost
  have synced : before.config_gen = p3.iface3.stack.config_gen :=
    p4.polled.configGen.trans p3.ss3ConfigGen
  have udpError : before.udp.udp.send_error = none := by
    change p4.polled.ss4.udp.udp.send_error = _
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  have udpCount : before.udp.count = 0#usize := by
    change p4.polled.ss4.udp.count = _
    rw [p4.polled.udp, p3.ss3UdpCount]
  have cap : client.send_buffer.storage.val.length = 8192 := by
    change p3.ackTx.clientQuiet.send_buffer.storage.val.length = _
    rw [row.sendBufStorage]
    exact loopback_tcp_buf_len
  have timeWait : 0#u64 < client.incarnation.timers.time_wait := by
    change 0#u64 < p3.ackTx.clientQuiet.incarnation.timers.time_wait
    rw [row.timers]
    unfold conn.Timers.NONE
    exact timerFar
  have idle : 0#u64 < client.incarnation.timers.idle := by
    change 0#u64 < p3.ackTx.clientQuiet.incarnation.timers.idle
    rw [row.timers]
    unfold conn.Timers.NONE
    exact timerFar
  have next := bare_ip_loopback_tcp_echo_first_poll p3.iface3
    { before with tcp := bothSet } f.client server client none clientPort serverPort
    p2.cliNext64 p2.synAckTx.srvNext64 fields row.owned p3.quiet3 p3.iface3Now p3.iface3Changed
    synced udpError udpCount p4.polled.tcpPending p4.polled.tcpRoomGiven rfl clientLookup
    (by change before.tcp.host.owed_len = _; rw [establishedClock]; exact p4.hostOwedLen)
    (by change before.tcp.host.deferred_mask = _; rw [establishedClock]; exact p4.hostDeferredMask)
    (by change before.tcp.host.reports_owed = _; rw [establishedClock]; exact p4.hostReportsOwed)
    (by change before.tcp.host.clock = _; rw [establishedClock]; exact p4.hostClock)
    (by change before.tcp.host.micros = _; rw [establishedClock]; exact p4.hostMicros) p4.polled.tcpNow
    (by change before.tcp.host.turn = 0#usize; rw [establishedClock]; exact p4.hostTurn)
    (by change before.tcp.host.device_mtu = _; rw [establishedClock]; exact p4.hostMtu)
    row.sendBufOrigin row.sendBufLen cap earlier timeWait idle rto p4.serverQuiet.wake p4.serverQuiet.owes
    (by intro spare impossible; cases impossible)
  exact ⟨serverEntry, clientEntry, serverRun, clientRun, serverName, next⟩

theorem bare_ip_loopback_tcp_echo_first_after_established
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3) :
    ∃ serverEntry clientEntry : sockets.TcpEntry,
      let before := p4.polled.ss4
      let server := { p4.server with settings.ack_delay_ms := 0#u64 }
      let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
      let serverSet := loopbackEchoOptionsWriteback before.tcp 0#usize serverEntry server p3.ackTx.clientQuiet
      let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before.tcp f.server loopbackEchoTcpOptions =
        ok (.Ok (), serverSet) ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet f.client loopbackEchoTcpOptions =
        ok (.Ok (), bothSet) ∧
      Nonempty (LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
        server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64) := by
  obtain ⟨a, b, serverRun, clientRun, _, next⟩ :=
    bare_ip_loopback_tcp_echo_first_after_established_with_server_name p3 p4
  exact ⟨a, b, serverRun, clientRun, next⟩

#print axioms loopback_echo_initial_client_fields
#print axioms bare_ip_loopback_tcp_echo_first_after_established

end StackGlue.Poll
