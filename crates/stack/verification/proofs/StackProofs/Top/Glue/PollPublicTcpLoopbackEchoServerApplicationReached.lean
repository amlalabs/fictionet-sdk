import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerAckReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerApplication

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}
  {arenas : _root_.Link.Calls.LinkMemory.owned.Arenas}
  {ipArenas : _root_.Ip.Calls.IpMemory.owned.Arenas}

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Actual reached server fields for the native six-byte reply. -/
theorem loopback_echo_reached_server_initial_fields
    {row : LoopbackTcpRow} {serverPort clientPort : U16} {sendSeq recvSeq : U64}
    (state : row.incarnation.state = .Established)
    (una : row.incarnation.send.una = sendSeq) (max : row.incarnation.send.max = sendSeq)
    (recv : row.incarnation.recv.next = recvSeq)
    (bound : sendSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort) :
    LoopbackTcpEchoInitialFields { row with settings.ack_delay_ms := 0#u64 }
      serverPort clientPort sendSeq recvSeq := by
  have cap : row.recv_buffer.storage.val.length = 8192 := by
    rw [data.recvBufStorage]
    exact loopback_tcp_buf_len
  have txWarm : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact loopback_hot_mask_projection data.hotMask conn.COLD_TX.val (by rw [conn.COLD_TX_val]; decide)
  have initial : row.incarnation.cold_mask &&& conn.COLD_IW ≠ 0#u8 := by
    intro eq
    have bits := congrArg UScalar.val eq
    rw [UScalar.val_and, quiet.initialWindow, conn.COLD_IW_val] at bits
    contradiction
  refine {
    sent := ⟨bound, data.ordinary.nextUna.trans una, max, una, recv, ?_,
      data.ordinary.receiveShift, data.ordinary.resend, data.idle, data.ordinary.persistTimer,
      data.reply.retransmitFar, state, data.ordinary.keepAlive, data.ordinary.reset, data.sendFin,
      data.ordinary.retryEnd, una ▸ data.reply.issBelow, data.ordinary.sendEmpty, data.reply.emptyFlight _ _ _ _⟩
    now := quiet.now
    wake := data.wakeFar
    ends := data.ends
    txBaseSum := ?_
    txMaxLen := data.txMaxLen
    recvCap := cap
    recvLen := data.recvBufLen
    stampsOff := data.stamps
    sendWindow := data.sendWindow
    sendMss := data.ordinary.sendMss
    windowRoom := by rw [data.sendWindow.1]; decide
    cwndRoom := Nat.le_trans (by decide) data.reply.cwnd
    cwnd := data.reply.cwnd
    issBound := data.reply.issBound
    nextNeIss := data.ordinary.nextNotIss
    txWarm := txWarm
    initial := initial
    countZero := data.reply.iwSent
    sackedEmpty := data.reply.sackedLen }
  · change row.incarnation.recv.edge.val = recvSeq.val + (8192#u16 : U16).val
    rw [data.recvEdge, recv]
    rfl
  · change ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
      row.incarnation.tx_base_sum.val = pc.val + serverPort.val + clientPort.val
    have sum := data.txBaseSum
    rw [data.ends] at sum ⊢
    exact sum

/-- Native server peek, too-large consume refusal, send and exact consume
operate on the same second-poll socket set and retained six-byte receive. -/
theorem loopback_echo_server_application_from_reached_ack
    {ifc : ifaceOn! lm im} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {row client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient { row with settings.ack_delay_ms := 0#u64 }
      client extra clientPort serverPort clientSeq serverSeq)
    (received : LoopbackTcpEchoServerReceive first)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line) first.sent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (state : row.incarnation.state = .Established)
    (una : row.incarnation.send.una = serverSeq) (max : row.incarnation.send.max = serverSeq)
    (recv : row.incarnation.recv.next = clientSeq)
    (bound : serverSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort)
    (lookup : sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory ss.tcp hAccepted = ok (.Ok 0#usize))
    (named : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory ss.tcp 0#usize =
      ok (.Ok { row := 0#usize, generation := row.generation }))
    (fresh : LoopbackNoneShown ss.tcp) :
    Nonempty (LoopbackTcpEchoServerApplication second.socketsAfter hAccepted
      (loopbackPureAckSentRow (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line)) first.sent extra scratch) := by
  have fields := loopback_echo_reached_server_initial_fields state una max recv bound quiet data
  have cap : row.send_buffer.storage.val.length = 8192 := by
    rw [data.reply.sendStorage]
    exact loopback_tcp_buf_len
  have rxWarm : row.incarnation.cold_mask &&& conn.COLD_RX = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact loopback_hot_mask_projection data.hotMask conn.COLD_RX.val (by rw [conn.COLD_RX_val]; decide)
  exact bare_ip_loopback_tcp_echo_server_application_after_ack
    received.rx received.next received.line second hAccepted scratch scratchFits fields
    (row_of_of_same_entries first.readback.tcpEntries lookup)
    (recv_name_of_same_entries first.readback.tcpEntries named)
    (fresh.of_same first.readback.tcpEntries)
    quiet.owned data.reply.sendStart data.ordinary.sendEmpty cap received.origin received.length
    received.capacity received.ring received.bytes data.earlyLen rxWarm received.advance

/-- Exact server operations after the real two-slot reply acknowledgment. -/
theorem bare_ip_loopback_tcp_echo_server_app_after_established
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length) :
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
      ∃ first : LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
          server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64,
        ∃ received : LoopbackTcpEchoServerReceive first,
          ∃ second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent none,
            Nonempty (LoopbackTcpEchoServerApplication second.socketsAfter f.server
              (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
              first.sent none scratch) := by
  obtain ⟨a, b, serverRun, clientRun, serverName, first, received, ⟨second⟩⟩ :=
    bare_ip_loopback_tcp_echo_second_after_established_with_server_name p3 p4
  have bound : p2.synAckTx.srvNext64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [p2.synAckTx.srvNextVal, p2.synAckTx.srvIssVal, seq.CYCLE_val, seq.LIMIT_val]
    have wire := p2.synAckTx.srvIss32.hBounds
    change p2.synAckTx.srvIss32.val < 4294967296 at wire
    omega
  exact ⟨a, b, serverRun, clientRun, serverName, first, received, second,
    loopback_echo_server_application_from_reached_ack first received second f.server scratch scratchFits
      p4.serverState p4.serverSendUna p4.serverSendMax p4.serverRecvNext bound p4.serverQuiet
      p4.serverTimers serverName.row serverName.recvName
      serverName.noneShown⟩

section Rearmed

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}

/-- Exact server operations preserve the live third listener slot. -/
theorem bare_ip_loopback_tcp_echo_server_app_after_rearm
    (handshake : BareIpLoopbackThreeHandshake arenas ipArenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length) :
    ∃ (after : AppVecState .owned .owned BareIpLoopbackState)
      (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          (handshake.listener handshake.fixture.server) =
          ok (.Ok (some handshake.fixture.server), after.sockets, handshake.listener fresh) ∧
        (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev)) ∧
      LoopbackReachedListenerContinuity handshake after listening ∧
      listening.incarnation.state = .Listen ∧
      let server := { handshake.established.server with settings.ack_delay_ms := 0#u64 }
      let client := { handshake.third.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
      let serverSet := loopbackEchoOptionsWritebackOf after.sockets.tcp 0#usize serverEntry server
        handshake.third.ackTx.clientQuiet (some listening)
      let bothSet := loopbackEchoOptionsWritebackOf serverSet 1#usize clientEntry server client (some listening)
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory after.sockets.tcp handshake.fixture.server
        loopbackEchoTcpOptions = ok (.Ok (), serverSet) ∧
      sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet handshake.fixture.client
        loopbackEchoTcpOptions = ok (.Ok (), bothSet) ∧
      LoopbackEchoServerName bothSet handshake.fixture.server server.generation ∧
      ∃ first : LoopbackTcpEchoFirstPoll handshake.third.iface3 { after.sockets with tcp := bothSet }
        handshake.fixture.client server client (some listening) clientPort serverPort
        handshake.second.cliNext64 handshake.second.synAckTx.srvNext64,
        ∃ received : LoopbackTcpEchoServerReceive first,
          ∃ second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent (some listening),
            Nonempty (LoopbackTcpEchoServerApplication second.socketsAfter handshake.fixture.server
              (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
              first.sent (some listening) scratch) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listen,
    serverRun, clientRun, serverName, first, received, ⟨second⟩⟩ :=
    bare_ip_loopback_tcp_echo_second_after_rearm_with_server_name handshake serverNonzero distinct
  let p4 := handshake.established
  have bound : handshake.second.synAckTx.srvNext64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [handshake.second.synAckTx.srvNextVal, handshake.second.synAckTx.srvIssVal, seq.CYCLE_val, seq.LIMIT_val]
    have wire := handshake.second.synAckTx.srvIss32.hBounds
    change handshake.second.synAckTx.srvIss32.val < 4294967296 at wire
    omega
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listen, serverRun, clientRun, serverName,
    first, received, second,
    loopback_echo_server_application_from_reached_ack first received second handshake.fixture.server
      scratch scratchFits p4.serverState p4.serverSendUna p4.serverSendMax p4.serverRecvNext
      bound p4.serverQuiet handshake.serverTimers serverName.row serverName.recvName
      serverName.noneShown⟩

end Rearmed

#print axioms loopback_echo_reached_server_initial_fields
#print axioms loopback_echo_server_application_from_reached_ack

#print axioms bare_ip_loopback_tcp_echo_server_app_after_established
#print axioms bare_ip_loopback_tcp_echo_server_app_after_rearm

end StackGlue.Poll
