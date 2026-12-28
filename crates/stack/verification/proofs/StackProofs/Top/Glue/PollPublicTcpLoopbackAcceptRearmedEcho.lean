import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmed
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerReceive
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {serverPort clientPort : U16}

/-- Apply native listener rearm and send the first echo request on the same
established pair, with the fresh native listener remaining in slot 2. -/
theorem bare_ip_loopback_tcp_first_echo_after_rearm_with_server_name
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) :
    ∃ (after : AppVecState 7172#usize standardMessages BareIpLoopbackState)
      (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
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
      Nonempty (LoopbackTcpEchoFirstPoll handshake.third.iface3 { after.sockets with tcp := bothSet }
        handshake.fixture.client server client (some listening) clientPort serverPort
        handshake.second.cliNext64 handshake.second.synAckTx.srvNext64) := by
  obtain ⟨after, fresh, listening, _, serverEntry, clientEntry, accepted, _, _, _, _, rows,
      entriesAfter, _, _, _, _, listenState, _, _, _, _, _, continuity⟩ :=
    bare_ip_loopback_three_tcp_rearm_with_continuity handshake serverNonzero
  let p3 := handshake.third
  let p4 := handshake.established
  let before := after.sockets
  let fixture := handshake.fixture
  let server := { p4.server with settings.ack_delay_ms := 0#u64 }
  let client := { p3.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
  let serverSet := loopbackEchoOptionsWritebackOf before.tcp 0#usize serverEntry server
    p3.ackTx.clientQuiet (some listening)
  let bothSet := loopbackEchoOptionsWritebackOf serverSet 1#usize clientEntry server client (some listening)
  obtain ⟨openedServer, openedClient, openedEntries, serverTag, _, _⟩ := handshake.opened.tcpEntries
  have eqServer : serverEntry = openedServer := by
    have h := continuity.firstEntry
    rw [entriesAfter, openedEntries] at h
    exact Option.some.inj h
  have eqClient : clientEntry = openedClient := by
    have h := continuity.secondEntry
    rw [entriesAfter, openedEntries] at h
    exact Option.some.inj h
  obtain ⟨serverOpened, clientOpened, serverSettings, clientSettings, clientTag⟩ :=
    handshake.opened.tcpEntrySettings openedServer openedClient openedEntries
  have castServer : UScalar.cast .Usize fixture.server.row = 0#usize := by
    rw [fixture.serverEq]
    change UScalar.cast .Usize 0#u32 = 0#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have castClient : UScalar.cast .Usize fixture.client.row = 1#usize := by
    rw [fixture.clientEq]
    change UScalar.cast .Usize 1#u32 = 1#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have reachedHost : handshake.state.sockets.tcp.host = p4.host := p4.polled.tcpHost
  have clock : before.tcp.host.clock = 0#u64 := by
    change after.sockets.tcp.host.clock = _
    rw [continuity.native.hostClock, reachedHost]
    exact p4.hostClock
  have row := p3.ackTx.clientFields
  obtain ⟨serverRun, clientRun, clientLookup, serverName⟩ :=
    loopback_echo_set_options_pair_of_rows_with_server_name before.tcp fixture.server fixture.client
      p4.server p3.ackTx.clientQuiet (some listening) serverEntry clientEntry
      [loopbackRearmedListenerEntry fresh.tag serverPort] entriesAfter (by
        intro entry inside
        rw [show before.tcp.entries.val = _ from entriesAfter] at inside
        have before_ := handshake.opened.noneShown
        rw [LoopbackNoneShown, show handshake.opened.ssConnect.tcp.entries.val = _ from openedEntries] at before_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside before_
        rcases inside with rfl | rfl | rfl
        · exact before_ _ (.inl eqServer)
        · exact before_ _ (.inr (.inl eqClient))
        · rfl)
      rows castServer castClient
      (by rw [eqServer, serverTag, fixture.serverEq]) (by rw [eqClient, clientTag, fixture.clientEq])
      (by rw [eqServer, serverOpened, p4.serverQuiet.generation])
      (by rw [eqClient, clientOpened, row.generation])
      (by rwa [eqServer]) (by rwa [eqClient])
      (by rw [p4.serverState]; intro closed; cases closed)
      (by rw [row.state]; intro closed; cases closed)
      p4.serverQuiet.owned row.owned continuity.native.tcpNow clock p4.serverQuiet.now row.now
  let p1 := handshake.first
  let p2 := handshake.second
  have sameSeq : p1.synTx.next64 = p2.cliNext64 := by
    apply UScalar.eq_of_val_eq
    rw [p1.synTx.nextVal, p1.synTx.issVal, p2.cliNextVal, p2.cliIssVal]
  have nativeBound : p1.synTx.next64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [p1.synTx.nextVal, p1.synTx.issVal, seq.CYCLE_val, seq.LIMIT_val]
    have wire := p1.synTx.iss32.hBounds
    change p1.synTx.iss32.val < 4294967296 at wire
    omega
  have prior : p1.synTx.iss64.val < p1.synTx.next64.val := by rw [p1.synTx.nextVal]; omega
  obtain ⟨fields, rto⟩ := loopback_echo_initial_client_fields row nativeBound prior p3.srvEdgeVal
  have firstFields : LoopbackTcpEchoInitialFields client clientPort serverPort
      p2.cliNext64 p2.synAckTx.srvNext64 := by
    exact (congrArg (fun next => LoopbackTcpEchoInitialFields client clientPort serverPort
      next p2.synAckTx.srvNext64) sameSeq).mp fields
  have earlier : client.incarnation.send.iss.val < p2.cliNext64.val := by
    change p3.ackTx.clientQuiet.incarnation.send.iss.val < p2.cliNext64.val
    rw [row.sendIss, ← sameSeq]
    exact prior
  have synced : before.config_gen = p3.iface3.stack.config_gen :=
    continuity.native.configGen.trans (p4.polled.configGen.trans p3.ss3ConfigGen)
  have udpError : before.udp.udp.send_error = none := by
    change after.sockets.udp.udp.send_error = _
    rw [continuity.native.udp]
    change p4.polled.ss4.udp.udp.send_error = _
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  have udpCount : before.udp.count = 0#usize := by
    change after.sockets.udp.count = _
    rw [continuity.native.udp]
    change p4.polled.ss4.udp.count = _
    rw [p4.polled.udp, p3.ss3UdpCount]
  have timerFar : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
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
  have cap : client.send_buffer.storage.val.length = 8192 := by
    change p3.ackTx.clientQuiet.send_buffer.storage.val.length = _
    rw [row.sendBufStorage]
    exact loopback_tcp_buf_len
  have next := bare_ip_loopback_tcp_echo_first_poll p3.iface3
    { before with tcp := bothSet } fixture.client server client (some listening) clientPort serverPort
    p2.cliNext64 p2.synAckTx.srvNext64 firstFields row.owned p3.quiet3 p3.iface3Now p3.iface3Changed
    synced udpError udpCount (continuity.native.tcpPending.trans p4.polled.tcpPending)
    (continuity.native.tcpRoomGiven.trans p4.polled.tcpRoomGiven) rfl clientLookup
    (by change after.sockets.tcp.host.owed_len = _
        rw [continuity.native.hostOwedLen, reachedHost]; exact p4.hostOwedLen)
    (by change after.sockets.tcp.host.deferred_mask = _
        rw [continuity.native.hostDeferredMask, reachedHost]; exact p4.hostDeferredMask)
    (by change after.sockets.tcp.host.reports_owed = _
        rw [continuity.native.hostReportsOwed, reachedHost]; exact p4.hostReportsOwed)
    clock
    (by change after.sockets.tcp.host.micros = _
        rw [continuity.native.hostMicros, reachedHost]; exact p4.hostMicros)
    continuity.native.tcpNow
    (by change after.sockets.tcp.host.turn = 2#usize
        rw [continuity.native.hostTurn, reachedHost]; exact p4.hostNativeTurn)
    (by change after.sockets.tcp.host.device_mtu = _
        rw [continuity.native.hostMtu, reachedHost]; exact p4.hostMtu)
    row.sendBufOrigin row.sendBufLen cap earlier timeWait idle rto p4.serverQuiet.wake p4.serverQuiet.owes
    (by
      intro spare same
      have eq := Option.some.inj same
      subst spare
      exact ⟨continuity.listeningWakePositive, continuity.listeningOwesNothing⟩)
  exact ⟨after, fresh, listening, serverEntry, clientEntry, accepted, continuity, listenState, serverRun, clientRun, serverName, next⟩

theorem bare_ip_loopback_tcp_first_echo_after_rearm
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) :
    ∃ (after : AppVecState 7172#usize standardMessages BareIpLoopbackState)
      (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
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
      Nonempty (LoopbackTcpEchoFirstPoll handshake.third.iface3 { after.sockets with tcp := bothSet }
        handshake.fixture.client server client (some listening) clientPort serverPort
        handshake.second.cliNext64 handshake.second.synAckTx.srvNext64) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listen, serverRun, clientRun, _, next⟩ :=
    bare_ip_loopback_tcp_first_echo_after_rearm_with_server_name handshake serverNonzero
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listen, serverRun, clientRun, next⟩

#print axioms bare_ip_loopback_tcp_first_echo_after_rearm

/-- Native receipt of the first six bytes on the rearmed server. -/
theorem bare_ip_loopback_tcp_first_echo_receive_after_rearm_with_server_name
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) :
    ∃ (after : AppVecState 7172#usize standardMessages BareIpLoopbackState)
      (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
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
        Nonempty (LoopbackTcpEchoServerReceive first) := by
  obtain ⟨after, fresh, listening, serverEntry, clientEntry, accepted, continuity, listenState,
    serverRun, clientRun, serverName, ⟨first⟩⟩ :=
    bare_ip_loopback_tcp_first_echo_after_rearm_with_server_name handshake serverNonzero
  let p4 := handshake.established
  have receiveFields := loopback_echo_server_receive_fields p4.serverState
    p4.serverSendUna p4.serverSendMax p4.serverRecvNext p4.serverQuiet handshake.serverTimers
    (loopback_final_ack_client_next_below_shift handshake.second.finalAckPredecessor)
  exact ⟨after, fresh, listening, serverEntry, clientEntry, accepted, continuity, listenState,
    serverRun, clientRun, serverName, first,
    LoopbackTcpEchoServerReceive.of_first first receiveFields handshake.third.ackTx.clientFields.ends distinct
      (by
        intro listener equal
        have same := Option.some.inj equal
        subst listener
        exact listenState)
      continuity.hostCookieSentAt⟩

theorem bare_ip_loopback_tcp_first_echo_receive_after_rearm
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) :
    ∃ (after : AppVecState 7172#usize standardMessages BareIpLoopbackState)
      (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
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
      ∃ first : LoopbackTcpEchoFirstPoll handshake.third.iface3 { after.sockets with tcp := bothSet }
        handshake.fixture.client server client (some listening) clientPort serverPort
        handshake.second.cliNext64 handshake.second.synAckTx.srvNext64,
        Nonempty (LoopbackTcpEchoServerReceive first) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listen,
    serverRun, clientRun, _, first, received⟩ :=
    bare_ip_loopback_tcp_first_echo_receive_after_rearm_with_server_name handshake serverNonzero distinct
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listen, serverRun, clientRun, first, received⟩

#print axioms bare_ip_loopback_tcp_first_echo_receive_after_rearm

end StackGlue.Poll
