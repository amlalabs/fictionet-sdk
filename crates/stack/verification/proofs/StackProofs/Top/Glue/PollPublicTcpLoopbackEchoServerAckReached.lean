import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmedEcho
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckHotMask
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- Six received octets advance the server's ACK while retaining the right edge. -/
theorem loopback_echo_reached_server_ack_fields
    {row : LoopbackTcpRow} {serverPort clientPort : U16} {recvNext : U64}
    (nativeState : row.incarnation.state = .Established)
    (beforeNext : row.incarnation.recv.next = recvNext)
    (allAcked : row.incarnation.send.max = row.incarnation.send.una)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort)
    (rx : ring.Ring (alloc.vec.Vec U8)) (next : U64) (line : U64 × U64)
    (rxLen : rx.len = 6#usize) (rxCap : ((bufLaw vecTcpStorageLaws).view rx.storage).length = 8192)
    (advance : next.val = recvNext.val + 6) :
    LoopbackTcpEchoAckFields
      (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 } rx next line) := by
  have edge : row.incarnation.recv.edge.val = next.val + 8186 := by
    have beforeEdge := data.recvEdge
    rw [beforeNext] at beforeEdge
    omega
  have cap : rx.storage.val.length = 8192 := by
    have native := (bufLaw vecTcpStorageLaws).as_ref rx.storage
    change ok rx.storage.slice = ok ((bufLaw vecTcpStorageLaws).view rx.storage) at native
    rw [← Library.ok_inj native] at rxCap
    exact rxCap
  have hot : row.incarnation.cold_mask &&& conn.COLD_TX = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact loopback_hot_mask_projection data.hotMask conn.COLD_TX.val (by rw [conn.COLD_TX_val]; decide)
  exact {
    state := nativeState
    ackOwed := rfl
    owes := rfl
    past := data.ordinary.nextNotIss
    drained := data.ordinary.nextUna
    allAcked := allAcked
    empty := data.ordinary.sendEmpty
    fin := data.sendFin
    keepAlive := data.ordinary.keepAlive
    resend := data.ordinary.resend
    retry := data.ordinary.retryEnd
    reset := data.ordinary.reset
    idle := data.idle
    ackTimer := data.ordinary.ackTimer
    persistTimer := data.ordinary.persistTimer
    wake := data.wakeFar
    receiveShift := data.ordinary.receiveShift
    edge := edge
    recvCap := cap
    recvLen := rxLen
    sendMss := data.ordinary.sendMss
    coldClear := hot
    stamps := data.stamps
    network := congrArg conn.Ends.network data.ends
    checksum := ⟨data.txBaseSum, data.txMaxLen⟩
    now := quiet.now }

/-- Execute the public receive and send phases using the slice whose native
take produced the reached server row. -/
theorem loopback_echo_second_poll_after_server_receive
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    {clientPort serverPort : U16} {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient server client extra clientPort serverPort clientSeq serverSeq)
    (received : LoopbackTcpEchoServerReceive first)
    (fields : LoopbackTcpEchoAckFields
      (loopbackEchoReceivedRow server received.rx received.next received.line))
    (now : ifc.now = loopbackZeroInstant) (changed : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare →
      0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent extra) :=
  bare_ip_loopback_tcp_echo_second_poll_from_ack_fields first received.rx received.next received.line
    fields received.flows received.seg received.payload received.take now changed synced udpErr udpCount
    tcpCount pending spareQuiet

/-- Native second public echo poll on the original full two-slot fixture. -/
theorem bare_ip_loopback_tcp_echo_second_after_established_with_server_name
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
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
      ∃ first : LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
          server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64,
        ∃ received : LoopbackTcpEchoServerReceive first,
          Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent none) := by
  obtain ⟨serverEntry, clientEntry, serverRun, clientRun, serverName, first, ⟨received⟩⟩ :=
    bare_ip_loopback_tcp_echo_first_to_server_with_server_name p3 p4
  have fields := loopback_echo_reached_server_ack_fields p4.serverState p4.serverRecvNext
    (p4.serverSendMax.trans p4.serverSendUna.symm)
    p4.serverQuiet p4.serverTimers received.rx received.next received.line received.length
    received.capacity received.advance
  refine ⟨serverEntry, clientEntry, serverRun, clientRun, serverName, first, received,
    loopback_echo_second_poll_after_server_receive first received fields p3.iface3Now
      p3.iface3Changed (p4.polled.configGen.trans p3.ss3ConfigGen) ?_ ?_ ?_
      p4.polled.tcpPending (by intro spare impossible; cases impossible)⟩
  · change p4.polled.ss4.udp.udp.send_error = none
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  · change p4.polled.ss4.udp.count = 0#usize
    rw [p4.polled.udp, p3.ss3UdpCount]
  · change p4.polled.ss4.tcp.count ≠ 0#usize
    rw [p4.polled.tcpCount, p3.ss3TcpCount]
    decide

theorem bare_ip_loopback_tcp_echo_second_after_established
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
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
      ∃ first : LoopbackTcpEchoFirstPoll p3.iface3 { before with tcp := bothSet } f.client
          server client none clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64,
        ∃ received : LoopbackTcpEchoServerReceive first,
          Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent none) := by
  obtain ⟨a, b, serverRun, clientRun, _, first, received, second⟩ :=
    bare_ip_loopback_tcp_echo_second_after_established_with_server_name p3 p4
  exact ⟨a, b, serverRun, clientRun, first, received, second⟩

section Rearmed

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}

/-- Native second public echo poll preserves the reached fresh listener. -/
theorem bare_ip_loopback_tcp_echo_second_after_rearm_with_server_name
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
        ∃ received : LoopbackTcpEchoServerReceive first,
          Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line)
            first.sent (some listening)) := by
  obtain ⟨after, fresh, listening, serverEntry, clientEntry, accepted, continuity, listenState,
    serverRun, clientRun, serverName, first, ⟨received⟩⟩ :=
    bare_ip_loopback_tcp_first_echo_receive_after_rearm_with_server_name handshake serverNonzero distinct
  let p3 := handshake.third
  let p4 := handshake.established
  have fields := loopback_echo_reached_server_ack_fields p4.serverState p4.serverRecvNext
    (p4.serverSendMax.trans p4.serverSendUna.symm)
    p4.serverQuiet handshake.serverTimers received.rx received.next received.line received.length
    received.capacity received.advance
  refine ⟨after, fresh, listening, serverEntry, clientEntry, accepted, continuity, listenState,
    serverRun, clientRun, serverName, first, received,
    loopback_echo_second_poll_after_server_receive first received fields p3.iface3Now p3.iface3Changed
      (continuity.native.configGen.trans (p4.polled.configGen.trans p3.ss3ConfigGen)) ?_ ?_ ?_
      (continuity.native.tcpPending.trans p4.polled.tcpPending) ?_⟩
  · change after.sockets.udp.udp.send_error = none
    rw [continuity.native.udp]
    change p4.polled.ss4.udp.udp.send_error = none
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  · change after.sockets.udp.count = 0#usize
    rw [continuity.native.udp]
    change p4.polled.ss4.udp.count = 0#usize
    rw [p4.polled.udp, p3.ss3UdpCount]
  · change after.sockets.tcp.count ≠ 0#usize
    rw [continuity.tcpCount]
    decide
  · intro spare same
    cases Option.some.inj same
    exact ⟨continuity.listeningWakePositive, continuity.listeningOwesNothing⟩

theorem bare_ip_loopback_tcp_echo_second_after_rearm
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
        ∃ received : LoopbackTcpEchoServerReceive first,
          Nonempty (LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line)
            first.sent (some listening)) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listen,
    serverRun, clientRun, _, first, received, second⟩ :=
    bare_ip_loopback_tcp_echo_second_after_rearm_with_server_name handshake serverNonzero distinct
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listen,
    serverRun, clientRun, first, received, second⟩

end Rearmed

#print axioms loopback_echo_reached_server_ack_fields
#print axioms loopback_echo_second_poll_after_server_receive

#print axioms bare_ip_loopback_tcp_echo_second_after_established
#print axioms bare_ip_loopback_tcp_echo_second_after_rearm

end StackGlue.Poll
