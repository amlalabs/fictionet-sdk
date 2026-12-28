import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerApplicationReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckThirdPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientAckReached
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The actual advancing client ACK and the public poll emitting the reply. -/
private theorem loopback_echo_third_poll_from_reached_application_with_reply_fields_core
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {row client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient { row with settings.ack_delay_ms := 0#u64 }
      client extra clientPort serverPort clientSeq serverSeq)
    (received : LoopbackTcpEchoServerReceive first)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line) first.sent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8)
    (app : LoopbackTcpEchoServerApplication second.socketsAfter hAccepted
      (loopbackPureAckSentRow (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line)) first.sent extra scratch)
    (clientFields : LoopbackEchoClientAckRowFields first.sent clientPort serverPort
      clientSeq first.endSeq serverSeq)
    (state : row.incarnation.state = .Established)
    (una : row.incarnation.send.una = serverSeq) (max : row.incarnation.send.max = serverSeq)
    (recv : row.incarnation.recv.next = clientSeq)
    (bound : serverSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort)
    (rto : 0#u64 < rtoMs row)
    (distinct : serverPort ≠ clientPort)
    (listen : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (cookie : ss.tcp.host.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    ∃ hostRx clientAcked,
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next serverSeq 8186#u16 ∧
      hostRx.cookie_sent_at = none ∧
      Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
        (loopbackEchoClearedReceive (loopbackPureAckSentRow
          (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
            received.rx received.next received.line))) clientAcked extra serverPort clientPort serverSeq
        received.next) ∧
      (LoopbackEchoClientReplyBeforeAck first.sent → LoopbackEchoClientReplyAfterAck clientAcked) := by
  have ends : first.endSeq = received.next := by
    apply UScalar.eq_of_val_eq
    rw [first.sentEnd, received.advance]
  have cf := clientFields
  rw [ends] at cf
  have serverFields := loopback_echo_reached_server_initial_fields state una max recv bound quiet data
  have fields := loopback_echo_server_reply_fields serverFields received.rx received.next received.line
    received.capacity received.advance
  have sameHost : second.receivedHost =
      { first.socketsAfter.tcp.host with
        rows := loopbackTcpRowsOf
          (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
            received.rx received.next received.line) first.sent extra
        flows := received.flows } := by
    have sameTake := Result.ok_injective ((second.received received.seg received.payload).symm.trans received.take)
    exact congrArg Prod.snd sameTake
  have retainedCookie : second.socketsAfter.tcp.host.cookie_sent_at = none := by
    rw [second.readback.hostCookie, sameHost]
    exact first.readback.hostCookie.trans cookie
  have far : 0#u64 < seq.FAR := by
    change 0 < seq.FAR.val
    rw [seq.FAR_val]
    decide
  obtain ⟨hostRx, clientAcked, _, ready, hostCookie, third, clientControl⟩ :=
    bare_ip_loopback_tcp_echo_third_poll_from_client_fields_with_reply_fields second hAccepted scratch app
      serverPort clientPort serverSeq clientSeq received.next fields cf distinct listen retainedCookie
      (first.readback.now.trans now) (first.readback.changed.trans unchanged)
      (first.readback.socketConfig.trans (synced.trans first.readback.stackConfig.symm))
      (by rw [first.readback.udp]; exact udpErr) (by rw [first.readback.udp]; exact udpCount)
      (by rwa [first.readback.tcpCount]) (first.readback.pending.trans pending)
      (by
        change row.incarnation.send.iss.val < serverSeq.val
        simpa only [una] using data.reply.issBelow)
      (by change 0#u64 < row.incarnation.timers.time_wait; rw [data.reply.timeWait]; exact far)
      (by change 0#u64 < row.incarnation.timers.idle; rw [data.reply.idleTimer]; exact far)
      rto spareQuiet
  exact ⟨hostRx, clientAcked, ready, hostCookie, third, clientControl⟩

theorem loopback_echo_third_poll_from_reached_application_with_reply_fields
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {row client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient { row with settings.ack_delay_ms := 0#u64 }
      client extra clientPort serverPort clientSeq serverSeq)
    (received : LoopbackTcpEchoServerReceive first)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line) first.sent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8)
    (app : LoopbackTcpEchoServerApplication second.socketsAfter hAccepted
      (loopbackPureAckSentRow (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line)) first.sent extra scratch)
    (clientFields : LoopbackEchoClientAckRowFields first.sent clientPort serverPort
      clientSeq first.endSeq serverSeq)
    (beforeAck : LoopbackEchoClientReplyBeforeAck first.sent)
    (state : row.incarnation.state = .Established)
    (una : row.incarnation.send.una = serverSeq) (max : row.incarnation.send.max = serverSeq)
    (recv : row.incarnation.recv.next = clientSeq)
    (bound : serverSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort)
    (rto : 0#u64 < rtoMs row)
    (distinct : serverPort ≠ clientPort)
    (listen : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (cookie : ss.tcp.host.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    ∃ hostRx clientAcked,
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next serverSeq 8186#u16 ∧
      hostRx.cookie_sent_at = none ∧
      Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
        (loopbackEchoClearedReceive (loopbackPureAckSentRow
          (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
            received.rx received.next received.line))) clientAcked extra serverPort clientPort serverSeq
        received.next) ∧
      LoopbackEchoClientReplyAfterAck clientAcked := by
  obtain ⟨hostRx, opened, read, cookie, third, controls⟩ :=
    loopback_echo_third_poll_from_reached_application_with_reply_fields_core first received second hAccepted scratch app clientFields state una max recv bound quiet data rto
      distinct listen cookie now unchanged synced udpErr udpCount tcpCount pending spareQuiet
  exact ⟨hostRx, opened, read, cookie, third, controls beforeAck⟩

theorem loopback_echo_third_poll_from_reached_application
    {ifc : iface.InterfaceOf R0 MB0} {ss : AppVecSockets} {hClient : sockets.TcpHandle}
    {row client : LoopbackTcpRow} {extra : Option LoopbackTcpRow} {clientPort serverPort : U16}
    {clientSeq serverSeq : U64}
    (first : LoopbackTcpEchoFirstPoll ifc ss hClient { row with settings.ack_delay_ms := 0#u64 }
      client extra clientPort serverPort clientSeq serverSeq)
    (received : LoopbackTcpEchoServerReceive first)
    (second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
      (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line) first.sent extra)
    (hAccepted : sockets.TcpHandle) (scratch : Slice U8)
    (app : LoopbackTcpEchoServerApplication second.socketsAfter hAccepted
      (loopbackPureAckSentRow (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
        received.rx received.next received.line)) first.sent extra scratch)
    (clientFields : LoopbackEchoClientAckRowFields first.sent clientPort serverPort
      clientSeq first.endSeq serverSeq)
    (state : row.incarnation.state = .Established)
    (una : row.incarnation.send.una = serverSeq) (max : row.incarnation.send.max = serverSeq)
    (recv : row.incarnation.recv.next = clientSeq)
    (bound : serverSeq.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val)
    (quiet : LoopbackFinalAckServerQuiet row)
    (data : LoopbackFinalAckServerTimers row serverPort clientPort)
    (rto : 0#u64 < rtoMs row)
    (distinct : serverPort ≠ clientPort)
    (listen : ∀ spare, extra = some spare → spare.incarnation.state = .Listen)
    (cookie : ss.tcp.host.cookie_sent_at = none)
    (now : ifc.now = loopbackZeroInstant) (unchanged : ifc.changed = false)
    (synced : ss.config_gen = ifc.stack.config_gen)
    (udpErr : ss.udp.udp.send_error = none) (udpCount : ss.udp.count = 0#usize)
    (tcpCount : ss.tcp.count ≠ 0#usize) (pending : ss.tcp.pending = false)
    (spareQuiet : ∀ spare, extra = some spare → 0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false) :
    ∃ hostRx clientAcked,
      LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next serverSeq 8186#u16 ∧
      hostRx.cookie_sent_at = none ∧
      Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
        (loopbackEchoClearedReceive (loopbackPureAckSentRow
          (loopbackEchoReceivedRow { row with settings.ack_delay_ms := 0#u64 }
            received.rx received.next received.line))) clientAcked extra serverPort clientPort serverSeq
        received.next) := by
  obtain ⟨hostRx, opened, read, cookie, third, _⟩ :=
    loopback_echo_third_poll_from_reached_application_with_reply_fields_core first received second hAccepted scratch app clientFields state una max recv bound quiet data rto
      distinct listen cookie now unchanged synced udpErr udpCount tcpCount pending spareQuiet
  exact ⟨hostRx, opened, read, cookie, third⟩

/-- Actual third public data exchange on the full original pair. -/
theorem bare_ip_loopback_tcp_echo_third_after_established_with_reply_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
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
            ∃ app : LoopbackTcpEchoServerApplication second.socketsAfter f.server
              (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
              first.sent none scratch,
              ∃ hostRx clientAcked,
                LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next p2.synAckTx.srvNext64 8186#u16 ∧
                hostRx.cookie_sent_at = none ∧
                Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked none serverPort clientPort p2.synAckTx.srvNext64 received.next) ∧
                LoopbackEchoClientReplyAfterAck clientAcked := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, ⟨app⟩⟩ :=
    bare_ip_loopback_tcp_echo_server_app_after_established p3 p4 scratch scratchFits
  have bound : p2.synAckTx.srvNext64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [p2.synAckTx.srvNextVal, p2.synAckTx.srvIssVal, seq.CYCLE_val, seq.LIMIT_val]
    have wire := p2.synAckTx.srvIss32.hBounds
    change p2.synAckTx.srvIss32.val < 4294967296 at wire
    omega
  refine ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    loopback_echo_third_poll_from_reached_application_with_reply_fields first received second f.server scratch app
      (bare_ip_loopback_first_echo_client_ack_fields p3 first)
      (loopback_echo_first_sent_client_reply_before_ack p3.ackTx.clientFields
        (by rw [p2.cliNextVal, p2.cliIssVal, p1.synTx.issVal]) first) p4.serverState p4.serverSendUna
      p4.serverSendMax p4.serverRecvNext bound p4.serverQuiet p4.serverTimers
      p4.serverTimers.reply.rtoPositive distinct
      (by intro spare impossible; cases impossible) ?_ p3.iface3Now p3.iface3Changed
      (p4.polled.configGen.trans p3.ss3ConfigGen) ?_ ?_ ?_ p4.polled.tcpPending
      (by intro spare impossible; cases impossible)⟩
  · change p4.polled.ss4.tcp.host.cookie_sent_at = none
    rw [p4.polled.tcpHost]
    exact p4.hostCookieSentAt
  · change p4.polled.ss4.udp.udp.send_error = none
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  · change p4.polled.ss4.udp.count = 0#usize
    rw [p4.polled.udp, p3.ss3UdpCount]
  · change p4.polled.ss4.tcp.count ≠ 0#usize
    rw [p4.polled.tcpCount, p3.ss3TcpCount]
    decide

theorem bare_ip_loopback_tcp_echo_third_after_established
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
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
            ∃ app : LoopbackTcpEchoServerApplication second.socketsAfter f.server
              (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
              first.sent none scratch,
              ∃ hostRx clientAcked,
                LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next p2.synAckTx.srvNext64 8186#u16 ∧
                hostRx.cookie_sent_at = none ∧
                Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked none serverPort clientPort p2.synAckTx.srvNext64 received.next) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, _⟩ :=
    bare_ip_loopback_tcp_echo_third_after_established_with_reply_fields p3 p4 scratch scratchFits
  exact ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third⟩

section Rearmed

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}

/-- Actual third public data exchange on the live rearmed listener table. -/
theorem bare_ip_loopback_tcp_echo_third_after_rearm_with_reply_fields
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length) :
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
          ∃ second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent (some listening),
            ∃ app : LoopbackTcpEchoServerApplication second.socketsAfter handshake.fixture.server
              (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
              first.sent (some listening) scratch,
              ∃ hostRx clientAcked,
                LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next handshake.second.synAckTx.srvNext64 8186#u16 ∧
                hostRx.cookie_sent_at = none ∧
                Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked (some listening) serverPort clientPort handshake.second.synAckTx.srvNext64 received.next) ∧
                LoopbackEchoClientReplyAfterAck clientAcked := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState,
    serverRun, clientRun, socket, first, received, second, ⟨app⟩⟩ :=
    bare_ip_loopback_tcp_echo_server_app_after_rearm handshake serverNonzero distinct scratch scratchFits
  let p3 := handshake.third
  let p4 := handshake.established
  have bound : handshake.second.synAckTx.srvNext64.val + 8192 + 4 + seq.CYCLE.val < seq.LIMIT.val := by
    rw [handshake.second.synAckTx.srvNextVal, handshake.second.synAckTx.srvIssVal, seq.CYCLE_val, seq.LIMIT_val]
    have wire := handshake.second.synAckTx.srvIss32.hBounds
    change handshake.second.synAckTx.srvIss32.val < 4294967296 at wire
    omega
  have sameSeq : handshake.first.synTx.next64 = handshake.second.cliNext64 := by
    apply UScalar.eq_of_val_eq
    rw [handshake.first.synTx.nextVal, handshake.first.synTx.issVal,
      handshake.second.cliNextVal, handshake.second.cliIssVal]
  have clientFields : LoopbackEchoClientAckRowFields first.sent clientPort serverPort
      handshake.second.cliNext64 first.endSeq handshake.second.synAckTx.srvNext64 := by
    have opened := (congrArg (fun next => LoopbackClientQuietEstabFields p3.ackTx.clientQuiet
      serverPort clientPort handshake.first.synTx.iss64 next handshake.second.synAckTx.srvIss64
      handshake.second.synAckTx.srvNext64 p3.srvEdge64) sameSeq).mp p3.ackTx.clientFields
    exact loopback_echo_first_sent_client_ack_fields opened
      (by rw [p3.ackTx.clientMask]; exact p3.clientAckMask) first
  refine ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket,
    first, received, second, app,
    loopback_echo_third_poll_from_reached_application_with_reply_fields first received second handshake.fixture.server
      scratch app clientFields
      (loopback_echo_first_sent_client_reply_before_ack p3.ackTx.clientFields
        (by rw [handshake.second.cliNextVal, handshake.second.cliIssVal, handshake.first.synTx.issVal]) first) p4.serverState p4.serverSendUna p4.serverSendMax p4.serverRecvNext bound
      p4.serverQuiet handshake.serverTimers handshake.serverTimers.reply.rtoPositive distinct ?_
      continuity.hostCookieSentAt p3.iface3Now p3.iface3Changed
      (continuity.native.configGen.trans (p4.polled.configGen.trans p3.ss3ConfigGen)) ?_ ?_ ?_
      (continuity.native.tcpPending.trans p4.polled.tcpPending) ?_⟩
  · intro spare same
    cases Option.some.inj same
    exact listenState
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

theorem bare_ip_loopback_tcp_echo_third_after_rearm
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length) :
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
          ∃ second : LoopbackTcpEchoAckPoll first.ifcAfter first.socketsAfter first.frame false
            (loopbackEchoReceivedRow server received.rx received.next received.line) first.sent (some listening),
            ∃ app : LoopbackTcpEchoServerApplication second.socketsAfter handshake.fixture.server
              (loopbackPureAckSentRow (loopbackEchoReceivedRow server received.rx received.next received.line))
              first.sent (some listening) scratch,
              ∃ hostRx clientAcked,
                LoopbackEchoReceiveRowFieldsAt clientAcked clientPort serverPort received.next handshake.second.synAckTx.srvNext64 8186#u16 ∧
                hostRx.cookie_sent_at = none ∧
                Nonempty (LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked (some listening) serverPort clientPort handshake.second.synAckTx.srvNext64 received.next) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listen, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, third, _⟩ :=
    bare_ip_loopback_tcp_echo_third_after_rearm_with_reply_fields handshake serverNonzero distinct scratch scratchFits
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listen, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, third⟩

end Rearmed

#print axioms loopback_echo_third_poll_from_reached_application_with_reply_fields
#print axioms loopback_echo_third_poll_from_reached_application

#print axioms bare_ip_loopback_tcp_echo_third_after_established_with_reply_fields
#print axioms bare_ip_loopback_tcp_echo_third_after_established
#print axioms bare_ip_loopback_tcp_echo_third_after_rearm_with_reply_fields
#print axioms bare_ip_loopback_tcp_echo_third_after_rearm

end StackGlue.Poll
