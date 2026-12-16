import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoThirdReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckReached

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Run both directions of the reached public echo in the full two-slot arena. -/
theorem bare_ip_loopback_tcp_echo_exchange_after_established
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    (p3 : BareIpLoopbackPoll3AckOutcome p2) (p4 : BareIpLoopbackTcpEstablishedOutcome p3)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (out : Slice U8) (outFits : 6 ≤ out.length) :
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
                ∃ third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked none serverPort clientPort p2.synAckTx.srvNext64 received.next,
                  LoopbackEchoClientReplyAfterAck clientAcked ∧
                  Nonempty (LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                    third.sent none f.client out third.endSeq) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, ⟨third⟩, clientReady⟩ :=
    bare_ip_loopback_tcp_echo_third_after_established_with_reply_fields p3 p4 scratch scratchFits
  have serverReady := bare_ip_loopback_third_echo_server_final_ack_fields p4 first received third
  refine ⟨a, b, serverRun, clientRun, socket, first, received, second, app, hostRx, clientAcked, read,
    cookie, third, clientReady,
    bare_ip_loopback_tcp_echo_fourth_fifth_after_reached_application first received second app third
      read clientReady serverReady out outFits distinct (by intro spare impossible; cases impossible)
      cookie p3.iface3Now p3.iface3Changed (p4.polled.configGen.trans p3.ss3ConfigGen) ?_ ?_ ?_
      p4.polled.tcpPending (by intro spare impossible; cases impossible)⟩
  · change p4.polled.ss4.udp.udp.send_error = none
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  · change p4.polled.ss4.udp.count = 0#usize
    rw [p4.polled.udp, p3.ss3UdpCount]
  · change p4.polled.ss4.tcp.count ≠ 0#usize
    rw [p4.polled.tcpCount, p3.ss3TcpCount]
    decide

section Rearmed

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}

/-- Run both directions of the reached public echo with the original rearmed listener. -/
theorem bare_ip_loopback_tcp_echo_exchange_after_rearm
    (handshake : BareIpLoopbackThreeHandshake sources ports id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (out : Slice U8) (outFits : 6 ≤ out.length) :
    ∃ (after : AppVecState 7172#usize 6000#usize BareIpLoopbackState)
      (fresh : sockets.TcpHandle) (listening : LoopbackTcpRow) (serverEntry clientEntry : sockets.TcpEntry),
      NetListenerAcceptBranch bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
        handshake.listener handshake.state { handshake.listener with row := some fresh }
        after (.ok (some handshake.fixture.server)) ∧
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
                ∃ third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked (some listening) serverPort clientPort handshake.second.synAckTx.srvNext64 received.next,
                  LoopbackEchoClientReplyAfterAck clientAcked ∧
                  Nonempty (LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                    third.sent (some listening) handshake.fixture.client out third.endSeq) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, ⟨third⟩, clientReady⟩ :=
    bare_ip_loopback_tcp_echo_third_after_rearm_with_reply_fields handshake serverNonzero distinct scratch scratchFits
  let p3 := handshake.third
  let p4 := handshake.established
  have serverReady := bare_ip_loopback_three_third_echo_server_final_ack_fields p4
    handshake.serverTimers first received third
  refine ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, third, clientReady,
    bare_ip_loopback_tcp_echo_fourth_fifth_after_reached_application first received second app third
      read clientReady serverReady out outFits distinct ?_ cookie p3.iface3Now p3.iface3Changed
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

end Rearmed

#print axioms bare_ip_loopback_tcp_echo_exchange_after_established
#print axioms bare_ip_loopback_tcp_echo_exchange_after_rearm

end StackGlue.Poll
