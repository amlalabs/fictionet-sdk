import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptFull
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoExchangeReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedComplete
import StackProofs.Top.Glue.PollPublicTcpLoopbackRearmedListenerReports
import StackProofs.Lemmas.StandardMessages

/-! Both concrete native fixtures, through whole echo and full close with slot reuse. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {serverPort clientPort : U16}

theorem bare_ip_loopback_tcp_echo_exchange_after_established_with_close_reuse
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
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
                  ∃ echo : LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                    third.sent none f.client out third.endSeq,
                    ∃ two : LoopbackTcpEchoFirstTwoClose echo,
                      ∃ release : LoopbackTcpEchoAcceptedRelease two f.server,
                        Nonempty (LoopbackTcpReleasedFixturePlan release none) ∧
                        Nonempty (LoopbackTcpReleasedCloseRun (spare := none) release) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app, hostRx, clientAcked,
    read, cookie, third, clientReady, echo, two, release, ⟨plan⟩⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_established_with_release_plan p3 p4 scratch scratchFits out outFits
  have serverReady := bare_ip_loopback_third_echo_server_final_ack_fields p4 first received third
  have tag : f.server.tag ≠ 0#u64 := by
    rw [f.serverEq]
    exact tag_of_ne_zero f.tagEq (by decide)
  have run := release.complete (spare := none) plan serverReady distinct tag
    (bare_ip_loopback_two_third_fin_bound p2 third)
    (by intro row absent; cases absent) (by intro row absent; cases absent)
  exact ⟨a, b, serverRun, clientRun, socket, first, received, second, app, hostRx, clientAcked,
    read, cookie, third, clientReady, echo, two, release, ⟨plan⟩, run⟩

#print axioms bare_ip_loopback_tcp_echo_exchange_after_established_with_close_reuse

theorem bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_reuse
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (out : Slice U8) (outFits : 6 ≤ out.length) :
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
                ∃ third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                  (loopbackEchoClearedReceive (loopbackPureAckSentRow
                    (loopbackEchoReceivedRow server received.rx received.next received.line)))
                  clientAcked (some listening) serverPort clientPort handshake.second.synAckTx.srvNext64 received.next,
                  LoopbackEchoClientReplyAfterAck clientAcked ∧
                  ∃ echo : LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                    third.sent (some listening) handshake.fixture.client out third.endSeq,
                    ∃ two : LoopbackTcpEchoFirstTwoClose echo,
                      ∃ release : LoopbackTcpEchoAcceptedRelease two handshake.fixture.server,
                        Nonempty (LoopbackTcpReleasedFixturePlan release (some (loopbackRearmedListenerEntry fresh.tag serverPort))) ∧
                        Nonempty (LoopbackTcpReleasedCloseRun
                          (spare := some (listening, loopbackRearmedListenerEntry fresh.tag serverPort)) release) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, third, clientReady,
    echo, two, release, ⟨plan⟩⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release_plan handshake serverNonzero distinct scratch scratchFits out outFits
  have serverReady := bare_ip_loopback_three_third_echo_server_final_ack_fields handshake.established
    handshake.serverTimers first received third
  have tag : handshake.fixture.server.tag ≠ 0#u64 := by
    rw [handshake.fixture.serverEq]
    exact tag_of_ne_zero handshake.fixture.tagEq (by decide)
  have run := release.complete
    (spare := some (listening, loopbackRearmedListenerEntry fresh.tag serverPort)) plan serverReady distinct tag
    (bare_ip_loopback_three_third_fin_bound handshake third)
    (by intro row found; cases Option.some.inj found; exact listenState)
    (by intro row found; cases Option.some.inj found; exact continuity.listening_reports_not_pending)
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, third, clientReady,
    echo, two, release, ⟨plan⟩, run⟩

#print axioms bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_reuse

/-- Construct the actual full listener fixture and follow its native accepted handle through reuse. -/
theorem bare_ip_loopback_tcp_full_listener_echo_close_reuse
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (options : sockets.tcp.TcpOptions) (hopLimit : options.hop_limit ≠ some 0#u8)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (out : Slice U8) (outFits : 6 ≤ out.length) :
    ∃ f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey,
      ∃ opened : BareIpLoopbackTcpOpenedState f serverPort clientPort,
        ∃ p1 : BareIpLoopbackPoll1SynOutcome opened,
          ∃ p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1,
            ∃ p3 : BareIpLoopbackPoll3AckOutcome p2,
              ∃ p4 : BareIpLoopbackTcpEstablishedOutcome p3,
                let before : AppVecState 7172#usize standardMessages BareIpLoopbackState :=
                  ⟨p3.iface3, ⟨[], none⟩, p4.polled.ss4⟩
                let listener : sockets.listener.Listening :=
                  ⟨some f.server, ⟨none, serverPort⟩, options⟩
                (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem before.sockets listener =
                  ok (.Ok (some f.server), before.sockets, { listener with row := none }) ∧
                  (before.ifaceState = before.ifaceState ∧ before.dev = before.dev)) ∧
                sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem before.sockets =
                  ok (.Err (), before.sockets) ∧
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
                              ∃ echo : LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                                third.sent none f.client out third.endSeq,
                                ∃ two : LoopbackTcpEchoFirstTwoClose echo,
                                  ∃ release : LoopbackTcpEchoAcceptedRelease two f.server,
                                    Nonempty (LoopbackTcpReleasedFixturePlan release none) ∧
                                    Nonempty (LoopbackTcpReleasedCloseRun (spare := none) release) := by
  obtain ⟨f, opened, p1, p2, p3, p4, accepted, same, full⟩ :=
    bare_ip_loopback_tcp_accept_full_with_allocation sources ports ipv4Ids id tcpKey udpKey
      serverPort clientPort serverNonzero clientNonzero distinct options hopLimit
  exact ⟨f, opened, p1, p2, p3, p4, ⟨accepted, same⟩, full,
    bare_ip_loopback_tcp_echo_exchange_after_established_with_close_reuse p3 p4 scratch scratchFits out outFits⟩

#print axioms bare_ip_loopback_tcp_full_listener_echo_close_reuse

/-- Construct the three-slot fixture and follow its native rearm, echo, close and allocation. -/
theorem bare_ip_loopback_tcp_rearmed_listener_echo_close_reuse
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (scratch : Slice U8) (scratchFits : 6 ≤ scratch.length)
    (out : Slice U8) (outFits : 6 ≤ out.length) :
    ∃ handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort,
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
                  ∃ third : LoopbackTcpEchoThirdPoll second.ifcAfter app.consumed second.frame hostRx
                    (loopbackEchoClearedReceive (loopbackPureAckSentRow
                      (loopbackEchoReceivedRow server received.rx received.next received.line)))
                    clientAcked (some listening) serverPort clientPort handshake.second.synAckTx.srvNext64 received.next,
                    LoopbackEchoClientReplyAfterAck clientAcked ∧
                    ∃ echo : LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                      third.sent (some listening) handshake.fixture.client out third.endSeq,
                      ∃ two : LoopbackTcpEchoFirstTwoClose echo,
                        ∃ release : LoopbackTcpEchoAcceptedRelease two handshake.fixture.server,
                          Nonempty (LoopbackTcpReleasedFixturePlan release (some (loopbackRearmedListenerEntry fresh.tag serverPort))) ∧
                          Nonempty (LoopbackTcpReleasedCloseRun
                            (spare := some (listening, loopbackRearmedListenerEntry fresh.tag serverPort)) release) := by
  obtain ⟨handshake⟩ := bare_ip_loopback_three_tcp_established sources ports ipv4Ids id tcpKey udpKey
    serverPort clientPort serverNonzero clientNonzero distinct
  exact ⟨handshake, bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_reuse handshake serverNonzero distinct scratch scratchFits out outFits⟩

#print axioms bare_ip_loopback_tcp_rearmed_listener_echo_close_reuse

end StackGlue.Poll
