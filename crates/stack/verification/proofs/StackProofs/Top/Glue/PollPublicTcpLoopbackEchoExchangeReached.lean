import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleasedPlan
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoOptionsTable
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReleaseReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinAfterEcho
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoThirdReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFourthFifthReached
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckReached
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Run both echo directions and the first two close polls in the full two-slot arena. -/
theorem bare_ip_loopback_tcp_echo_exchange_after_established_with_release_plan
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
                        Nonempty (LoopbackTcpReleasedFixturePlan release none) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, ⟨third⟩, clientReady⟩ :=
    bare_ip_loopback_tcp_echo_third_after_established_with_reply_fields p3 p4 scratch scratchFits
  have serverReady := bare_ip_loopback_third_echo_server_final_ack_fields p4 first received third
  have noError : p4.polled.ss4.udp.udp.send_error = none := by
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  have udpEmpty : p4.polled.ss4.udp.count = 0#usize := by
    rw [p4.polled.udp, p3.ss3UdpCount]
  have tcpPresent : p4.polled.ss4.tcp.count ≠ 0#usize := by
    rw [p4.polled.tcpCount, p3.ss3TcpCount]
    decide
  obtain ⟨echo⟩ :=
    bare_ip_loopback_tcp_echo_fourth_fifth_after_reached_application first socket.noneShown received second app
      third
      read clientReady serverReady out outFits distinct (by intro spare impossible; cases impossible)
      cookie p3.iface3Now p3.iface3Changed (p4.polled.configGen.trans p3.ss3ConfigGen)
      noError udpEmpty tcpPresent p4.polled.tcpPending (by intro spare impossible; cases impossible)
  have fin := bare_ip_loopback_third_echo_server_fin_fields p4 first received third
  obtain ⟨two⟩ := echo.firstTwoClose serverReady fin
  have appEntries : app.consumed.tcp.entries = second.socketsAfter.tcp.entries := by
    rw [app.consumedState]
  have entries := echo.fifth.readback.tcpEntries.trans (echo.app.entries.trans
    (echo.fourth.readback.tcpEntries.trans (third.readback.tcpEntries.trans
      (appEntries.trans (second.readback.tcpEntries.trans first.readback.tcpEntries)))))
  have named : LoopbackEchoServerName echo.fifth.socketsAfter.tcp f.server third.sent.generation := by
    rw [third.sentPreserved.rowGeneration]
    exact ⟨row_of_of_same_entries entries socket.row, recv_name_of_same_entries entries socket.recvName,
      socket.noneShown.of_same entries⟩
  have owned : third.sent.orphaned = false := by
    rw [third.sentPreserved.orphaned]
    exact p4.serverQuiet.owned
  have tag : f.server.tag ≠ 0#u64 := by
    rw [f.serverEq]
    exact tag_of_ne_zero f.tagEq (by decide)
  obtain ⟨release⟩ := two.releaseAccepted f.server tag owned named
  obtain ⟨oldServer, oldClient, table, _, _, serverId, clientId⟩ := p4.entry_identity
  obtain ⟨both, _, fits, tagOf, clientNamed, clientTag⟩ :=
    loopback_echo_options_pair_table p4.polled.ss4 f.server f.client
      _ _ _ none a b oldServer oldClient none table serverId clientId serverRun clientRun
  have fifthEntries := (congrArg (fun e : alloc.vec.Vec sockets.TcpEntry => e.slice.val) entries).trans both
  have appSet : app.consumed.tcp.set = second.socketsAfter.tcp.set := by rw [app.consumedState]
  have echoSet := echo.fifth.readback.tcpSet.trans (echo.app.set.trans
    (echo.fourth.readback.tcpSet.trans (third.readback.tcpSet.trans
      (appSet.trans (second.readback.tcpSet.trans first.readback.tcpSet)))))
  have actualTag : sockets.tag_of echo.fifth.socketsAfter.tcp.set
      ({ a with settings := sockets.tcp.Settings.OPENED } : sockets.TcpEntry).generation = ok f.server.tag := by
    rw [echoSet]
    exact tagOf
  have count : echo.fifth.socketsAfter.tcp.count.val = 2 + (none : Option sockets.TcpEntry).toList.length := by
    change echo.fifth.socketsAfter.tcp.count.val = 2
    rw [echo.fifth.readback.tcpCount, echo.app.count, echo.fourth.readback.tcpCount,
      third.readback.tcpCount, app.consumedState]
    change second.socketsAfter.tcp.count.val = _
    rw [second.readback.tcpCount, first.readback.tcpCount]
    change p4.polled.ss4.tcp.count.val = 2
    rw [p4.polled.tcpCount, p3.ss3TcpCount]
    rfl
  have plan := release.fixturePlan
    { a with settings := sockets.tcp.Settings.OPENED }
    { b with settings := sockets.tcp.Settings.OPENED } none
    fifthEntries count fits actualTag serverId.row clientId.row clientNamed clientTag.symm rfl (by intro e impossible; cases impossible)
  exact ⟨a, b, serverRun, clientRun, socket, first, received, second, app, hostRx, clientAcked, read,
    cookie, third, clientReady, echo, two, release, plan⟩

theorem bare_ip_loopback_tcp_echo_exchange_after_established_with_release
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
                      Nonempty (LoopbackTcpEchoAcceptedRelease two f.server) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, two, release, _⟩ := bare_ip_loopback_tcp_echo_exchange_after_established_with_release_plan p3 p4 scratch scratchFits out outFits
  exact ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, two, ⟨release⟩⟩

theorem bare_ip_loopback_tcp_echo_exchange_after_established_with_close_pair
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
                    Nonempty (LoopbackTcpEchoFirstTwoClose echo) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, two, _⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_established_with_release p3 p4 scratch scratchFits out outFits
  exact ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, ⟨two⟩⟩

theorem bare_ip_loopback_tcp_echo_exchange_after_established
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
                  Nonempty (LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                    third.sent none f.client out third.endSeq) := by
  obtain ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, _⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_established_with_close_pair p3 p4 scratch scratchFits out outFits
  exact ⟨a, b, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, ⟨echo⟩⟩

section Rearmed

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
  {id : U32} {tcpKey udpKey : Array U8 32#usize} {serverPort clientPort : U16}

/-- Run both echo directions and the first two close polls with the original rearmed listener. -/
theorem bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release_plan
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
                        Nonempty (LoopbackTcpReleasedFixturePlan release (some (loopbackRearmedListenerEntry fresh.tag serverPort))) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, ⟨third⟩, clientReady⟩ :=
    bare_ip_loopback_tcp_echo_third_after_rearm_with_reply_fields handshake serverNonzero distinct scratch scratchFits
  let p3 := handshake.third
  let p4 := handshake.established
  have serverReady := bare_ip_loopback_three_third_echo_server_final_ack_fields p4
    handshake.serverTimers first received third
  have spareListen : ∀ spare, some listening = some spare → spare.incarnation.state = .Listen := by
    intro spare same
    cases Option.some.inj same
    exact listenState
  have noError : after.sockets.udp.udp.send_error = none := by
    rw [continuity.native.udp]
    change p4.polled.ss4.udp.udp.send_error = none
    rw [p4.polled.udp, p3.ss3UdpSendErr]
  have udpEmpty : after.sockets.udp.count = 0#usize := by
    rw [continuity.native.udp]
    change p4.polled.ss4.udp.count = 0#usize
    rw [p4.polled.udp, p3.ss3UdpCount]
  have tcpPresent : after.sockets.tcp.count ≠ 0#usize := by
    rw [continuity.tcpCount]
    decide
  have spareQuiet : ∀ spare, some listening = some spare →
      0#u64 < spare.incarnation.timers.wake ∧ spare.owes = false := by
    intro spare same
    cases Option.some.inj same
    exact ⟨continuity.listeningWakePositive, continuity.listeningOwesNothing⟩
  obtain ⟨echo⟩ :=
    bare_ip_loopback_tcp_echo_fourth_fifth_after_reached_application first socket.noneShown received second app
      third
      read clientReady serverReady out outFits distinct spareListen cookie p3.iface3Now p3.iface3Changed
      (continuity.native.configGen.trans (p4.polled.configGen.trans p3.ss3ConfigGen))
      noError udpEmpty tcpPresent (continuity.native.tcpPending.trans p4.polled.tcpPending) spareQuiet
  have fin := bare_ip_loopback_three_third_echo_server_fin_fields p4 handshake.serverTimers first received third
  obtain ⟨two⟩ := echo.firstTwoClose serverReady fin
  have appEntries : app.consumed.tcp.entries = second.socketsAfter.tcp.entries := by
    rw [app.consumedState]
  have entries := echo.fifth.readback.tcpEntries.trans (echo.app.entries.trans
    (echo.fourth.readback.tcpEntries.trans (third.readback.tcpEntries.trans
      (appEntries.trans (second.readback.tcpEntries.trans first.readback.tcpEntries)))))
  have named : LoopbackEchoServerName echo.fifth.socketsAfter.tcp handshake.fixture.server third.sent.generation := by
    rw [third.sentPreserved.rowGeneration]
    exact ⟨row_of_of_same_entries entries socket.row, recv_name_of_same_entries entries socket.recvName,
      socket.noneShown.of_same entries⟩
  have owned : third.sent.orphaned = false := by
    rw [third.sentPreserved.orphaned]
    exact p4.serverQuiet.owned
  have tag : handshake.fixture.server.tag ≠ 0#u64 := by
    rw [handshake.fixture.serverEq]
    exact tag_of_ne_zero handshake.fixture.tagEq (by decide)
  obtain ⟨release⟩ := two.releaseAccepted handshake.fixture.server tag owned named
  obtain ⟨oldServer, oldClient, _, table⟩ := continuity.entries fresh accepted.1 accepted.2
  obtain ⟨_, _, serverId, clientId⟩ := continuity.entry_identity table
  obtain ⟨both, _, fits, tagOf, clientNamed, clientTag⟩ :=
    loopback_echo_options_pair_table after.sockets handshake.fixture.server handshake.fixture.client
      _ _ _ (some listening) a b oldServer oldClient (some (loopbackRearmedListenerEntry fresh.tag serverPort)) table serverId clientId serverRun clientRun
  have fifthEntries := (congrArg (fun e : alloc.vec.Vec sockets.TcpEntry => e.slice.val) entries).trans both
  have appSet : app.consumed.tcp.set = second.socketsAfter.tcp.set := by rw [app.consumedState]
  have echoSet := echo.fifth.readback.tcpSet.trans (echo.app.set.trans
    (echo.fourth.readback.tcpSet.trans (third.readback.tcpSet.trans
      (appSet.trans (second.readback.tcpSet.trans first.readback.tcpSet)))))
  have actualTag : sockets.tag_of echo.fifth.socketsAfter.tcp.set
      ({ a with settings := sockets.tcp.Settings.OPENED } : sockets.TcpEntry).generation = ok handshake.fixture.server.tag := by
    rw [echoSet]
    exact tagOf
  have count : echo.fifth.socketsAfter.tcp.count.val = 2 + ((some (loopbackRearmedListenerEntry fresh.tag serverPort)) : Option sockets.TcpEntry).toList.length := by
    change echo.fifth.socketsAfter.tcp.count.val = 3
    rw [echo.fifth.readback.tcpCount, echo.app.count, echo.fourth.readback.tcpCount,
      third.readback.tcpCount, app.consumedState]
    change second.socketsAfter.tcp.count.val = _
    rw [second.readback.tcpCount, first.readback.tcpCount]
    change after.sockets.tcp.count.val = 3
    rw [continuity.tcpCount]
    rfl
  have plan := release.fixturePlan
    { a with settings := sockets.tcp.Settings.OPENED }
    { b with settings := sockets.tcp.Settings.OPENED } (some (loopbackRearmedListenerEntry fresh.tag serverPort))
    fifthEntries count fits actualTag serverId.row clientId.row clientNamed clientTag.symm rfl (by
      intro e found
      have same := Option.some.inj found
      subst e
      intro impossible
      cases impossible)
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun,
    socket, first, received, second, app, hostRx, clientAcked, read, cookie, third, clientReady,
    echo, two, release, plan⟩

theorem bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release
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
                      Nonempty (LoopbackTcpEchoAcceptedRelease two handshake.fixture.server) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, two, release, _⟩ := bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release_plan handshake serverNonzero distinct scratch scratchFits out outFits
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, two, ⟨release⟩⟩

theorem bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_pair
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
                    Nonempty (LoopbackTcpEchoFirstTwoClose echo) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, two, _⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release handshake serverNonzero distinct scratch scratchFits out outFits
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, ⟨two⟩⟩

theorem bare_ip_loopback_tcp_echo_exchange_after_rearm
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
                  Nonempty (LoopbackTcpEchoFourthFifth third.ifcAfter third.socketsAfter third.frame
                    third.sent (some listening) handshake.fixture.client out third.endSeq) := by
  obtain ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, echo, _⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_pair handshake serverNonzero distinct scratch scratchFits out outFits
  exact ⟨after, fresh, listening, a, b, accepted, continuity, listenState, serverRun, clientRun, socket, first, received, second, app,
    hostRx, clientAcked, read, cookie, third, clientReady, ⟨echo⟩⟩

end Rearmed

#print axioms bare_ip_loopback_tcp_echo_exchange_after_established_with_release_plan
#print axioms bare_ip_loopback_tcp_echo_exchange_after_established_with_release
#print axioms bare_ip_loopback_tcp_echo_exchange_after_established_with_close_pair
#print axioms bare_ip_loopback_tcp_echo_exchange_after_established
#print axioms bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release_plan
#print axioms bare_ip_loopback_tcp_echo_exchange_after_rearm_with_release
#print axioms bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_pair
#print axioms bare_ip_loopback_tcp_echo_exchange_after_rearm

end StackGlue.Poll
