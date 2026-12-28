import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptFull
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoFirstReached
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- A full two-slot listener hands its native accepted socket to the echo
operation. The first six-byte request is emitted on the same reached fixture. -/
theorem bare_ip_loopback_tcp_accept_full_then_first_echo
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (options : sockets.tcp.TcpOptions) (hopLimit : options.hop_limit ≠ some 0#u8) :
    ∃ fixture : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey,
      ∃ opened : BareIpLoopbackTcpOpenedState fixture serverPort clientPort,
        ∃ first : BareIpLoopbackPoll1SynOutcome opened,
          ∃ second : BareIpLoopbackPoll2SynAckOutcome distinct first,
            ∃ third : BareIpLoopbackPoll3AckOutcome second,
              ∃ established : BareIpLoopbackTcpEstablishedOutcome third,
                let before : AppVecState 7172#usize standardMessages BareIpLoopbackState :=
                  ⟨third.iface3, ⟨[], none⟩, established.polled.ss4⟩
                let listener : sockets.listener.Listening :=
                  ⟨some fixture.server, ⟨none, serverPort⟩, options⟩
                sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem before.sockets listener =
                  ok (.Ok (some fixture.server), before.sockets, { listener with row := none }) ∧
                (before.ifaceState = before.ifaceState ∧ before.dev = before.dev) ∧
                sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem before.sockets =
                  ok (.Err (), before.sockets) ∧
                ∃ serverEntry clientEntry : sockets.TcpEntry,
                  let server := { established.server with settings.ack_delay_ms := 0#u64 }
                  let client := { third.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 }
                  let serverSet := loopbackEchoOptionsWriteback before.sockets.tcp 0#usize serverEntry
                    server third.ackTx.clientQuiet
                  let bothSet := loopbackEchoOptionsWriteback serverSet 1#usize clientEntry server client
                  sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory before.sockets.tcp fixture.server
                    loopbackEchoTcpOptions = ok (.Ok (), serverSet) ∧
                  sockets.tcp.TcpSockets.set_options vecTcpSocketsMemory serverSet fixture.client
                    loopbackEchoTcpOptions = ok (.Ok (), bothSet) ∧
                  Nonempty (LoopbackTcpEchoFirstPoll third.iface3 { before.sockets with tcp := bothSet }
                    fixture.client server client none clientPort serverPort second.cliNext64
                    second.synAckTx.srvNext64) := by
  obtain ⟨fixture, opened, first, second, third, established, accepted, same, full⟩ :=
    bare_ip_loopback_tcp_accept_full_with_allocation sources ports ipv4Ids id tcpKey udpKey
      serverPort clientPort serverNonzero clientNonzero distinct options hopLimit
  exact ⟨fixture, opened, first, second, third, established, accepted, same, full,
    bare_ip_loopback_tcp_echo_first_after_established third established⟩

#print axioms bare_ip_loopback_tcp_accept_full_then_first_echo

end StackGlue.Poll
