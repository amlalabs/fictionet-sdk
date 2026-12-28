import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleHandshake
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Ack
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Construct the public listener handoff on the full two-slot fixture.
The accepting listener loses its original socket while the same live
established handle is returned, and the entire reached stack remains intact. -/
theorem bare_ip_loopback_tcp_accept_full_with_allocation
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
                  ok (.Err (), before.sockets) := by
  obtain ⟨fixture⟩ := bare_ip_loopback_tcp_pair_fixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
  obtain ⟨opened⟩ := bare_ip_loopback_tcp_open_pair fixture serverPort clientPort serverNonzero clientNonzero
  obtain ⟨first, second, third, ⟨established⟩⟩ := bare_ip_loopback_tcp_established opened distinct
  obtain ⟨serverEntry, clientEntry, entries, tag, serverNamed, clientNamed⟩ := opened.tcpEntries
  have reachedEntries : established.polled.ss4.tcp.entries.slice.val = [serverEntry, clientEntry] := by
    rw [established.polled.tcpEntries, third.ss3TcpEntries]
    exact entries
  obtain ⟨began⟩ := TcpLoopback.began_two opened
  have minted := tag_of_ne_zero fixture.tagEq (by decide)
  have acknowledged := began.established_acknowledged (by rw [fixture.serverEq]; exact minted)
    (by rw [fixture.clientEq]; exact minted) first.poll1 second.poll2 third.poll3 established.polled.poll4
    ((TcpTop.row_state_some (by rw [established.rows]; exact loopbackTcpRowsOf_row0 _ _ none)).trans
      (by rw [established.serverState]; rfl))
  obtain ⟨accept, same⟩ := bare_ip_loopback_tcp_listener_handoff_full
    (⟨third.iface3, ⟨[], none⟩, established.polled.ss4⟩ : AppVecState 7172#usize standardMessages BareIpLoopbackState)
    ⟨some fixture.server, ⟨none, serverPort⟩, options⟩ fixture.server
    established.server third.ackTx.clientQuiet serverEntry clientEntry rfl ⟨serverNonzero, hopLimit⟩
    (by rw [fixture.serverEq]) (by rw [tag, fixture.serverEq])
    established.rows reachedEntries serverNamed clientNamed established.serverState acknowledged
    established.serverQuiet.sendRing
  exact ⟨fixture, opened, first, second, third, established, accept, same,
    loopback_add_tcp_full_of_two_named established.polled.ss4 established.server
      third.ackTx.clientQuiet serverEntry clientEntry established.rows reachedEntries serverNamed clientNamed⟩

/-- Construct the public listener handoff on the full two-slot fixture.
The accepting listener loses its original socket while the same live
established handle is returned, and the entire reached stack remains intact. -/
theorem bare_ip_loopback_tcp_accept_full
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
                (before.ifaceState = before.ifaceState ∧ before.dev = before.dev) := by
  obtain ⟨fixture, opened, first, second, third, established, accept, same, _⟩ :=
    bare_ip_loopback_tcp_accept_full_with_allocation sources ports ipv4Ids id tcpKey udpKey
      serverPort clientPort serverNonzero clientNonzero distinct options hopLimit
  exact ⟨fixture, opened, first, second, third, established, accept, same⟩

#print axioms bare_ip_loopback_tcp_accept_full_with_allocation
#print axioms bare_ip_loopback_tcp_accept_full

end StackGlue.Poll
