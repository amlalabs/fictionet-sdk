import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleHandshake
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Ack
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {arenas : _root_.Link.Calls.LinkMemory.owned.Arenas}
  {ipArenas : _root_.Ip.Calls.IpMemory.owned.Arenas}

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Construct the public listener handoff on the full two-slot fixture.
The accepting listener loses its original socket while the same live
established handle is returned, and the entire reached stack remains intact. -/
theorem bare_ip_loopback_tcp_accept_full_with_allocation (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (waiting : 8 ≤ (_root_.Link.Calls.placesOf _root_.Ip.Calls.IpMemory.owned.messagesRef ipArenas.messages).length)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (options : sockets.tcp.TcpOptions) :
    ∃ fixture : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey,
      ∃ opened : BareIpLoopbackTcpOpenedState fixture serverPort clientPort,
        ∃ first : BareIpLoopbackPoll1SynOutcome opened,
          ∃ second : BareIpLoopbackPoll2SynAckOutcome distinct first,
            ∃ third : BareIpLoopbackPoll3AckOutcome second,
              ∃ established : BareIpLoopbackTcpEstablishedOutcome third,
                let before : AppVecState .owned .owned BareIpLoopbackState :=
                  ⟨loopBegun third.iface3, ⟨[], none⟩, established.polled.ss4⟩
                let listener : sockets.listener.Listening :=
                  listenerOfOne (some fixture.server) ⟨none, serverPort⟩ loopbackTcpBuffers options
                sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem before.sockets listener =
                  ok (.Ok (some fixture.server), before.sockets, listenerOfOne none ⟨none, serverPort⟩ loopbackTcpBuffers options) ∧
                (before.ifaceState = before.ifaceState ∧ before.dev = before.dev) ∧
                sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem before.sockets loopbackTcpBuffers =
                  ok (.Err (), before.sockets) := by
  obtain ⟨fixture⟩ := bare_ip_loopback_tcp_pair_fixture room ipRoom waiting sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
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
  have generation : established.polled.ss4.tcp.host.generation = 2#u64 := by
    rw [established.polled.tcpHost]
    exact established.hostGeneration
  obtain ⟨accept, same⟩ := bare_ip_loopback_tcp_listener_handoff_full
    (⟨loopBegun third.iface3, ⟨[], none⟩, established.polled.ss4⟩ : AppVecState .owned .owned BareIpLoopbackState)
    ⟨none, serverPort⟩ options fixture.server
    established.server third.ackTx.clientQuiet serverEntry clientEntry
    (by rw [fixture.serverEq]) (by rw [tag, fixture.serverEq])
    established.rows reachedEntries serverNamed clientNamed
    (opened.alone serverEntry (by rw [show opened.ssConnect.tcp.entries.val = _ from entries]; exact .head _))
    (TcpTop.names_left_of _ (by rw [generation]; decide)) established.serverState acknowledged
  exact ⟨fixture, opened, first, second, third, established, accept, same,
    loopback_add_tcp_full_of_two_named established.polled.ss4 established.server
      third.ackTx.clientQuiet serverEntry clientEntry established.rows reachedEntries serverNamed clientNamed⟩


#print axioms bare_ip_loopback_tcp_accept_full_with_allocation
end StackGlue.Poll
