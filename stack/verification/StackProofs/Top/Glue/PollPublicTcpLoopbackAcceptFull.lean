import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Ack
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

/-- Construct the public listener handoff on the full two-slot fixture.
The accepting listener loses its original socket while the same live
established handle is returned, and the entire reached stack remains intact. -/
theorem bare_ip_loopback_tcp_accept_full
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (id : U32) (tcpKey udpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort)
    (options : sockets.tcp.TcpOptions) :
    ∃ fixture : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey,
      ∃ opened : BareIpLoopbackTcpOpenedState fixture serverPort clientPort,
        ∃ first : BareIpLoopbackPoll1SynOutcome opened,
          ∃ second : BareIpLoopbackPoll2SynAckOutcome distinct first,
            ∃ third : BareIpLoopbackPoll3AckOutcome second,
              ∃ established : BareIpLoopbackTcpEstablishedOutcome third,
                let before : AppVecState 7172#usize 6000#usize BareIpLoopbackState :=
                  ⟨third.iface3, ⟨[], none⟩, established.polled.ss4⟩
                let listener : NetListenerState :=
                  ⟨id, some fixture.server, ⟨none, serverPort⟩, options⟩
                NetListenerAcceptBranch bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem listener before
                  { listener with row := none } before (.ok (some fixture.server)) := by
  obtain ⟨fixture⟩ := bare_ip_loopback_tcp_pair_fixture sources ports loopbackZeroInstant id tcpKey udpKey
  obtain ⟨opened⟩ := bare_ip_loopback_tcp_open_pair fixture serverPort clientPort serverNonzero clientNonzero
  obtain ⟨first, second, third, ⟨established⟩⟩ := bare_ip_loopback_tcp_established opened distinct
  obtain ⟨serverEntry, clientEntry, entries, tag, serverNamed, clientNamed⟩ := opened.tcpEntries
  refine ⟨fixture, opened, first, second, third, established, ?_⟩
  apply bare_ip_loopback_tcp_listener_handoff_full bareIpLoopbackDevice _ _ fixture.server
    established.server third.ackTx.clientQuiet serverEntry clientEntry rfl ?_ ?_
    established.rows ?_ serverNamed clientNamed established.serverState established.serverQuiet.sendRing
  · rw [fixture.serverEq]
  · rw [tag, fixture.serverEq]
  · rw [established.polled.tcpEntries, third.ss3TcpEntries]
    exact entries

#print axioms bare_ip_loopback_tcp_accept_full

end StackGlue.Poll
