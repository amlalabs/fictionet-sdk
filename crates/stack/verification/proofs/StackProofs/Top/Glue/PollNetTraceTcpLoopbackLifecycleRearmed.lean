import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleNamed
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmedEcho
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptedIdentity
import StackProofs.Lemmas.StandardMessages

/-! # The options calls on the table whose listener listens again

The accept that rearms the listener is one sequence of native calls, so any two accounts of it reach
the same sockets. With the rows of one and the options calls of the other, the entries follow. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll.TcpLoopback

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32}
  {tcpKey udpKey : Std.Array U8 32#usize} {serverPort clientPort : U16}

private theorem accepts_alike {before one two_ : AppVecState lm 7172#usize standardMessages BareIpLoopbackState}
    {server fresh₁ fresh₂ : sockets.TcpHandle} {listener : sockets.listener.Listening}
    (first : sockets.listener.SocketSet.accept vecTcpSocketsMemory (vecUdpSocketsMemory .Off) before.sockets listener =
      ok (.Ok (some server), one.sockets, { listener with row := some fresh₁ }))
    (_firstSame : one.ifaceState = before.ifaceState ∧ one.dev = before.dev)
    (second : sockets.listener.SocketSet.accept vecTcpSocketsMemory (vecUdpSocketsMemory .Off) before.sockets listener =
      ok (.Ok (some server), two_.sockets, { listener with row := some fresh₂ }))
    (_secondSame : two_.ifaceState = before.ifaceState ∧ two_.dev = before.dev) : one.sockets = two_.sockets :=
  (Library.ok_triple_inj (first.symm.trans second)).2.1

/-- The entries that the options calls found, with the rows as the rearm left them. -/
theorem rearmed_options (h : BareIpLoopbackThreeHandshake arenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) {after : AppVecState lm 7172#usize standardMessages BareIpLoopbackState}
    {fresh : sockets.TcpHandle} {listening : LoopbackTcpRow} {serverEntry : sockets.TcpEntry}
    (accept : sockets.listener.SocketSet.accept vecTcpSocketsMemory (vecUdpSocketsMemory .Off) h.state.sockets
      h.listener = ok (.Ok (some h.fixture.server), after.sockets, { h.listener with row := some fresh }))
    (same : after.ifaceState = h.state.ifaceState ∧ after.dev = h.state.dev)
    (continuity : LoopbackReachedListenerContinuity h after listening)
    (one : sockets.tcp.TcpSockets.set_options Net.tcp after.sockets.tcp h.fixture.server loopbackEchoTcpOptions =
      ok (.Ok (), loopbackEchoOptionsWritebackOf after.sockets.tcp 0#usize serverEntry
        { h.established.server with settings.ack_delay_ms := 0#u64 } h.third.ackTx.clientQuiet (some listening))) :
    ∃ oldServer oldClient,
      after.sockets.tcp.entries.slice.val = [oldServer, oldClient, loopbackRearmedListenerEntry fresh.tag serverPort] ∧
      LoopbackTcpEntryIdentity after.sockets h.fixture.server 0#u32 1#u64 oldServer ∧
      LoopbackTcpEntryIdentity after.sockets h.fixture.client 1#u32 2#u64 oldClient ∧
      sockets.tcp.TcpSockets.set_options Net.tcp after.sockets.tcp h.fixture.server loopbackEchoTcpOptions =
        ok (.Ok (), loopbackEchoOptionsWritebackOf after.sockets.tcp 0#usize oldServer
          { h.established.server with settings.ack_delay_ms := 0#u64 } h.third.ackTx.clientQuiet (some listening)) ∧
      sockets.tcp.TcpSockets.set_options Net.tcp
        (loopbackEchoOptionsWritebackOf after.sockets.tcp 0#usize oldServer
          { h.established.server with settings.ack_delay_ms := 0#u64 } h.third.ackTx.clientQuiet (some listening))
        h.fixture.client loopbackEchoTcpOptions =
        ok (.Ok (), optionsSet after.sockets { h.established.server with settings.ack_delay_ms := 0#u64 }
          h.third.ackTx.clientQuiet { h.third.ackTx.clientQuiet with settings.ack_delay_ms := 0#u64 } (some listening)
          oldServer oldClient) := by
  obtain ⟨oldServer, oldClient, _, table⟩ := continuity.entries fresh accept same
  obtain ⟨_, _, serverId, clientId⟩ := continuity.entry_identity table
  obtain ⟨after', _, listening', _, _, _, ⟨accept', same'⟩, _, _, _, _, rows, _⟩ :=
    bare_ip_loopback_three_tcp_rearm_with_continuity h serverNonzero
  rw [← accepts_alike accept same accept' same'] at rows
  obtain ⟨openedServer, openedClient, openedEntries, _, _, _⟩ := h.opened.tcpEntries
  have eqServer : oldServer = openedServer := by
    have first := continuity.firstEntry
    rw [table, openedEntries] at first
    exact Option.some.inj first
  have eqClient : oldClient = openedClient := by
    have second := continuity.secondEntry
    rw [table, openedEntries] at second
    exact Option.some.inj second
  obtain ⟨_, _, serverSettings, clientSettings, _⟩ := h.opened.tcpEntrySettings openedServer openedClient openedEntries
  have castServer : UScalar.cast .Usize h.fixture.server.row = 0#usize := by
    rw [serverId.row]
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have castClient : UScalar.cast .Usize h.fixture.client.row = 1#usize := by
    rw [clientId.row]
    exact UScalar.eq_of_val_eq (by scalar_tac)
  have clock : after.sockets.tcp.host.clock = 0#u64 := by
    rw [continuity.native.hostClock, show h.state.sockets.tcp.host = h.established.host from h.established.polled.tcpHost]
    exact h.established.hostClock
  have row := h.third.ackTx.clientFields
  obtain ⟨serverRun, clientRun, _⟩ :=
    loopback_echo_set_options_pair_of_rows_with_server_name after.sockets.tcp h.fixture.server h.fixture.client
      h.established.server h.third.ackTx.clientQuiet (some listening') oldServer oldClient
      [loopbackRearmedListenerEntry fresh.tag serverPort] table (by
        intro entry inside
        rw [show after.sockets.tcp.entries.val = _ from table] at inside
        have before_ := h.opened.noneShown
        rw [LoopbackNoneShown, show h.opened.ssConnect.tcp.entries.val = _ from openedEntries] at before_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside before_
        rcases inside with rfl | rfl | rfl
        · exact before_ _ (.inl eqServer)
        · exact before_ _ (.inr (.inl eqClient))
        · rfl)
      rows castServer castClient serverId.tag clientId.tag
      (by rw [serverId.opened, h.established.serverQuiet.generation]) (by rw [clientId.opened, row.generation])
      (by rwa [eqServer]) (by rwa [eqClient])
      (by rw [h.established.serverState]; intro closed; cases closed)
      (by rw [row.state]; intro closed; cases closed)
      h.established.serverQuiet.owned row.owned continuity.native.tcpNow clock h.established.serverQuiet.now row.now
  have sameRow : listening' = listening := by
    have written := (Library.ok_pair_inj (serverRun.symm.trans one)).2
    have third := congrArg (fun t : Net.TcpTable => t.host.rows.slice.val[2]?) written
    exact Option.some.inj third
  subst sameRow
  exact ⟨oldServer, oldClient, table, serverId, clientId, serverRun, clientRun⟩

#print axioms rearmed_options

end StackGlue.Poll.TcpLoopback
