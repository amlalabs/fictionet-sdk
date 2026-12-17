import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleNamed
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptRearmedEcho
import StackProofs.Top.Glue.PollPublicTcpLoopbackAcceptedIdentity

/-! # The options calls on the table whose listener listens again

The accept that rearms the listener is one sequence of native calls, so any two accounts of it reach
the same sockets. With the rows of one and the options calls of the other, the entries follow. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {id : U32}
  {tcpKey udpKey : Std.Array U8 32#usize} {serverPort clientPort : U16}

private theorem accepts_alike {before one two_ : AppVecState 7172#usize 6000#usize BareIpLoopbackState}
    {server fresh₁ fresh₂ : sockets.TcpHandle} {listener : NetListenerState}
    (first : NetListenerAcceptBranch bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off) listener before
      { listener with row := some fresh₁ } one (.ok (some server)))
    (second : NetListenerAcceptBranch bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off) listener before
      { listener with row := some fresh₂ } two_ (.ok (some server))) : one.sockets = two_.sockets := by
  generalize nextEq₁ : ({ listener with row := some fresh₁ } : NetListenerState) = next₁ at first
  generalize nextEq₂ : ({ listener with row := some fresh₂ } : NetListenerState) = next₂ at second
  cases first with
  | handoffWithRearm _ _ _ rearmed =>
    cases second with
    | handoffWithRearm _ _ _ again =>
      cases rearmed with
      | rearmed add _ opts mid listen last =>
        cases again with
        | rearmed add' _ opts' mid' listen' last' =>
          obtain ⟨same, sockets⟩ := Library.ok_pair_inj (add.symm.trans add')
          obtain rfl := core.result.Result.Ok.inj same
          rw [← sockets] at opts'
          have opened := (Library.ok_pair_inj (opts.symm.trans opts')).2
          subst mid mid' opened
          have listened := (Library.ok_pair_inj (listen.symm.trans listen')).2
          subst last last' listened
          simp only [sockets]
    | _ => cases congrArg NetListenerState.row nextEq₂
  | _ => cases congrArg NetListenerState.row nextEq₁

/-- The entries that the options calls found, with the rows as the rearm left them. -/
theorem rearmed_options (h : BareIpLoopbackThreeHandshake sources ports id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) {after : AppVecState 7172#usize 6000#usize BareIpLoopbackState}
    {fresh : sockets.TcpHandle} {listening : LoopbackTcpRow} {serverEntry : sockets.TcpEntry}
    (accept : NetListenerAcceptBranch bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off) h.listener
      h.state { h.listener with row := some fresh } after (.ok (some h.fixture.server)))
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
  obtain ⟨oldServer, oldClient, _, table⟩ := continuity.entries fresh accept
  obtain ⟨_, _, serverId, clientId⟩ := continuity.entry_identity table
  obtain ⟨after', _, listening', _, _, _, accept', _, _, _, _, rows, _⟩ :=
    bare_ip_loopback_three_tcp_rearm_with_continuity h serverNonzero
  rw [← accepts_alike accept accept'] at rows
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
      [loopbackRearmedListenerEntry fresh.tag serverPort] table rows castServer castClient serverId.tag clientId.tag
      (by rw [serverId.opened, h.established.serverQuiet.generation]) (by rw [clientId.opened, row.generation])
      (by rwa [eqServer]) (by rwa [eqClient])
      (by rw [h.established.serverState]; intro closed; cases closed)
      (by rw [row.state]; intro closed; cases closed)
      h.established.serverQuiet.owned row.owned continuity.native.tcpNow clock h.established.serverQuiet.now row.now
  have same : listening' = listening := by
    have written := (Library.ok_pair_inj (serverRun.symm.trans one)).2
    have third := congrArg (fun t : Net.TcpTable => t.host.rows.slice.val[2]?) written
    exact Option.some.inj third
  subst same
  exact ⟨oldServer, oldClient, table, serverId, clientId, serverRun, clientRun⟩

#print axioms rearmed_options

end StackGlue.Poll.TcpLoopback
