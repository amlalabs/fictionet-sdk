import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleHandshake
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Three
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff
import StackProofs.Lemmas.StandardMessages

/-! # Four actual bare-IP TCP polls followed by native listener rearm -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {serverPort clientPort : U16}

structure BareIpLoopbackThreeHandshake
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (serverPort clientPort : U16) where
  fixture : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
  opened : BareIpLoopbackTcpThreeOpenedState fixture serverPort clientPort
  first : BareIpLoopbackThreePoll1Outcome opened
  second : BareIpLoopbackThreePoll2Outcome first
  third : BareIpLoopbackThreePoll3Outcome second
  established : BareIpLoopbackThreeTcpEstablishedOutcome third
  serverTimers : LoopbackFinalAckServerTimers established.server serverPort clientPort

/-- Construct the actual arena and execute four consecutive public polls on
the same reached bare-IP loopback states and exact queued frames. -/
theorem bare_ip_loopback_three_tcp_established
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (serverPort clientPort : U16)
    (serverNonzero : serverPort ≠ 0#u16) (clientNonzero : clientPort ≠ 0#u16)
    (distinct : serverPort ≠ clientPort) :
    Nonempty (BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort) := by
  obtain ⟨fixture, opened, wake, ⟨first⟩⟩ :=
    bare_ip_loopback_three_tcp_construct_poll1 sources ports ipv4Ids id tcpKey udpKey serverPort clientPort
      serverNonzero clientNonzero
  obtain ⟨second, fields, early, keepAlive, storage⟩ :=
    bare_ip_loopback_three_tcp_poll2 first distinct wake
  obtain ⟨third⟩ := bare_ip_loopback_three_tcp_poll3 second distinct wake
  obtain ⟨established, timers⟩ :=
    bare_ip_loopback_three_tcp_poll4_with_timers third distinct wake fields storage early keepAlive
  exact ⟨⟨fixture, opened, first, second, third, established, timers⟩⟩

def BareIpLoopbackThreeHandshake.state
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort) :
    AppVecState 7172#usize standardMessages BareIpLoopbackState :=
  ⟨handshake.third.iface3, ⟨[], none⟩, handshake.established.polled.ss4⟩

def BareIpLoopbackThreeHandshake.listener
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort) :
    sockets.listener.Listening :=
  ⟨some handshake.fixture.server, ⟨none, serverPort⟩, loopbackListenerTcpOptions⟩

private theorem three_fixture_spare_send_ring
    (fixture : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey) :
    RingWf (bufLaw vecTcpStorageLaws) fixture.closedRow.send_buffer := by
  have view : (bufLaw vecTcpStorageLaws).view fixture.closedRow.send_buffer.storage =
      fixture.closedRow.send_buffer.storage.slice :=
    (Result.ok_injective ((bufLaw vecTcpStorageLaws).as_ref fixture.closedRow.send_buffer.storage)).symm
  unfold RingWf
  rw [view, fixture.closedSendBuf, loopback_tcp_buf_len, fixture.closedSendLen, fixture.closedSendStart]
  scalar_tac

private theorem three_open_client_entry_tag
    {fixture : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    (opened : BareIpLoopbackTcpThreeOpenedState fixture serverPort clientPort)
    (first second : sockets.TcpEntry)
    (entries : opened.ssConnect.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY]) :
    second.tag = fixture.client.tag := by
  have found := opened.rowOfClient
  unfold sockets.tcp.TcpSockets.row_of at found
  simp only [lift, Std.bind_ok] at found
  have readEntry : vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref
      opened.ssConnect.tcp.entries = ok opened.ssConnect.tcp.entries.slice := rfl
  rw [readEntry, Std.bind_ok] at found
  simp only [core.slice.Slice.get, core.slice.index.Usize.get, Std.bind_ok] at found
  have index : UScalar.cast .Usize fixture.client.row = 1#usize := by
    rw [fixture.clientEq]
    change UScalar.cast .Usize 1#u32 = 1#usize
    exact UScalar.eq_of_val_eq (by scalar_tac)
  rw [index] at found
  have entry : opened.ssConnect.tcp.entries.slice[1#usize]? = some second := by
    change opened.ssConnect.tcp.entries.slice.val[1]? = _
    rw [entries]
    rfl
  rw [entry] at found
  change (if second.tag = fixture.client.tag then _ else _) = _ at found
  by_contra noTag
  rw [ite_eq_right noTag] at found
  cases Result.ok_injective found

private theorem rearmed_accept_added_handle
    {handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort}
    {after : AppVecState 7172#usize standardMessages BareIpLoopbackState} {fresh : sockets.TcpHandle}
    (accepted : sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
      handshake.listener =
      ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }))
    (_same : after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev) :
    ∃ added, sockets.SocketSet.add_tcp vecTcpSocketsMemory udpSockMem handshake.state.sockets =
      ok (.Ok fresh, added) := by
  have arm := accept_run accepted
  generalize keptEq : ({ handshake.listener with row := some fresh } : sockets.listener.Listening) = kept at arm
  generalize answerEq : (core.result.Result.Ok (some handshake.fixture.server) :
    core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) = answer at arm
  generalize after.sockets = ss' at arm
  cases arm with
  | handover _ _ _ _ _ run =>
    have rowEq := congrArg sockets.listener.Listening.row keptEq
    cases run with
    | listening _ add _ _ =>
      cases rowEq
      exact ⟨_, add⟩
    | noName | full => cases rowEq
  | _ => simp_all

/-- Readback relative to the actual completed four-poll fixture, including the
two complete socket entries retained from the native open and a quiet fresh
listener. -/
structure LoopbackReachedListenerContinuity
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (after : AppVecState 7172#usize standardMessages BareIpLoopbackState) (listening : LoopbackTcpRow) : Prop where
  native : LoopbackListenerRearmContinuity handshake.state after handshake.fixture.closedRow listening
  firstEntry : after.sockets.tcp.entries.slice.val[0]? = handshake.opened.ssConnect.tcp.entries.slice.val[0]?
  secondEntry : after.sockets.tcp.entries.slice.val[1]? = handshake.opened.ssConnect.tcp.entries.slice.val[1]?
  listeningWakePositive : listening.incarnation.timers.wake > 0#u64
  listeningOwesNothing : listening.owes = false
  hostCookieSentAt : after.sockets.tcp.host.cookie_sent_at = none
  tcpCount : after.sockets.tcp.count = 3#usize
  entries : ∀ (fresh : sockets.TcpHandle),
    sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
      handshake.listener =
      ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) →
    (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev) →
    ∃ first second : sockets.TcpEntry,
      handshake.state.sockets.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] ∧
      after.sockets.tcp.entries.slice.val =
        [first, second, loopbackRearmedListenerEntry fresh.tag serverPort]

/-- Accept on the actual fourth-poll state and install a fresh listener in
the original spare slot. The result retains the original live server and
client rows, and exposes the new listener's native status. -/
theorem bare_ip_loopback_three_tcp_rearm_with_continuity
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) :
    ∃ (after : AppVecState 7172#usize standardMessages BareIpLoopbackState) (fresh : sockets.TcpHandle)
      (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus) (first second : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
        (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev)) ∧
      fresh.row = 2#u32 ∧ fresh ≠ handshake.fixture.server ∧ fresh ≠ handshake.fixture.client ∧
      sockets.tag_of handshake.state.sockets.tcp.set 1#u32 = ok fresh.tag ∧
      after.sockets.tcp.host.rows =
        loopbackThreeTcpRows handshake.established.server handshake.third.ackTx.clientQuiet listening ∧
      after.sockets.tcp.entries.slice.val =
        [first, second, loopbackRearmedListenerEntry fresh.tag serverPort] ∧
      after.sockets.tcp.host.generation = 3#u64 ∧ after.sockets.tcp.count = 3#usize ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.server =
        ok (.Ok 0#usize) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.client =
        ok (.Ok 1#usize) ∧
      listening.incarnation.state = .Listen ∧ listening.listener_port = some serverPort ∧
      listening.generation = 3#u64 ∧ listening.settings.ack_delay_ms = 10#u64 ∧
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory after.sockets.tcp fresh = ok (.Ok status) ∧
      status.state = .Listen ∧ LoopbackReachedListenerContinuity handshake after listening := by
  let fixture := handshake.fixture
  let opened := handshake.opened
  let established := handshake.established
  obtain ⟨first, second, entries, serverTag, firstNamed, secondNamed⟩ := opened.tcpEntries
  have actualEntries : handshake.state.sockets.tcp.entries.slice.val =
      [first, second, sockets.TcpEntry.EMPTY] := by
    change established.polled.ss4.tcp.entries.slice.val = _
    rw [established.polled.tcpEntries, handshake.third.ss3TcpEntries]
    exact entries
  have serverIndex : fixture.server.row = 0#u32 := by rw [fixture.serverEq]
  have clientIndex : fixture.client.row = 1#u32 := by rw [fixture.clientEq]
  have actualServerTag : first.tag = fixture.server.tag := by rw [serverTag, fixture.serverEq]
  have clientTag := three_open_client_entry_tag opened first second entries
  have actualClock : handshake.state.sockets.tcp.host.clock = 0#u64 := by
    change established.polled.ss4.tcp.host.clock = _
    rw [established.polled.tcpHost]
    exact established.hostClock
  have actualGeneration : handshake.state.sockets.tcp.host.generation = 2#u64 := by
    change established.polled.ss4.tcp.host.generation = _
    rw [established.polled.tcpHost]
    exact established.hostGeneration
  have actualCount : handshake.state.sockets.tcp.count = 2#usize := by
    change established.polled.ss4.tcp.count = _
    rw [established.polled.tcpCount]
    exact handshake.third.ss3TcpCount
  obtain ⟨began⟩ := TcpLoopback.began_three opened
  have minted := tag_of_ne_zero fixture.tagEq (by decide)
  have acknowledged := began.established_acknowledged (by rw [fixture.serverEq]; exact minted)
    (by rw [fixture.clientEq]; exact minted) handshake.first.poll1 handshake.second.poll2 handshake.third.poll3
    established.polled.poll4
    ((TcpTop.row_state_some (by rw [established.rows]; exact loopbackTcpRowsOf_row0 _ _ (some fixture.closedRow))).trans
      (by rw [established.serverState]; rfl))
  obtain ⟨after, fresh, listening, status, accepted, index, freshServer, freshClient, tag, rows,
      entriesAfter, generation, count, rowServer, rowClient, listenState, listenPort, listenGeneration,
      delay, nativeStatus, state, native⟩ :=
    bare_ip_loopback_tcp_listener_handoff_rearmed_with_continuity handshake.state handshake.listener
      fixture.server fixture.client established.server handshake.third.ackTx.clientQuiet fixture.closedRow
      first second serverPort rfl rfl rfl serverNonzero serverIndex clientIndex actualServerTag clientTag
      established.rows actualEntries firstNamed secondNamed actualCount actualClock established.polled.tcpNow
      actualGeneration established.serverState acknowledged fixture.closedState
      fixture.closedPending fixture.closedReset fixture.closedNow established.serverQuiet.sendRing (three_fixture_spare_send_ring fixture)
  refine ⟨after, fresh, listening, status, first, second, accepted, index, freshServer, freshClient, tag,
    rows, entriesAfter, generation, count, rowServer, rowClient, listenState, listenPort, listenGeneration,
    delay, nativeStatus, state, ?_⟩
  have originalEntries : handshake.state.sockets.tcp.entries = handshake.opened.ssConnect.tcp.entries :=
    established.polled.tcpEntries.trans handshake.third.ss3TcpEntries
  refine ⟨native, ?_, ?_, ?_, native.listeningOwes.trans fixture.closedOwes, ?_, count, ?_⟩
  · exact native.firstEntry.trans (congrArg (fun table => table.slice.val[0]?) originalEntries)
  · exact native.secondEntry.trans (congrArg (fun table => table.slice.val[1]?) originalEntries)
  · rw [native.listeningWake]
    unfold seq.FAR
    decide
  · apply native.hostCookieSentAt.trans
    change established.polled.ss4.tcp.host.cookie_sent_at = none
    rw [established.polled.tcpHost]
    exact established.hostCookieSentAt
  · intro reportedFresh reportedAccept reportedSame
    obtain ⟨_, add⟩ := rearmed_accept_added_handle accepted.1 accepted.2
    obtain ⟨_, reportedAdd⟩ := rearmed_accept_added_handle reportedAccept reportedSame
    have same : fresh = reportedFresh :=
      core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective (add.symm.trans reportedAdd))).1
    exact ⟨first, second, actualEntries, same ▸ entriesAfter⟩

/-- Accept on the actual fourth-poll state and install a fresh listener in
the original spare slot. The result retains the original live server and
client rows, and exposes the new listener's native status. -/
theorem bare_ip_loopback_three_tcp_rearm
    (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) :
    ∃ (after : AppVecState 7172#usize standardMessages BareIpLoopbackState) (fresh : sockets.TcpHandle)
      (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus) (first second : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
        (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev)) ∧
      fresh.row = 2#u32 ∧ fresh ≠ handshake.fixture.server ∧ fresh ≠ handshake.fixture.client ∧
      sockets.tag_of handshake.state.sockets.tcp.set 1#u32 = ok fresh.tag ∧
      after.sockets.tcp.host.rows =
        loopbackThreeTcpRows handshake.established.server handshake.third.ackTx.clientQuiet listening ∧
      after.sockets.tcp.entries.slice.val =
        [first, second, loopbackRearmedListenerEntry fresh.tag serverPort] ∧
      after.sockets.tcp.host.generation = 3#u64 ∧ after.sockets.tcp.count = 3#usize ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.server =
        ok (.Ok 0#usize) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.client =
        ok (.Ok 1#usize) ∧
      listening.incarnation.state = .Listen ∧ listening.listener_port = some serverPort ∧
      listening.generation = 3#u64 ∧ listening.settings.ack_delay_ms = 10#u64 ∧
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory after.sockets.tcp fresh = ok (.Ok status) ∧
      status.state = .Listen := by
  obtain ⟨after, fresh, listening, status, first, second, accepted, index, freshServer, freshClient, tag,
    rows, entriesAfter, generation, count, rowServer, rowClient, listenState, listenPort, listenGeneration,
    delay, nativeStatus, state, _⟩ := bare_ip_loopback_three_tcp_rearm_with_continuity handshake serverNonzero
  exact ⟨after, fresh, listening, status, first, second, accepted, index, freshServer, freshClient, tag,
    rows, entriesAfter, generation, count, rowServer, rowClient, listenState, listenPort, listenGeneration,
    delay, nativeStatus, state⟩

/-- Execute the four-poll handshake and public accepting listener rearm from
the native three-slot fixture, with no intermediate caller state. -/
theorem bare_ip_loopback_tcp_accept_rearmed_with_continuity
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (serverPort clientPort : U16)
    (serverNonzero : serverPort ≠ 0#u16) (clientNonzero : clientPort ≠ 0#u16)
    (distinct : serverPort ≠ clientPort) :
    ∃ (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
      (after : AppVecState 7172#usize standardMessages BareIpLoopbackState) (fresh : sockets.TcpHandle)
      (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
        (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev)) ∧
      fresh.row = 2#u32 ∧ fresh ≠ handshake.fixture.server ∧ fresh ≠ handshake.fixture.client ∧
      after.sockets.tcp.host.rows =
        loopbackThreeTcpRows handshake.established.server handshake.third.ackTx.clientQuiet listening ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.server =
        ok (.Ok 0#usize) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.client =
        ok (.Ok 1#usize) ∧
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory after.sockets.tcp fresh = ok (.Ok status) ∧
      status.state = .Listen ∧ LoopbackReachedListenerContinuity handshake after listening := by
  obtain ⟨handshake⟩ := bare_ip_loopback_three_tcp_established sources ports ipv4Ids id tcpKey udpKey
    serverPort clientPort serverNonzero clientNonzero distinct
  obtain ⟨after, fresh, listening, status, _, _, accepted, index, freshServer, freshClient, _, rows,
      _, _, _, rowServer, rowClient, _, _, _, _, nativeStatus, state, continuity⟩ :=
    bare_ip_loopback_three_tcp_rearm_with_continuity handshake serverNonzero
  exact ⟨handshake, after, fresh, listening, status, accepted, index, freshServer, freshClient,
    rows, rowServer, rowClient, nativeStatus, state, continuity⟩

/-- Execute the four-poll handshake and public accepting listener rearm from
the native three-slot fixture, with no intermediate caller state. -/
theorem bare_ip_loopback_tcp_accept_rearmed
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (serverPort clientPort : U16)
    (serverNonzero : serverPort ≠ 0#u16) (clientNonzero : clientPort ≠ 0#u16)
    (distinct : serverPort ≠ clientPort) :
    ∃ (handshake : BareIpLoopbackThreeHandshake sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
      (after : AppVecState 7172#usize standardMessages BareIpLoopbackState) (fresh : sockets.TcpHandle)
      (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          handshake.listener =
          ok (.Ok (some handshake.fixture.server), after.sockets, { handshake.listener with row := some fresh }) ∧
        (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev)) ∧
      fresh.row = 2#u32 ∧ fresh ≠ handshake.fixture.server ∧ fresh ≠ handshake.fixture.client ∧
      after.sockets.tcp.host.rows =
        loopbackThreeTcpRows handshake.established.server handshake.third.ackTx.clientQuiet listening ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.server =
        ok (.Ok 0#usize) ∧
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory after.sockets.tcp handshake.fixture.client =
        ok (.Ok 1#usize) ∧
      sockets.tcp.TcpSockets.status vecTcpSocketsMemory after.sockets.tcp fresh = ok (.Ok status) ∧
      status.state = .Listen := by
  obtain ⟨handshake, after, fresh, listening, status, accepted, index, freshServer, freshClient, rows,
    rowServer, rowClient, nativeStatus, state, _⟩ :=
    bare_ip_loopback_tcp_accept_rearmed_with_continuity sources ports ipv4Ids id tcpKey udpKey serverPort clientPort
      serverNonzero clientNonzero distinct
  exact ⟨handshake, after, fresh, listening, status, accepted, index, freshServer, freshClient,
    rows, rowServer, rowClient, nativeStatus, state⟩

#print axioms bare_ip_loopback_three_tcp_established
#print axioms bare_ip_loopback_three_tcp_rearm
#print axioms bare_ip_loopback_tcp_accept_rearmed
#print axioms bare_ip_loopback_tcp_accept_rearmed_with_continuity

end StackGlue.Poll
