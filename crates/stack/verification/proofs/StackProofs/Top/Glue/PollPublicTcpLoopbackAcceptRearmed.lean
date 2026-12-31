import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleHandshake
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll4Three
import StackProofs.Top.Glue.PollPublicTcpLoopbackListenerHandoff

/-! # Four actual bare-IP TCP polls followed by native listener rearm -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

variable {arenas : _root_.Link.Calls.LinkMemory.owned.Arenas}
  {ipArenas : _root_.Ip.Calls.IpMemory.owned.Arenas}

namespace StackGlue.Poll

private abbrev udpSockMem := vecUdpSocketsMemory .Off

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
variable {id : U32} {tcpKey udpKey : Array U8 32#usize}
variable {serverPort clientPort : U16}

structure BareIpLoopbackThreeHandshake (arenas : _root_.Link.Calls.LinkMemory.owned.Arenas)
    (ipArenas : _root_.Ip.Calls.IpMemory.owned.Arenas)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (serverPort clientPort : U16) where
  fixture : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey
  opened : BareIpLoopbackTcpThreeOpenedState fixture serverPort clientPort
  first : BareIpLoopbackThreePoll1Outcome opened
  second : BareIpLoopbackThreePoll2Outcome first
  third : BareIpLoopbackThreePoll3Outcome second
  established : BareIpLoopbackThreeTcpEstablishedOutcome third
  serverTimers : LoopbackFinalAckServerTimers established.server serverPort clientPort

/-- Construct the actual arena and execute four consecutive public polls on
the same reached bare-IP loopback states and exact queued frames. -/
theorem bare_ip_loopback_three_tcp_established (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500)
    (waiting : 4 ≤ (_root_.Link.Calls.placesOf _root_.Ip.Calls.IpMemory.owned.messagesRef ipArenas.messages).length)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (serverPort clientPort : U16)
    (serverNonzero : serverPort ≠ 0#u16) (clientNonzero : clientPort ≠ 0#u16)
    (distinct : serverPort ≠ clientPort) :
    Nonempty (BareIpLoopbackThreeHandshake arenas ipArenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort) := by
  obtain ⟨fixture, opened, wake, ⟨first⟩⟩ :=
    bare_ip_loopback_three_tcp_construct_poll1 room ipRoom waiting sources ports ipv4Ids id tcpKey udpKey serverPort clientPort
      serverNonzero clientNonzero
  obtain ⟨second, fields, early, keepAlive, storage⟩ :=
    bare_ip_loopback_three_tcp_poll2 first distinct wake
  obtain ⟨third⟩ := bare_ip_loopback_three_tcp_poll3 second distinct wake
  obtain ⟨established, timers⟩ :=
    bare_ip_loopback_three_tcp_poll4_with_timers third distinct wake fields storage early keepAlive
  exact ⟨⟨fixture, opened, first, second, third, established, timers⟩⟩

def BareIpLoopbackThreeHandshake.state
    (handshake : BareIpLoopbackThreeHandshake arenas ipArenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort) :
    AppVecState .owned .owned BareIpLoopbackState :=
  ⟨handshake.third.iface3, ⟨[], none⟩, handshake.established.polled.ss4⟩

/-- The listener, with `socket`. -/
def BareIpLoopbackThreeHandshake.listener
    (_ : BareIpLoopbackThreeHandshake arenas ipArenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (socket : sockets.TcpHandle) : sockets.listener.Listening :=
  listenerOfOne (some socket) ⟨none, serverPort⟩ loopbackTcpBuffers loopbackListenerTcpOptions

private theorem three_fixture_spare_send_ring
    (fixture : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey) :
    RingWf (bufLaw vecTcpStorageLaws) fixture.closedRow.send_buffer := by
  have view : (bufLaw vecTcpStorageLaws).view fixture.closedRow.send_buffer.storage =
      fixture.closedRow.send_buffer.storage.slice :=
    (Result.ok_injective ((bufLaw vecTcpStorageLaws).as_ref fixture.closedRow.send_buffer.storage)).symm
  unfold RingWf
  rw [view, fixture.closedSendBuf, loopback_tcp_buf_len, fixture.closedSendLen, fixture.closedSendStart]
  scalar_tac

private theorem three_open_client_entry_tag
    {fixture : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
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

/-- Readback relative to the actual completed four-poll fixture, including the
two complete socket entries retained from the native open and a quiet fresh
listener. -/
structure LoopbackReachedListenerContinuity
    (handshake : BareIpLoopbackThreeHandshake arenas ipArenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (after : AppVecState .owned .owned BareIpLoopbackState) (listening : LoopbackTcpRow) : Prop where
  native : LoopbackListenerRearmContinuity handshake.state after handshake.fixture.closedRow listening
  firstEntry : after.sockets.tcp.entries.slice.val[0]? = handshake.opened.ssConnect.tcp.entries.slice.val[0]?
  secondEntry : after.sockets.tcp.entries.slice.val[1]? = handshake.opened.ssConnect.tcp.entries.slice.val[1]?
  listeningWakePositive : listening.incarnation.timers.wake > 0#u64
  listeningOwesNothing : listening.owes = false
  hostCookieSentAt : after.sockets.tcp.host.cookie_sent_at = none
  tcpCount : after.sockets.tcp.count = 3#usize
  entries : ∀ (fresh : sockets.TcpHandle),
    sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
      (handshake.listener handshake.fixture.server) =
      ok (.Ok (some handshake.fixture.server), after.sockets, handshake.listener fresh) →
    (after.ifaceState = handshake.state.ifaceState ∧ after.dev = handshake.state.dev) →
    ∃ first second : sockets.TcpEntry,
      handshake.state.sockets.tcp.entries.slice.val = [first, second, sockets.TcpEntry.EMPTY] ∧
      after.sockets.tcp.entries.slice.val =
        [first, second, loopbackRearmedListenerEntry fresh.tag serverPort] ∧
      LoopbackRearmed handshake.state.sockets after.sockets fresh serverPort

/-- Accept on the actual fourth-poll state and install a fresh listener in
the original spare slot. The result retains the original live server and
client rows, and exposes the new listener's native status. -/
theorem bare_ip_loopback_three_tcp_rearm_with_continuity
    (handshake : BareIpLoopbackThreeHandshake arenas ipArenas sources ports ipv4Ids id tcpKey udpKey serverPort clientPort)
    (serverNonzero : serverPort ≠ 0#u16) :
    ∃ (after : AppVecState .owned .owned BareIpLoopbackState) (fresh : sockets.TcpHandle)
      (listening : LoopbackTcpRow) (status : sockets.tcp.TcpStatus) (first second : sockets.TcpEntry),
      (sockets.listener.SocketSet.accept vecTcpSocketsMemory udpSockMem handshake.state.sockets
          (handshake.listener handshake.fixture.server) =
          ok (.Ok (some handshake.fixture.server), after.sockets, handshake.listener fresh) ∧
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
  have alone := opened.alone first (by rw [show opened.ssConnect.tcp.entries.val = _ from entries]; exact .head _)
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
  obtain ⟨after, fresh, listening, status, accepted, rearmed, index, freshServer, freshClient, tag, rows,
      entriesAfter, generation, count, rowServer, rowClient, listenState, listenPort, listenGeneration,
      delay, nativeStatus, state, native⟩ :=
    bare_ip_loopback_tcp_listener_handoff_rearmed_with_continuity handshake.state
      fixture.server fixture.client established.server handshake.third.ackTx.clientQuiet fixture.closedRow
      first second serverPort serverNonzero serverIndex clientIndex actualServerTag clientTag
      established.rows actualEntries firstNamed secondNamed alone actualCount actualClock established.polled.tcpNow
      actualGeneration established.serverState acknowledged fixture.closedState
      fixture.closedPending fixture.closedReset fixture.closedNow (three_fixture_spare_send_ring fixture)
      ⟨by rw [fixture.closedRecvBuf]; exact loopback_tcp_buf_len, by rw [fixture.closedSendBuf]; exact loopback_tcp_buf_len⟩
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
  · intro reportedFresh reportedAccept _
    have same : fresh = reportedFresh := Option.some.inj (congrArg sockets.listener.Listening.first
      (Library.ok_triple_inj (accepted.1.symm.trans reportedAccept)).2.2)
    exact ⟨first, second, actualEntries, same ▸ entriesAfter, same ▸ rearmed⟩


#print axioms bare_ip_loopback_three_tcp_established
end StackGlue.Poll
