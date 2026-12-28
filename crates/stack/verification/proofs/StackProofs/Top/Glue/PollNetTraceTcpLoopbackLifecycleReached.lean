import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleStart
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleReleased
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRearmed
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoCloseReuseReached
import StackProofs.Top.Glue.PollTcpNamedNumbered
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Lemmas.StandardMessages

/-! # From the constructors to the echo and the released end

One connection from its constructors through the handshake, the listener's next row and the echo, on a
table of two rows and of three: its released end, and the state from which the other end begins. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `Runs` up to the released end. -/
def RunsReleased (rows : Usize) (listens : Bool) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (scratch out : Slice U8) : Prop :=
  ∃ (iface0 : Net.Iface) (ss : Net.Sockets)
    (start : PublicNetStart Net (rest iface0 ss)) (o : Opening serverPort clientPort iface0 ss)
    (listener : Option sockets.TcpHandle) (open_ : Net.Sockets)
    (_rearm : Rearm serverPort listenerOptions o.s₄ listener open_)
    (e : Echo o.server o.client ackAtOnce hello scratch out o.iface5 open_),
    Started rows sources ports ipv4Ids id tcpKey start ∧ o.Facts ∧ listener.isSome = listens ∧ e.Facts ∧
    ∃ last : ReleasedEnd o.server o.client hello out e.iface5 e.s₅,
      last.Facts ∧ StillListens listener last.reuse.reused

/-- The same run, with the state that the echo leaves. -/
def RunsEchoed (rows : Usize) (listens : Bool) (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (id : U32) (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (scratch out : Slice U8) : Prop :=
  ∃ (iface0 : Net.Iface) (ss : Net.Sockets)
    (start : PublicNetStart Net (rest iface0 ss)) (o : Opening serverPort clientPort iface0 ss)
    (listener : Option sockets.TcpHandle) (open_ : Net.Sockets)
    (_rearm : Rearm serverPort listenerOptions o.s₄ listener open_)
    (e : Echo o.server o.client ackAtOnce hello scratch out o.iface5 open_),
    Started rows sources ports ipv4Ids id tcpKey start ∧ o.Facts ∧ listener.isSome = listens ∧ e.Facts ∧
    (∃ last : ReleasedEnd o.server o.client hello out e.iface5 e.s₅,
      last.Facts ∧ StillListens listener last.reuse.reused) ∧
    ∃ spare, SpareListens spare listener serverPort ∧
      Nonempty (AfterEcho o.server o.client serverPort clientPort spare e.iface5 e.s₅)

theorem RunsEchoed.released {rows : Usize} {listens : Bool} {sources : fictionet_layer_link.Sources}
    {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32} {tcpKey : Std.Array U8 32#usize} {serverPort clientPort : U16}
    {scratch out : Slice U8} (run : RunsEchoed rows listens sources ports ipv4Ids id tcpKey serverPort clientPort scratch out) :
    RunsReleased rows listens sources ports ipv4Ids id tcpKey serverPort clientPort scratch out := by
  obtain ⟨iface0, ss, start, o, listener, open_, rearm, e, started, opened, listens_, facts, ended_, _⟩ := run
  exact ⟨iface0, ss, start, o, listener, open_, rearm, e, started, opened, listens_, facts, ended_⟩

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {id : U32}
  {tcpKey udpKey : Std.Array U8 32#usize} {serverPort clientPort : U16}

theorem full_echoed (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) (scratch out : Slice U8)
    (scratchFits : 6 ≤ scratch.length) (outFits : 6 ≤ out.length) :
    RunsEchoed 2#usize false sources ports ipv4Ids id tcpKey serverPort clientPort scratch out := by
  obtain ⟨f, opened, p1, p2, p3, p4, _, _, full⟩ := bare_ip_loopback_tcp_accept_full_with_allocation sources ports ipv4Ids id
    tcpKey tcpKey serverPort clientPort serverNonzero clientNonzero distinct listenerOptions nofun
  obtain ⟨began⟩ := began_two opened
  have tag := tag_of_ne_zero f.tagEq (by decide)
  have mintedServer : f.server.tag ≠ 0#u64 := by rw [f.serverEq]; exact tag
  have mintedClient : f.client.tag ≠ 0#u64 := by rw [f.clientEq]; exact tag
  have entries : p4.polled.ss4.tcp.entries = opened.ssConnect.tcp.entries :=
    p4.polled.tcpEntries.trans p3.ss3TcpEntries
  obtain ⟨first, second, values, _⟩ := opened.tcpEntries
  obtain ⟨accepted, status, established⟩ := loopback_tcp_status_of_reached_row p4.polled.ss4.tcp f.server 0#usize
    p4.server first .Established (row_of_of_same_entries entries opened.rowOfServer)
    (by rw [p4.rows]; exact loopbackTcpRowsOf_row0 p4.server p3.ackTx.clientQuiet none)
    (by rw [entries, values]; rfl)
    (by simp only [p4.serverState, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of]) p4.serverQuiet.sendRing
  let o : Opening serverPort clientPort began.iface0 began.ss := {
    iface1 := f.iface1, iface2 := p1.iface1, iface3 := p2.iface2, iface4 := p3.iface3, iface5 := p3.iface3
    told := began.told, added₁ := began.added₁, added₂ := began.added₂, s₁ := p1.ss1, s₂ := p2.ss2, s₃ := p3.ss3, s₄ := p4.polled.ss4
    listening := began.listening, connecting := began.connecting, server := f.server, client := f.client
    mintedServer, mintedClient, syn := p1.synFrame, synAck := p2.synAckFrame, ack := p3.ackFrame, accepted
    setIpAddrs := began.setIpAddrs, adds := began.adds, addServer := began.addServer, addClient := began.addClient
    listen := began.listen, connect := began.connect, poll₁ := began.first.symm.trans p1.poll1
    poll₂ := p2.poll2, poll₃ := p3.poll3, poll₄ := p4.polled.poll4, status }
  obtain ⟨_, _, serverRun, clientRun, _, one, received, two_, app, _, _, _, _, third, _, last, _, release, ⟨plan⟩, ⟨run⟩⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_established_with_close_reuse p3 p4 scratch scratchFits out outFits
  obtain ⟨ended_, facts, listens⟩ := released_end (spare := none) run plan mintedServer mintedClient serverPort none
    (by intro row here; cases here) (by intro entry here; cases here) (by intro handle here; cases here)
  -- the names and the rows that the echo leaves
  obtain ⟨_, _, found, serverOld, clientOld, _, _⟩ := bare_ip_loopback_tcp_echo_options_pair_with_server_name p3 p4
  obtain ⟨_, _, table, _, _, serverId, clientId⟩ := p4.entry_identity
  obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa only [List.cons.injEq, and_true] using table.symm.trans found
  have named := NamedBetween.of_options (before := p4.polled.ss4) (after := last.fifth.socketsAfter) (spare := none)
    table serverId clientId serverRun clientRun serverOld clientOld
    (last.fifth.readback.tcpEntries.trans (last.app.entries.trans (last.fourth.readback.tcpEntries.trans
      (third.readback.tcpEntries.trans ((congrArg (fun s : Net.Sockets => s.tcp.entries) app.consumedState).trans
        (two_.readback.tcpEntries.trans one.readback.tcpEntries))))))
    (last.fifth.readback.tcpSet.trans (last.app.set.trans (last.fourth.readback.tcpSet.trans
      (third.readback.tcpSet.trans ((congrArg (fun s : Net.Sockets => s.tcp.set) app.consumedState).trans
        (two_.readback.tcpSet.trans one.readback.tcpSet))))))
    (by
      rw [last.fifth.readback.tcpCount, last.app.count, last.fourth.readback.tcpCount, third.readback.tcpCount,
        app.consumedState]
      change two_.socketsAfter.tcp.count.val = 2
      rw [two_.readback.tcpCount, one.readback.tcpCount]
      change p4.polled.ss4.tcp.count.val = 2
      rw [p4.polled.tcpCount, p3.ss3TcpCount]
      rfl)
    mintedServer mintedClient (by intro row entry here; cases here)
  have ready := bare_ip_loopback_third_echo_server_final_ack_fields p4 one received third
  have more := bare_ip_loopback_third_echo_server_fin_fields p4 one received third
  have echoed := after_echo (spare := none) last ready more
    (reply_armed third ready.timerHold more.initialRtoRange.2)
    (third.sentPreserved.orphaned.trans p4.serverQuiet.owned)
    (by rw [third.endPosition]; have := loopback_final_ack_server_next_le p2.finalAckPredecessor
        change p2.synAckTx.srvNext64.val ≤ 2 ^ 33 at this; omega)
    (by rw [received.advance]; have := loopback_final_ack_client_next_le p2.finalAckPredecessor
        change p2.cliNext64.val ≤ 2 ^ 33 at this; omega)
    ((third.sentPreserved.rowGeneration.trans p4.serverQuiet.generation) ▸ named)
  exact ⟨_, _, began.start, o, none, p4.polled.ss4, .full full,
    echoOf mintedServer mintedClient serverRun clientRun one two_ app third last, began.started,
    ⟨by rw [show o.server = f.server from rfl, f.serverEq], by rw [show o.client = f.client from rfl, f.clientEq], established⟩,
    rfl, echoOf_facts _ _ _ _ _ _ _ _ _, ⟨ended_, facts, listens⟩, none, (fun _ here => nomatch here), echoed⟩

/-- The rearm as native calls, from the accept that made it: the LISTEN was taken where the entry of the fresh row has
a connection after it. -/
private theorem rearm_of_accept {before after : AppVecState 7172#usize standardMessages BareIpLoopbackState}
    {server fresh : sockets.TcpHandle} {listener next : sockets.listener.Listening} (port : U16)
    (endpoint : listener.«local» = ⟨none, port⟩) (options : listener.options = listenerOptions)
    (accepted : sockets.listener.SocketSet.accept vecTcpSocketsMemory (vecUdpSocketsMemory .Off) before.sockets
      listener = ok (.Ok (some server), after.sockets, next))
    (_same : after.ifaceState = before.ifaceState ∧ after.dev = before.dev) (row : next.row = some fresh) :
    (∃ added, sockets.SocketSet.add_tcp Net.tcp Net.udp before.sockets = ok (.Ok fresh, added)) ∧
      (fresh.tag ≠ 0#u64 → (∃ e, after.sockets.tcp.entries.slice[(UScalar.cast .Usize fresh.row : Usize)]? = some e ∧
        e.state = .Named ∧ e.opened ≠ none) →
        Nonempty (Rearm port listenerOptions before.sockets (some fresh) after.sockets)) := by
  generalize sockets : after.sockets = ss' at accepted ⊢
  cases accept_run accepted with
  | handover _ _ _ _ _ run usable =>
    cases run with
    | @listening _ _ _ _ _ listened _ add set listen =>
      obtain rfl := Option.some.inj row
      obtain rfl := usable.set_on_fresh vecTcpEntriesLawful add set
      rw [endpoint] at listen
      rw [options] at set
      refine ⟨⟨_, add⟩, fun minted ⟨e, here, named, opened⟩ => ?_⟩
      cases listened with
      | Ok u => exact ⟨Rearm.fresh (port := port) (options := listenerOptions) minted add set listen⟩
      | Err _ =>
        obtain ⟨_, calls, -⟩ := public_tcp_listen_calls (laws := vecTcpStorageLaws) (mtu := 0#u32)
          (opens := fun _ => True) vecTcpStorageLaws.rows (fun _ _ => trivial) listen
        obtain ⟨es, _, read, left, -⟩ := public_tcp_listen_err_calls vecTcpEntriesLawful listen calls
        cases Library.ok_inj left.read
        have inside := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 left.length
        have was : es[(_ : Usize)]? = some _ := List.getElem?_eq_getElem inside
        cases Option.some.inj (here.symm.trans (left.entry _ _ was))
        obtain ⟨state, -, -, still, -⟩ := tcpEntryAfterCalls_keeps _ _ _
        obtain ⟨_, _, _, _, taken⟩ := StackEffect.add_tcp_taken vecTcpEntriesLawful add
        obtain ⟨_, again, kept⟩ := tcpOpenedKept_set_options (but := fun _ => False) vecTcpEntriesLawful set es read
        cases Library.ok_inj (taken.left.symm.trans again)
        obtain ⟨_, new, -, same⟩ := kept _ _ id was (state.symm.trans named)
        cases Option.some.inj (taken.now.symm.trans new)
        exact absurd ((still.trans same).trans tcpEntry_empty_fields.1) opened
    | noName | full => cases row

theorem rearmed_echoed (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) (scratch out : Slice U8)
    (scratchFits : 6 ≤ scratch.length) (outFits : 6 ≤ out.length) :
    RunsEchoed 3#usize true sources ports ipv4Ids id tcpKey serverPort clientPort scratch out := by
  obtain ⟨h⟩ := bare_ip_loopback_three_tcp_established sources ports ipv4Ids id tcpKey tcpKey serverPort clientPort
    serverNonzero clientNonzero distinct
  obtain ⟨began⟩ := began_three h.opened
  have tag := tag_of_ne_zero h.fixture.tagEq (by decide)
  have mintedServer : h.fixture.server.tag ≠ 0#u64 := by rw [h.fixture.serverEq]; exact tag
  have mintedClient : h.fixture.client.tag ≠ 0#u64 := by rw [h.fixture.clientEq]; exact tag
  have entries : h.established.polled.ss4.tcp.entries = h.opened.ssConnect.tcp.entries :=
    h.established.polled.tcpEntries.trans h.third.ss3TcpEntries
  obtain ⟨first, second, values, _⟩ := h.opened.tcpEntries
  obtain ⟨accepted, status, established⟩ := loopback_tcp_status_of_reached_row h.established.polled.ss4.tcp h.fixture.server 0#usize
    h.established.server first .Established (row_of_of_same_entries entries h.opened.rowOfServer)
    (by rw [h.established.rows]; exact loopbackTcpRowsOf_row0 h.established.server h.third.ackTx.clientQuiet (some h.fixture.closedRow))
    (by rw [entries, values]; rfl)
    (by simp only [h.established.serverState, TcpEffect.tcp_state_of_eq, Std.bind_ok, sockets.tcp.state_of])
    h.established.serverQuiet.sendRing
  let o : Opening serverPort clientPort began.iface0 began.ss := {
    iface1 := h.fixture.iface1, iface2 := h.first.iface1, iface3 := h.second.iface2, iface4 := h.third.iface3
    iface5 := h.third.iface3
    told := began.told, added₁ := began.added₁, added₂ := began.added₂, s₁ := h.first.ss1, s₂ := h.second.ss2, s₃ := h.third.ss3
    s₄ := h.established.polled.ss4
    listening := began.listening, connecting := began.connecting, server := h.fixture.server, client := h.fixture.client
    mintedServer, mintedClient, syn := h.first.synFrame, synAck := h.second.synAckFrame, ack := h.third.ackFrame, accepted
    setIpAddrs := began.setIpAddrs, adds := began.adds, addServer := began.addServer, addClient := began.addClient
    listen := began.listen, connect := began.connect, poll₁ := began.first.symm.trans h.first.poll1
    poll₂ := h.second.poll2, poll₃ := h.third.poll3, poll₄ := h.established.polled.poll4, status }
  obtain ⟨after, fresh, listening, _, _, accept, continuity, listens, serverRun, clientRun, _, one, received, two_, app, _, _, _, _,
    third, _, last, _, release, ⟨plan⟩, ⟨run⟩⟩ :=
    bare_ip_loopback_tcp_echo_exchange_after_rearm_with_close_reuse h serverNonzero distinct scratch scratchFits out outFits
  obtain ⟨_, again, _, _, _, _, acceptAgain, slot, _, _, freshTag, _⟩ :=
    bare_ip_loopback_three_tcp_rearm_with_continuity h serverNonzero
  obtain ⟨⟨_, add⟩, rearm⟩ := rearm_of_accept serverPort rfl rfl accept.1 accept.2 rfl
  obtain ⟨⟨_, addAgain⟩, _⟩ := rearm_of_accept serverPort rfl rfl acceptAgain.1 acceptAgain.2 rfl
  obtain rfl := core.result.Result.Ok.inj (Library.ok_pair_inj (add.symm.trans addAgain)).1
  obtain ⟨rearm⟩ := rearm (tag_of_ne_zero freshTag (by decide)) ⟨loopbackRearmedListenerEntry fresh.tag serverPort, by
    obtain ⟨_, _, -, is⟩ := continuity.entries fresh accept.1 accept.2
    change after.sockets.tcp.entries.slice.val[(UScalar.cast .Usize fresh.row : Usize).val]? = _
    rw [slot, U32.cast_Usize_val_eq, is]
    rfl, rfl, nofun⟩
  obtain ⟨ended_, facts, still⟩ := released_end
    (spare := some (listening, loopbackRearmedListenerEntry fresh.tag serverPort)) run plan mintedServer mintedClient serverPort
    (some fresh) (by intro row here; cases here; exact continuity.listening_reports_not_pending)
    (by intro entry here; cases here; simp [loopbackRearmedListenerEntry, loopbackNamedTcpEntry])
    (by intro handle here; cases here; exact ⟨slot, listening, rfl, listens, continuity.native.listeningSendRing⟩)
  -- the names and the rows that the echo leaves
  have third_ : fresh.row = 2#u32 ∧ ∃ row, (some (listening, loopbackRearmedListenerEntry fresh.tag serverPort) :
      Option (LoopbackTcpRow × sockets.TcpEntry)) = some (row, loopbackRearmedListenerEntry fresh.tag serverPort) ∧
      row.incarnation.state = .Listen ∧ RingWf (bufLaw vecTcpStorageLaws) row.send_buffer :=
    ⟨slot, listening, rfl, listens, continuity.native.listeningSendRing⟩
  obtain ⟨oldServer, oldClient, table, serverId, clientId, serverOld, clientOld⟩ :=
    rearmed_options h serverNonzero accept.1 accept.2 continuity serverRun
  have named := NamedBetween.of_options (before := after.sockets) (after := last.fifth.socketsAfter)
    (spare := some (listening, loopbackRearmedListenerEntry fresh.tag serverPort))
    table serverId clientId serverRun clientRun serverOld clientOld
    (last.fifth.readback.tcpEntries.trans (last.app.entries.trans (last.fourth.readback.tcpEntries.trans
      (third.readback.tcpEntries.trans ((congrArg (fun s : Net.Sockets => s.tcp.entries) app.consumedState).trans
        (two_.readback.tcpEntries.trans one.readback.tcpEntries))))))
    (last.fifth.readback.tcpSet.trans (last.app.set.trans (last.fourth.readback.tcpSet.trans
      (third.readback.tcpSet.trans ((congrArg (fun s : Net.Sockets => s.tcp.set) app.consumedState).trans
        (two_.readback.tcpSet.trans one.readback.tcpSet))))))
    (by
      rw [last.fifth.readback.tcpCount, last.app.count, last.fourth.readback.tcpCount, third.readback.tcpCount,
        app.consumedState]
      change two_.socketsAfter.tcp.count.val = 3
      rw [two_.readback.tcpCount, one.readback.tcpCount]
      change after.sockets.tcp.count.val = 3
      rw [continuity.tcpCount]
      rfl)
    mintedServer mintedClient (by
      intro row entry here
      cases here
      exact ⟨listens, continuity.listeningOwesNothing, continuity.listeningWakePositive,
        continuity.listening_reports_not_pending, rfl⟩)
  have ready := bare_ip_loopback_three_third_echo_server_final_ack_fields h.established h.serverTimers one received third
  have more := bare_ip_loopback_three_third_echo_server_fin_fields h.established h.serverTimers one received third
  have echoed := after_echo (spare := some (listening, loopbackRearmedListenerEntry fresh.tag serverPort)) last ready more
    (reply_armed third ready.timerHold more.initialRtoRange.2)
    (third.sentPreserved.orphaned.trans h.established.serverQuiet.owned)
    (by rw [third.endPosition]; have := loopback_final_ack_server_next_le h.second.finalAckPredecessor
        change h.second.synAckTx.srvNext64.val ≤ 2 ^ 33 at this; omega)
    (by rw [received.advance]; have := loopback_final_ack_client_next_le h.second.finalAckPredecessor
        change h.second.cliNext64.val ≤ 2 ^ 33 at this; omega)
    ((third.sentPreserved.rowGeneration.trans h.established.serverQuiet.generation) ▸ named)
  exact ⟨_, _, began.start, o, some fresh, after.sockets, rearm,
    echoOf mintedServer mintedClient serverRun clientRun one two_ app third last, began.started,
    ⟨by rw [show o.server = h.fixture.server from rfl, h.fixture.serverEq],
      by rw [show o.client = h.fixture.client from rfl, h.fixture.clientEq], established⟩,
    rfl, echoOf_facts _ _ _ _ _ _ _ _ _, ⟨ended_, facts, still⟩,
    some (listening, loopbackRearmedListenerEntry fresh.tag serverPort), by intro handle here; cases here; exact third_, echoed⟩

theorem full_released (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) (scratch out : Slice U8)
    (scratchFits : 6 ≤ scratch.length) (outFits : 6 ≤ out.length) :
    RunsReleased 2#usize false sources ports ipv4Ids id tcpKey serverPort clientPort scratch out :=
  (full_echoed sources ports ipv4Ids id tcpKey serverPort clientPort serverNonzero clientNonzero distinct scratch out scratchFits
    outFits).released

theorem rearmed_released (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (id : U32)
    (tcpKey : Std.Array U8 32#usize) (serverPort clientPort : U16) (serverNonzero : serverPort ≠ 0#u16)
    (clientNonzero : clientPort ≠ 0#u16) (distinct : serverPort ≠ clientPort) (scratch out : Slice U8)
    (scratchFits : 6 ≤ scratch.length) (outFits : 6 ≤ out.length) :
    RunsReleased 3#usize true sources ports ipv4Ids id tcpKey serverPort clientPort scratch out :=
  (rearmed_echoed sources ports ipv4Ids id tcpKey serverPort clientPort serverNonzero clientNonzero distinct scratch out scratchFits
    outFits).released

#print axioms full_echoed
#print axioms rearmed_echoed
#print axioms full_released
#print axioms rearmed_released

end StackGlue.Poll.TcpLoopback
