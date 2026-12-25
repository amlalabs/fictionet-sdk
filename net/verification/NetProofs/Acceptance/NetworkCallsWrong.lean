import NetProofs.Acceptance.NetworkCalls
import IpLayer.Top.Given.Lists
import StackProofs.Effect.InterfaceStack
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollPublicActiveUdpWakeReads
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpStatus
import StackProofs.Top.Glue.PollPublicUdpSplitSendSlice
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import StackProofs.Top.Glue.PollPublicTcpClock
import StackProofs.Top.Glue.PollReturnsGroups
import StackProofs.Top.Glue.PollReturnsNeighbour
import NetProofs.Top.Calls.SetAddrs
import StackProofs.Top.Glue.PollReturnsTrace
import StackProofs.Top.Glue.PollReturnsWake

/-! # Wrong polls, lists and settings do not meet the statement

* `idle`: `poll` answers that nothing changed, and sends and receives nothing.
* `never`: `poll_at` says that no poll is due, whatever waits to be sent. `neverDelay`: the same of `poll_delay`.
* `reads`: `poll_egress` takes the frames that wait at the device too.
* `leavesFrame`: `poll_ingress_single` says that no frame waits, and leaves it at the device.
* `refuses`: `set_ip_addrs` refuses every list.
* `cuts`: `set_routes` answers Ok to a list of nine, and keeps the old one.
* `takesNoRoute`: `set_routes` refuses every list, one route by 0.0.0.0 too.
* `forgets`: `ip_addrs` shows no address, whatever was set.
* `denies`: `any_ip` reads the other way round.
* `deaf`: `set_receive_limit` changes nothing.
* `anyGroup`: `join_multicast_group` answers yes to an address that is no group.
* `sameList`: `set_ip_addrs` answers Ok, and the list stays as it was.
* `crowds`: `set_ip_addrs` answers Ok to five IPv4 addresses, and keeps the old list.
* `late`: `set_ip_addrs` leaves what the link has for IP to the next poll.
* `leavesRecord`: `set_ip_addrs` leaves a record of the link for IP.
* `untold`: `learn_neighbour4` tells the link alone, and no socket that it may send.
* `sleeps`: `learn_neighbour4` lets all that waited go, and `poll_at` then names no time, with a datagram still queued.

Each runs on a network the constructors make, over a bare-IP loopback, with a datagram from one of its
sockets to the other: `real_use` has the calls. No wrong version stands here for `set_hardware_addr`,
`set_any_ip`, `set_reassembly_timeout`, `leave_multicast_group`, `routes`,
`has_multicast_group`, `hardware_addr`, `receive_limit`, `reassembly_timeout`, `udp_max_sizes` and
`source_address`, nor for `learn_neighbour4` with a TCP segment that waited, a list of nine addresses, a list of
routes that fits and is taken, and what a refused `set_ip_addrs` or `set_hardware_addr` leaves; the native run beside this
file reaches each of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept.NetworkWrong

def idle : NetworkCalls := { nativeNetwork with poll := fun _ n _ dev => ok (.None, n, dev) }
def never : NetworkCalls := { nativeNetwork with pollAt := fun _ n _ => ok (none, n) }
def neverDelay : NetworkCalls := { nativeNetwork with pollDelay := fun _ n _ => ok (none, n) }
def reads : NetworkCalls :=
  { nativeNetwork with
    pollEgress := fun p n now dev => do
      let (answer, core, dev, sockets) ← iface.InterfaceOf.poll p.driver p.tcp p.udp n.iface.core now dev n.sockets
      ok (answer, { iface := { core }, sockets }, dev) }
def leavesFrame : NetworkCalls := { nativeNetwork with pollIngressSingle := fun _ n _ dev => ok (.None, n, dev) }
def refuses : NetworkCalls := { nativeNetwork with setIpAddrs := fun _ n _ => ok (.Err .Address, n) }
def cuts : NetworkCalls :=
  { nativeNetwork with
    setRoutes := fun p n routes => if 8 < routes.length then ok (.Ok (), n) else nativeNetwork.setRoutes p n routes }
def takesNoRoute : NetworkCalls := { nativeNetwork with setRoutes := fun _ n _ => ok (.Err .RouteTableFull, n) }
def forgets : NetworkCalls := { nativeNetwork with ipAddrs := fun _ _ => ok (Slice.from [] (by scalar_tac)) }
def denies : NetworkCalls :=
  { nativeNetwork with anyIp := fun _ n => do let on ← Stack.any_ip n.iface.core.stack; ok (!on) }
def deaf : NetworkCalls := { nativeNetwork with setReceiveLimit := fun _ n _ => ok n }
def anyGroup : NetworkCalls :=
  { nativeNetwork with joinGroup := fun _ _ names n group => do let _ ← names.into group; ok (true, n) }
def sameList : NetworkCalls := { nativeNetwork with setIpAddrs := fun _ n _ => ok (.Ok (), n) }
def late : NetworkCalls :=
  { nativeNetwork with
    setIpAddrs := fun _ n cidrs => do
      let (taken, core) ← iface.InterfaceOf.set_ip_addrs n.iface.core (givenCidrs cidrs)
      ok (refusal .Address taken, withInterface n core) }
def crowds : NetworkCalls :=
  { nativeNetwork with
    setIpAddrs := fun p n cidrs => if 4 < cidrs.length then ok (.Ok (), n) else nativeNetwork.setIpAddrs p n cidrs }
def leavesRecord : NetworkCalls :=
  { nativeNetwork with
    setIpAddrs := fun p n cidrs => do
      let (answer, next) ← nativeNetwork.setIpAddrs p n cidrs
      let core := next.iface.core
      ok (answer, withStack next { core.stack with link := { core.stack.link with owed_up_len := 1#usize } }) }
def untold : NetworkCalls :=
  { nativeNetwork with
    learnNeighbour4 := fun p n address link => do
      let (stack, _) ← Stack.learn_neighbour4 (ofSockets p) n.iface.core.stack n.sockets (number4 address) link
      ok (withStack n stack) }

/-- What waited may go, and nothing else changed. -/
def unwaited {p : PublicProfile} (n : NetOf p) : NetOf p :=
  { withStack n { n.iface.core.stack with ip := { n.iface.core.stack.ip with deferred_at := core.num.U64.MAX } } with
    sockets := { n.sockets with
      tcp := { n.sockets.tcp with host := { n.sockets.tcp.host with deferred_mask := 0#u8 } }
      udp := { n.sockets.udp with udp := { n.sockets.udp.udp with deferred_at := core.num.U64.MAX } } } }

def sleeps : NetworkCalls := { never with learnNeighbour4 := fun _ n _ _ => ok (unwaited n) }

/-! ## A real network -/

private abbrev Lo := OwnedLoopbackNet

private def octet : Slice U8 := Slice.from [7#u8] (by scalar_tac)
private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

private abbrev Exchange (iface0 : Lo.Iface) (ss : Lo.Sockets) :=
  OwnedLoopbackExchange 1000#u16 2000#u16 octet octet iface0 ss

/-- The network with a datagram in a socket, and what waits at its device: nothing. -/
private def queuedNet {iface0 : Lo.Iface} {ss : Lo.Sockets} (e : Exchange iface0 ss) : NetOf Lo :=
  { iface := { core := e.iface1 }, sockets := { e.added₂ with udp := e.queued } }

/-- The network after its first poll. Its datagram waits at the device. -/
private def sentNet {iface0 : Lo.Iface} {ss : Lo.Sockets} (e : Exchange iface0 ss) : NetOf Lo :=
  { iface := { core := e.iface2 }, sockets := e.emitted }

private theorem some_exchange : ∃ (iface0 : Lo.Iface) (ss : Lo.Sockets)
    (_ : PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)), Nonempty (Exchange iface0 ss) := by
  obtain ⟨iface0, ss, start, e, _⟩ := owned_loopback_exchange_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ ⟨0#i64⟩ 0#u32 zeros zeros
    1000#u16 2000#u16 (by decide) (by decide) (by decide) octet octet (by simp [octet]) (by simp [octet]) (Nat.le_refl _)
  exact ⟨iface0, ss, start, ⟨e⟩⟩

section

variable {iface0 : Lo.Iface} {ss : Lo.Sockets}

/-- The program's calls up to the datagram, and what it calls then. -/
private def before (e : Exchange iface0 ss) {last : Lo.State}
    (rest : PublicTrace Lo ⟨e.iface1, ⟨[], none⟩, { e.added₂ with udp := e.bound₂ }⟩ last) :
    PublicTrace Lo (OwnedLoopbackExchange.initial iface0 ss) last :=
  .cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.setIpAddrs) <|
  .cons (.addUdp (.Ok e.handleA) e.added₁ e.addA) <|
  .cons (.addUdp (.Ok e.handleB) e.added₂ e.addB) <|
  .cons (.bindUdp e.handleA e.mintedA { address := none, port := 1000#u16 } (.Ok ()) e.bound₁ e.bindA) <|
  .cons (.bindUdp e.handleB e.mintedB { address := none, port := 2000#u16 } (.Ok ()) e.bound₂ e.bindB) rest

/-- Its send. -/
private def sending (e : Exchange iface0 ss) : PublicCall Lo
    ⟨e.iface1, ⟨[], none⟩, { e.added₂ with udp := e.bound₂ }⟩ (stateOf (queuedNet e) ⟨[], none⟩) :=
  .udpSendSlice e.handleA e.mintedA octet
    ⟨⟨.V4 bareIpLoopbackOctets, 2000#u16⟩, some (.V4 (Array.repeat 4#usize 0#u8))⟩ (.Ok ()) e.queued e.send

private def polling (e : Exchange iface0 ss) :
    PublicCall Lo (stateOf (queuedNet e) ⟨[], none⟩) (stateOf (sentNet e) ⟨[e.pkt], none⟩) :=
  .poll e.iface1.now .SocketStateChanged ⟨e.iface2, ⟨[e.pkt], none⟩, e.emitted⟩ e.firstPoll

/-- A taken send leaves a datagram in a row. -/
private theorem a_row_waits (start : PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) (e : Exchange iface0 ss) :
    ∃ i sock, UdpTxRow Lo.udp.fictionet_layer_udpmemoryMemoryInst e.queued.udp.rows i sock := by
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨m, reached, _⟩ := (before e (.nil _)).tablesKept first (start.tablesKept first)
  have storage := Lo.storage.udpLayer
  obtain ⟨slot, row, entry, loc, sc, tx', input, push, wrote⟩ :=
    udpSockets_send_slice_pushed storage Lo.storage.udpEntries e.send
  have inside : slot.val < m.base.udpRows.val := by
    by_contra past
    cases Library.ok_inj (input.rowAt.symm.trans
      (storage.rows.2.2.1 _ _ _ reached.udp.carrier.table.rowCount (Nat.le_of_not_lt past)))
  obtain ⟨_, _, _, held⟩ := reached.udp.carrier.rows
  obtain ⟨es, met, pay, queue⟩ := (held.body.fifo slot row inside input.rowAt).tx
  obtain ⟨_, _, _, _, pushed, _⟩ := udpQueue_push_pushed storage queue.view push
  exact ⟨slot, _, wrote.written, pushed.nonempty⟩

/-- And the socket says that it has octets to send. -/
private theorem a_status_says_so (start : PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) (e : Exchange iface0 ss) :
    ∃ status, sockets.udp_calls.UdpSockets.status Lo.udp e.queued e.handleA = ok (.Ok status) ∧ 0 < status.send_queue.val := by
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, _⟩ := (before e (.nil _)).tablesKept first (start.tablesKept first)
  obtain ⟨_, after, _⟩ := (before e (one (sending e))).tablesKept first (start.tablesKept first)
  have storage := Lo.storage.udpLayer
  obtain ⟨slot, row, entry, loc, sc, tx', input, push, wrote⟩ :=
    udpSockets_send_slice_pushed storage Lo.storage.udpEntries e.send
  have inside : slot.val < _ := Nat.lt_of_not_le fun past =>
    nomatch Library.ok_inj (input.rowAt.symm.trans (storage.rows.2.2.1 _ _ _ reached.udp.carrier.table.rowCount past))
  obtain ⟨_, _, _, held⟩ := reached.udp.carrier.rows
  obtain ⟨es, met, pay, queue⟩ := (held.body.fifo slot row inside input.rowAt).tx
  obtain ⟨_, _, _, _, pushed, _⟩ := udpQueue_push_pushed storage queue.view push
  have named : sockets.udp.UdpSockets.row_of Lo.udp e.queued e.handleA = ok (.Ok slot) := by
    cases udpSockets_send_slice_gives_up storage Lo.storage.udpEntries e.send with
    | invalidHandle refused => cases Library.ok_inj (refused.symm.trans input.rowOf)
    | named selected entries _ =>
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans input.rowOf))
      exact (entries.selects selected rfl).selected
  obtain ⟨answer, ran, seen⟩ := udpSockets_status_returns Lo.storage.udpEntries storage
    (udpQueuesRead_of_source_history storage after.udp.carrier.rows) e.handleA
  change sockets.udp_calls.UdpSockets.status Lo.udp e.queued e.handleA = _ at ran
  change UdpStatusObserved Lo.udp e.queued e.handleA answer at seen
  cases seen with
  | stale refused => cases Library.ok_inj (refused.symm.trans named)
  | missing slot' selected none_ =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (selected.symm.trans named))
    cases Library.ok_inj (none_.symm.trans wrote.written)
  | socket slot' entry' row' held' sent _ _ _ _ sendQueue _ at_ _ tx _ sendCount =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (at_.selected.symm.trans named))
    obtain rfl := Option.some.inj (Library.ok_inj (at_.rowAt.symm.trans wrote.written))
    obtain rfl := (udpTxView_unique tx pushed.after).1
    refine ⟨_, ran, ?_⟩
    show 0 < sendQueue.val
    rw [sendCount, List.map_append, List.sum_append]
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 1 _)

/-- With a datagram waiting, neither read of the next poll says never. -/
private theorem a_poll_is_due (start : PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) (e : Exchange iface0 ss)
    (now : time.Instant) :
    (∀ next, iface.InterfaceOf.poll_at Lo.tcp Lo.udp e.iface1 now (queuedNet e).sockets ≠ ok (none, next)) ∧
    (∀ next, iface.InterfaceOf.poll_delay Lo.tcp Lo.udp e.iface1 now (queuedNet e).sockets ≠ ok (none, next)) := by
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨m, reached, kept⟩ := (before e (one (sending e))).tablesKept first (start.tablesKept first)
  obtain ⟨lower, lowerRead⟩ := reached.lower_wake_returns
  obtain ⟨tcpWake, tcpRead, _⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.wake reached.tcp.1
  replace tcpRead := (TcpLayerTop.wake_mtu _ m.base.mtu).symm.trans tcpRead
  obtain ⟨udpWake, wake, seen⟩ := active_udp_wake_observed (s := e.iface1) (ss := (queuedNet e).sockets)
    Lo.storage.udpLayer.rows reached.udp.carrier.table kept.tcp.ready.resting lowerRead tcpRead
  obtain ⟨i, sock, waits⟩ := a_row_waits start e
  have due : ¬ (iface.InterfaceOf.poll_at Lo.tcp Lo.udp e.iface1 now (queuedNet e).sockets = ok (none, e.iface1) ∧
      iface.InterfaceOf.poll_delay Lo.tcp Lo.udp e.iface1 now (queuedNet e).sockets = ok (none, e.iface1)) :=
    fun both => ((seen.never_iff now).mp both).2.2 i sock waits
  obtain ⟨⟨_, _, atRun, delayRun, answer⟩⟩ := seen.reads now
  cases answer with
  | never => exact absurd ⟨atRun, delayRun⟩ due
  | dueNow => exact ⟨fun _ ran => Option.some_ne_none _ (Library.ok_pair_inj (atRun.symm.trans ran)).1, fun _ ran => Option.some_ne_none _ (Library.ok_pair_inj (delayRun.symm.trans ran)).1⟩
  | future => exact ⟨fun _ ran => Option.some_ne_none _ (Library.ok_pair_inj (atRun.symm.trans ran)).1, fun _ ran => Option.some_ne_none _ (Library.ok_pair_inj (delayRun.symm.trans ran)).1⟩

end

/-! ## The wrong ones -/

theorem idle_refuted : ¬ NetworkCallsMeet idle := by
  intro meets
  obtain ⟨_, _, _, ⟨e⟩⟩ := some_exchange
  have run := meets.1.poll Lo (queuedNet e) e.iface1.now ⟨[], none⟩
  rw [show iface.InterfaceOf.poll Lo.driver Lo.tcp Lo.udp (queuedNet e).iface.core e.iface1.now ⟨[], none⟩
    (queuedNet e).sockets = _ from e.firstPoll, Std.bind_ok] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem never_refuted : ¬ NetworkCallsMeet never := by
  intro meets
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  have run := meets.1.pollAt Lo (queuedNet e) e.iface1.now
  obtain ⟨⟨answer, core⟩, ran, told⟩ := Library.bind_ok_inv run.symm
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj told
  exact (a_poll_is_due start e _).1 core ran

/-- Nothing waits after `sleeps`, so `NeighbourMeetsItsUse.waits` takes it, and `due` refuses it. -/
theorem sleeps_waits {p : PublicProfile} (n : NetOf p) : NothingWaits (unwaited n) := ⟨rfl, rfl, rfl⟩

theorem sleeps_refuted : ¬ NeighbourMeetsItsUse sleeps := by
  intro meets
  obtain ⟨iface0, ss, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨status, ran, some_⟩ := a_status_says_so start e
  obtain ⟨_, _, never_, _⟩ := meets.due Lo (queuedNet e) (unwaited (queuedNet e)) { octets := Array.repeat 4#usize 1#u8 }
    (Array.repeat 6#usize 2#u8) e.handleA status e.iface1.now
    ⟨_, _, ⟨start⟩, ⟨before e (one (sending e))⟩⟩ rfl ran some_ (Int.le_refl _)
  cases Library.ok_inj never_

theorem neverDelay_refuted : ¬ NetworkCallsMeet neverDelay := by
  intro meets
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  have run := meets.1.pollDelay Lo (queuedNet e) e.iface1.now
  obtain ⟨⟨answer, core⟩, ran, told⟩ := Library.bind_ok_inv run.symm
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj told
  exact (a_poll_is_due start e _).2 core ran

open private loopback_sent from StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange

theorem reads_refuted : ¬ NetworkCallsMeet reads := by
  intro meets
  obtain ⟨_, _, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, _⟩ := (before e (.cons (sending e) (one (polling e)))).tablesKept first (start.tablesKept first)
  have both := meets.1.pollEgress Lo (sentNet e) e.iface2.now ⟨[e.pkt], none⟩
  simp only [reads] at both
  rw [show iface.InterfaceOf.poll Lo.driver Lo.tcp Lo.udp (sentNet e).iface.core e.iface2.now ⟨[e.pkt], none⟩
    (sentNet e).sockets = _ from e.secondPoll, Std.bind_ok] at both
  obtain ⟨⟨answer, core, dev, sockets⟩, ran, told⟩ := Library.bind_ok_inv both.symm
  obtain ⟨rfl, same⟩ := Library.ok_pair_inj told
  obtain ⟨_, rfl⟩ := Prod.mk.inj same
  obtain ⟨_, _, valid, _⟩ := public_call_steps (p := Lo)
    (.pollEgress (before := stateOf (sentNet e) ⟨[e.pkt], none⟩) e.iface2.now _ ⟨core, _, sockets⟩ ran) reached
  obtain ⟨_, _, _, _, wrote, _⟩ := valid.device
  have queue := loopback_sent wrote
  cases queue

theorem leavesFrame_refuted : ¬ NetworkCallsMeet leavesFrame := by
  intro meets
  obtain ⟨_, _, _, ⟨e⟩⟩ := some_exchange
  have run := meets.1.pollIngressSingle Lo (sentNet e) e.iface2.now ⟨[e.pkt], none⟩
  obtain ⟨⟨answer, core, dev, sockets⟩, ran, told⟩ := Library.bind_ok_inv run.symm
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj told
  obtain ⟨_, _, _, _, _, ready, frame, made⟩ := (ingress_single_run_iff
    (start := stateOf (sentNet e) ⟨[e.pkt], none⟩) (out := ⟨core, dev, sockets⟩)).mp ran
  obtain ⟨said, quiet⟩ := made.receive.none_iff
  have asked := (quiet (said.mp rfl)).2
  rw [made.device] at asked
  cases (Prod.mk.inj (Library.ok_inj asked)).1

theorem refuses_refuted : ¬ NetworkCallsMeet refuses := by
  intro meets
  obtain ⟨iface0, ss, _, ⟨e⟩⟩ := some_exchange
  let octets : Std.Array U8 4#usize := Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)
  let mine : Slice IpCidr := Slice.from [{ address := .Ipv4 { octets }, prefix_len := 32#u8 }] (by scalar_tac)
  have run := meets.2.1.setIpAddrs Lo { iface := { core := iface0 }, sockets := ss } mine bareIpLoopbackCidrs
    (by simp [mine]) (by simp [mine, bareIpLoopbackCidrs, givenCidr, givenAddress, octets])
  rw [show iface.InterfaceOf.set_ip_addrs iface0 bareIpLoopbackCidrs = _ from e.setIpAddrs, Std.bind_ok] at run
  obtain ⟨_, _, told⟩ := Library.bind_ok_inv (show _ = _ from run.symm)
  cases (Prod.mk.inj (Result.ok_injective told)).1

def anyAddress : IpAddress := .Ipv4 { octets := Array.repeat 4#usize 0#u8 }

/-- A route by 0.0.0.0. -/
def route : Route :=
  { cidr := { address := anyAddress, prefix_len := 0#u8 }, via_router := anyAddress, preferred_until := none, expires_at := none }

theorem cuts_refuted : ¬ NetworkCallsMeet cuts := by
  intro meets
  obtain ⟨iface0, ss, _, _⟩ := some_exchange
  let nine : Slice Route := Slice.from (List.replicate 9 route) (by scalar_tac)
  have long : 8 < nine.length := by simp [nine]
  have run := meets.2.1.tooManyRoutes Lo { iface := { core := iface0 }, sockets := ss } nine long
  simp only [cuts, long, ↓reduceIte] at run
  cases (Prod.mk.inj (Result.ok_injective run)).1

theorem takesNoRoute_refuted : ¬ NetworkCallsMeet takesNoRoute := by
  intro meets
  obtain ⟨iface0, ss, _, _⟩ := some_exchange
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := ss }
  rcases meets.2.1.routesFit Lo n n (Slice.from [route] (by scalar_tac)) .RouteTableFull rfl with long | ⟨r, mem, router, by_, group⟩
  · simp at long
  · obtain rfl : r = route := by simpa using mem
    cases by_
    revert group
    decide

theorem forgets_refuted : ¬ NetworkCallsMeet forgets := by
  intro meets
  obtain ⟨_, _, _, ⟨e⟩⟩ := some_exchange
  obtain ⟨held, shown, read, told, same⟩ := meets.2.1.ipAddrs Lo (queuedNet e)
  obtain rfl := Library.ok_inj told
  have holds : held.val = bareIpLoopbackCidrs.val := by
    rcases set_ip_addrs_made e.setIpAddrs with ⟨_, no, _⟩ | ⟨addrs, _, _, _, _, _, mid, listed, _, _, _, _, next⟩
    · cases no
    · obtain ⟨given, made, _, list⟩ := (IpGiven.given_addrs_of_spec bareIpLoopbackCidrs).2 (by simp [bareIpLoopbackCidrs])
      obtain rfl := Option.some.inj (Library.ok_inj (made.symm.trans listed))
      obtain ⟨s, slice, is⟩ := IpGiven.given_addrs_as_slice given
      have at_ : (queuedNet e).iface.core.cx.given_addrs = given :=
        (congrArg (fun i : Lo.Iface => i.cx.given_addrs) next).trans rfl
      unfold iface.InterfaceOf.ip_addrs at read
      rw [at_] at read
      obtain rfl := Library.ok_inj (slice.symm.trans read)
      exact is.trans list
  rw [holds] at same
  simp [bareIpLoopbackCidrs] at same

theorem denies_refuted : ¬ NetworkCallsMeet denies := by
  intro meets
  obtain ⟨iface0, ss, _, _⟩ := some_exchange
  have run := meets.2.2.2.1.anyIp Lo { iface := { core := iface0 }, sockets := ss }
  simp only [denies, Stack.any_ip, fictionet_layer_ip.Ip.any_ip, Std.bind_ok] at run
  exact absurd (Library.ok_inj run) (by simp)

theorem deaf_refuted : ¬ NetworkCallsMeet deaf := by
  intro meets
  obtain ⟨iface0, ss, _, _⟩ := some_exchange
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := ss }
  have kept (limit : Usize) : iface0.stack.link.receive_limit = limit := by
    obtain ⟨stack, ran, told⟩ := Library.bind_ok_inv (meets.2.2.1.setReceiveLimit Lo n limit).symm
    have stored := interface_set_receive_limit iface0 limit
    rw [StackEffect.interface_stack_mut_eq, Std.bind_ok] at stored
    change Std.bind (Stack.set_receive_limit iface0.stack limit) (fun left => ok { iface0 with stack := left }) = _ at stored
    rw [show Stack.set_receive_limit iface0.stack limit = ok stack from ran, Std.bind_ok] at stored
    have same := congrArg (fun n : NetOf Lo => n.iface.core.stack.link.receive_limit) (Library.ok_inj told)
    exact same.symm.trans (congrArg (fun i : Lo.Iface => i.stack.link.receive_limit) (Library.ok_inj stored))
  cases (kept 1#usize).symm.trans (kept 2#usize)

theorem anyGroup_refuted : ¬ NetworkCallsMeet anyGroup := by
  intro meets
  obtain ⟨iface0, ss, start, _⟩ := some_exchange
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, ready⟩ := reached.multicastReady
  let host : IpAddress := .Ipv4 { octets := Array.repeat 4#usize 1#u8 }
  have run := meets.2.2.1.joinGroup Lo ⟨ok⟩ { iface := { core := iface0 }, sockets := ss } host
  simp only [anyGroup, Std.bind_ok, host] at run
  obtain ⟨⟨joined, stack⟩, ran, told⟩ := Library.bind_ok_inv run.symm
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj told
  obtain ⟨_, receipt, _⟩ := multicast_call_receipt (call := .join4 _) ready ran
  have group : FictionetSpec.Ip.igmpReportableGroup (number4 { octets := Array.repeat 4#usize 1#u8 }).bv := by
    cases receipt with
    | ringFull _ groups => exact groups.1.reportable
    | queued _ groups => exact groups.1.reportable
  have multicast : (number4 { octets := Array.repeat 4#usize 1#u8 }).bv.toNat / 2 ^ 28 = 14 := group.1
  revert multicast
  decide

theorem sameList_refuted : ¬ NetworkCallsMeet sameList := by
  intro meets
  obtain ⟨iface0, ss, _, _⟩ := some_exchange
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := ss }
  let one_ : IpCidr := { address := .Ipv4 { octets := Array.repeat 4#usize 1#u8 }, prefix_len := 32#u8 }
  obtain ⟨none_, read, empty⟩ := meets.2.2.2.2.1.shown Lo n n (Slice.from [] (by scalar_tac)) rfl
  obtain ⟨some_, again, full⟩ := meets.2.2.2.2.1.shown Lo n n (Slice.from [one_] (by scalar_tac)) rfl
  cases Library.ok_inj (read.symm.trans again)
  rw [empty] at full
  simp at full

theorem crowds_refuted : ¬ NetworkCallsMeet crowds := by
  intro meets
  obtain ⟨iface0, ss, start, _⟩ := some_exchange
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := ss }
  let one_ : IpCidr := { address := .Ipv4 { octets := Array.repeat 4#usize 1#u8 }, prefix_len := 32#u8 }
  let five : Slice IpCidr := Slice.from [one_, one_, one_, one_, one_] (by scalar_tac)
  have refused := meets.2.2.2.2.1.fits Lo n five ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩ fun fits => by
    have four := fits.2.1
    rw [List.filter_eq_self.mpr fun c mem => by
      have same : c = one_ := by simpa [five] using mem
      rw [same]; exact @decide_eq_true _ (Classical.propDecidable _) trivial] at four
    exact absurd four (by simp [five])
  have long : 4 < five.length := by simp [five]
  simp only [crowds, ite_eq_left long] at refused
  cases (Prod.mk.inj (Library.ok_inj refused)).1

/-- The clock of the TCP sockets shows that the interface was not asked to catch up. -/
theorem late_refuted : ¬ NetworkCallsMeet late := by
  intro meets
  obtain ⟨iface0, ss, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, _⟩ := (PublicTrace.cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.setIpAddrs)
    (.nil _)).tablesKept first (start.tablesKept first)
  let octets : Std.Array U8 4#usize := Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)
  let mine : Slice IpCidr := Slice.from [{ address := .Ipv4 { octets }, prefix_len := 32#u8 }] (by scalar_tac)
  have given : (givenCidrs mine) = bareIpLoopbackCidrs := by
    apply Slice.ext
    rw [givenCidrs_whole (by simp [mine])]
    simp [mine, bareIpLoopbackCidrs, givenCidr, givenAddress, octets]
  have at_ (now : U64) : now = e.iface1.stack.last_now := by
    let n : NetOf Lo := { iface := { core := iface0 }, sockets := { ss with tcp := { ss.tcp with now } } }
    have run := meets.2.1.setIpAddrs Lo n mine bareIpLoopbackCidrs
      (by simp [mine]) (by simp [mine, bareIpLoopbackCidrs, givenCidr, givenAddress, octets])
    simp only [late, given] at run
    rw [show iface.InterfaceOf.set_ip_addrs n.iface.core bareIpLoopbackCidrs = _ from e.setIpAddrs, Std.bind_ok,
      Std.bind_ok] at run
    obtain ⟨⟨core, sockets⟩, ran, told⟩ := Library.bind_ok_inv run.symm
    have same := (Prod.mk.inj (Result.ok_injective told)).2
    rw [show iface.InterfaceOf.poll_maintenance Lo.tcp Lo.udp e.iface1 _ n.sockets =
      iface.InterfaceOf.poll_maintenance Lo.tcp Lo.udp e.iface1 _ ss by simp only [poll_maintenance_eq]; rfl] at ran
    have clock := reached.poll_maintenance_sets_tcp_clock ran
    have core_ : core = e.iface1 := congrArg (fun n : NetOf Lo => n.iface.core) same
    have sockets_ : sockets = n.sockets := congrArg (fun n : NetOf Lo => n.sockets) same
    rw [core_, sockets_] at clock
    exact clock
  cases (at_ 1#u64).trans (at_ 2#u64).symm

theorem leavesRecord_refuted : ¬ NetworkCallsMeet leavesRecord := by
  intro meets
  obtain ⟨iface0, ss, start, ⟨e⟩⟩ := some_exchange
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  let octets : Std.Array U8 4#usize := Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide)
  let mine : Slice IpCidr := Slice.from [{ address := .Ipv4 { octets }, prefix_len := 32#u8 }] (by scalar_tac)
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := ss }
  have given : (givenCidrs mine) = bareIpLoopbackCidrs := by
    apply Slice.ext
    rw [givenCidrs_whole (by simp [mine])]
    simp [mine, bareIpLoopbackCidrs, givenCidr, givenAddress, octets]
  obtain ⟨_, reached, _⟩ := (PublicTrace.cons (.setIpAddrs bareIpLoopbackCidrs true e.iface1 e.setIpAddrs)
    (.nil _)).tablesKept first (start.tablesKept first)
  obtain ⟨core, sockets, ran⟩ := reached.pollMaintenance_returns (fun reached => reached.routes_due_returns)
    (addressesSet_owned _ _ _ _) ⟨0#i64⟩
  have run : ∃ next : NetOf Lo, nativeNetwork.setIpAddrs Lo n mine = ok (.Ok (), next) := by
    refine ⟨{ iface := { core }, sockets }, (set_ip_addrs_eq n mine).trans ?_⟩
    rw [given, show iface.InterfaceOf.set_ip_addrs n.iface.core bareIpLoopbackCidrs = _ from e.setIpAddrs, Std.bind_ok]
    simp only [↓reduceIte]
    rw [show iface.InterfaceOf.poll_maintenance Lo.tcp Lo.udp e.iface1 ⟨0#i64⟩ n.sockets = _ from ran, Std.bind_ok]
  obtain ⟨next, run⟩ := run
  have none_ := meets.2.2.2.2.1.told Lo n _ mine ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩ (by
    change (nativeNetwork.setIpAddrs Lo n mine >>= _) = _
    rw [run]
    exact Std.bind_ok _ _)
  cases none_

theorem untold_refuted : ¬ NetworkCallsMeet untold := by
  intro meets
  obtain ⟨iface0, ss, start, _⟩ := some_exchange
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  let address : fictionet_net.core.net.ip_addr.Ipv4Addr := { octets := Array.repeat 4#usize 1#u8 }
  let link : fictionet_net.wire.EthernetAddress := Array.repeat 6#usize 2#u8
  obtain ⟨stack, told, ran⟩ := PublicAsk.learnNeighbour4_returns first (start.tablesKept first).link
    (number4 address) link
  obtain ⟨_, _, ip, learned, ipTold, heard, _⟩ := StackEffect.learn_neighbour4_ran ran
  obtain ⟨host, us, clears, unblocks, _⟩ := StackEffect.socket_unblocked_ran heard
  -- The same network, its TCP sockets with no mark that they may send.
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := { ss with tcp := { ss.tcp with input := false } } }
  have heard_ : (ofSockets Lo).unblocked n.sockets = ok { n.sockets with
      tcp := { n.sockets.tcp with due_at := 0#u64, input := true, touched := true, host := host }, udp := us } := by
    change sockets.upper.SocketSet.unblocked_cold Lo.tcp Lo.udp n.sockets = _
    unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    rw [Std.bind_ok]
    simp only [n, clears, unblocks, Std.bind_ok]
  have again := StackEffect.learn_neighbour4_of (above := ofSockets Lo) (s := n.iface.core.stack) learned ipTold heard_
  have run := meets.2.2.1.learnNeighbour4 Lo n address link
  simp only [untold, again, Std.bind_ok] at run
  have marked := congrArg (fun n : NetOf Lo => n.sockets.tcp.input) (Library.ok_inj run)
  cases marked

/-- A real use: the constructors' network, its addresses set, a datagram sent, and the poll that puts it
on the wire. -/
theorem real_use : ∃ (initial : Lo.State) (fresh ready sent : NetOf Lo) (pkt : Slice U8) (now : Instant),
    Nonempty (PublicNetStart Lo initial) ∧ stateOf fresh initial.dev = initial ∧
      iface.InterfaceOf.set_ip_addrs fresh.iface.core bareIpLoopbackCidrs = ok (true, ready.iface.core) ∧
      Nonempty (PublicTrace Lo initial (stateOf ready ⟨[], none⟩)) ∧
      iface.InterfaceOf.poll Lo.driver Lo.tcp Lo.udp ready.iface.core now ⟨[], none⟩ ready.sockets =
        ok (.SocketStateChanged, sent.iface.core, ⟨[pkt], none⟩, sent.sockets) := by
  obtain ⟨iface0, ss, start, ⟨e⟩⟩ := some_exchange
  exact ⟨_, { iface := { core := iface0 }, sockets := ss }, queuedNet e, sentNet e, e.pkt, e.iface1.now, ⟨start⟩, rfl,
    e.setIpAddrs, ⟨before e (one (sending e))⟩, e.firstPoll⟩

#print axioms idle_refuted
#print axioms never_refuted
#print axioms neverDelay_refuted
#print axioms sleeps_waits
#print axioms sleeps_refuted
#print axioms reads_refuted
#print axioms leavesFrame_refuted
#print axioms refuses_refuted
#print axioms cuts_refuted
#print axioms takesNoRoute_refuted
#print axioms forgets_refuted
#print axioms denies_refuted
#print axioms deaf_refuted
#print axioms anyGroup_refuted
#print axioms sameList_refuted
#print axioms crowds_refuted
#print axioms late_refuted
#print axioms leavesRecord_refuted
#print axioms untold_refuted
#print axioms real_use

end NetAccept.NetworkWrong
