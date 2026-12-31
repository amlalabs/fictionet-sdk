import StackProofs.Top.Glue.ClockedSockets
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollPull
import StackProofs.Effect.Sockets.EndEgressPoll
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Effect.Iface.RoutesDue

/-! # A whole public poll keeps the TCP table ready -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Storage
open TcpTop (TcpHostSound tcp_wake_max_iff)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem advance_time_bound {s timed : ifaceOn! lm im} {timestamp eff : time.Instant}
    (bound : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now) (ss : Socks)
    (run : iface.InterfaceOf.advance_time lm.mem im.mem s timestamp = ok (eff, timed)) :
    timed.stack.last_now ≤ facade.MAX_INSTANT_MS ∧ timed.stack.link.medium = s.stack.link.medium := by
  obtain ⟨_, timed', ran, _, _, _, stack, _, _, kept, _⟩ :=
    advance_time_related s timestamp ss (control := ⟨.First, .Nothing, .Nothing⟩) rfl
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  exact ⟨(kept bound clock).2.1, by rw [stack]⟩

/-- The configuration a poll applies first leaves the stack's clock and medium. -/
theorem routes_due_clock {timed cfg : ifaceOn! lm im}
    (run : (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok cfg) :
    cfg.stack.last_now = timed.stack.last_now ∧ cfg.stack.link.medium = timed.stack.link.medium := by
  split at run
  · rw [StackEffect.routes_due_eq] at run
    obtain ⟨⟨applied, stack⟩, configured, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨refused, accepted⟩ := stack_configure_return_fields configured
    cases applied with
    | false => rw [refused rfl]; exact ⟨rfl, rfl⟩
    | true => exact ⟨(accepted rfl).2.1, (stack_configure_factor configured).2.1.1⟩
  · cases Library.ok_inj run; exact ⟨rfl, rfl⟩

/-- From the clock step on, the part of a public poll before egress keeps the TCP sockets, with their clock at the stack's,
as a poll does, and leaves the stack's clock where the facade can read it. -/
theorem poll_before_egress_tcp_polled
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {start : State} {timestamp : time.Instant} {input : PollEgressInput lm im D TM UM TE UE B G C O U P Rows Addr}
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    ∃ eff timed, iface.InterfaceOf.advance_time lm.mem im.mem start.ifaceState timestamp = ok (eff, timed) ∧
      TcpSocketsPolled tcp input.state.ifaceState.stack.last_now
        (clockedSockets start.sockets input.state.ifaceState.stack.last_now timed.clockMicros).tcp input.state.sockets.tcp ∧
      input.state.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨_, isIpEq, _⟩ := pollBeforeEgress_medium_and_isIp run
  obtain ⟨tick, timed, cfg, synced, advance, routes, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp run
  obtain ⟨timedBound, timedMedium⟩ := advance_time_bound bound clock start.sockets advance
  obtain ⟨cfgClock, cfgMedium⟩ := routes_due_clock routes
  have cfgBound : cfg.stack.last_now ≤ facade.MAX_INSTANT_MS := by rw [cfgClock]; exact timedBound
  refine ⟨tick, timed, advance, ?_⟩
  have sync : TcpSocketsPolled tcp cfg.stack.last_now (clockedSockets start.sockets cfg.stack.last_now timed.clockMicros).tcp
      synced.tcp := by
    rw [cfgClock]
    cases first with
    | matched _ => exact .refl _
    | regular _ _ run => exact sync_sockets_slow_tcp_polled tcpRows run
    | bootstrap _ _ _ run =>
      split at run
      · exact sync_sockets_slow_tcp_polled tcpRows run
      · cases Library.ok_inj run; exact .refl _
  cases rest with
  | regular firstPull rx pull =>
    obtain ⟨prePulled, preClock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) tcpRows tcpEntries cfgBound firstPull
    have preMed := pull_phase_keeps_medium tcp udp firstPull
    have medium := medium_of_isIpMediumBool (isIpEq.trans (by rw [← timedMedium, ← cfgMedium, ← preMed]))
    obtain ⟨received, rxClock⟩ := receive_frames_tcp_polled (reads := cfg.stack.last_now) tcpRows
      (fun _ => ⟨medium.1, medium.2.1⟩) preClock.ge rx
    obtain ⟨pulled, pullClock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) tcpRows tcpEntries
      (by rw [rxClock, preClock]; exact cfgBound) pull
    dsimp only
    rw [pullClock, rxClock, preClock]
    exact ⟨((sync.trans prePulled).trans received).trans pulled, cfgBound⟩
  | bootstrap refresh firstPull prepare acquire rx clear lastPull _ =>
    have refreshed {out : Socks} {active : Bool}
        (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp synced = ok (active, out)) :
        TcpSocketsPolled tcp cfg.stack.last_now synced.tcp out.tcp := by
      unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at refresh
      obtain ⟨_, _, refresh⟩ := Library.bind_ok_inv refresh
      obtain ⟨_, _, refresh⟩ := Library.bind_ok_inv refresh
      exact .of_eq (by rw [← (Library.ok_pair_inj refresh).2])
    have acquiring {a b : stackOn! lm im} {active : Bool} (run : Stack.set_acquiring4 lm.mem im.mem a active = ok b) :
        b.last_now = a.last_now := by
      unfold Stack.set_acquiring4 at run
      split at run <;> (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; rfl)
    obtain ⟨p1, c1⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) tcpRows tcpEntries cfgBound firstPull
    have p2 := prepare_sockets_bootstrap_tcp_polled (reads := cfg.stack.last_now) tcpRows prepare
    have c2 := acquiring acquire
    obtain ⟨p3, c3⟩ := receive_frames_tcp_polled (reads := cfg.stack.last_now) tcpRows (fun h => by cases h) (c2.trans c1).ge rx
    have c4 := acquiring clear
    obtain ⟨p5, c5⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) tcpRows tcpEntries
      (by dsimp only; rw [c4, c3]; dsimp only; rw [c2, c1]; exact cfgBound) lastPull
    dsimp only
    rw [c5]; dsimp only; rw [c4, c3]; dsimp only; rw [c2, c1]
    exact ⟨((((sync.trans (refreshed refresh)).trans p1).trans p2).trans p3).trans p5, cfgBound⟩

/-- The TCP sockets after a poll at the stack's time `reads`: moved by its phases, and swept if the poll ends
with egress. -/
inductive TcpTablePolled (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (reads : U64) (before : sockets.tcp.TcpSockets TM TE B G C O) (after : Socks) : Prop
  | polled (kept : TcpSocketsPolled tcp reads before after.tcp)
  | swept {mid last : Socks} {swept : Bool} (kept : TcpSocketsPolled tcp reads before mid.tcp)
      (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp mid = ok (swept, last))
      (same : after.tcp = last.tcp := by rfl)

/-- The end of a poll that sends: TCP's reports are a phase, and then the sweep. -/
theorem TcpTablePolled.ended
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {reads now : U64} {before : sockets.tcp.TcpSockets TM TE B G C O} {mid last : Socks} {swept : Bool}
    (bound : now ≤ facade.MAX_INSTANT_MS) (kept : TcpSocketsPolled tcp reads before mid.tcp)
    (run : sockets.upper.SocketSet.end_egress_poll tcp udp mid now = ok (swept, last)) :
    TcpTablePolled tcp udp reads before last :=
  let ⟨_, kept, sweep⟩ := StackEffect.socketSet_end_egress_poll_keeps run
    (I := fun told => TcpSocketsPolled tcp reads before told.tcp) kept
    fun tell => kept.trans (pull_tcp_tcp_polled tcpRows tcpEntries bound tell)
  .swept kept sweep

/-- The end of a poll that takes one frame: what TCP holds back waits from here, and then the sweep. -/
theorem TcpTablePolled.finished
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {reads : U64} {before : sockets.tcp.TcpSockets TM TE B G C O} {mid last after : Socks} {swept : Bool}
    (bound : reads ≤ facade.MAX_INSTANT_MS) (kept : TcpSocketsPolled tcp reads before mid.tcp)
    (run : sockets.upper.SocketSet.finish_poll tcp udp mid reads = ok (swept, last))
    (same : after.tcp = last.tcp := by rfl) : TcpTablePolled tcp udp reads before after :=
  let ⟨host, waits, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp run
  .swept (kept.trans (.of_host (before := mid.tcp) (after := { mid.tcp with host, now := reads }) rfl rfl rfl
    (.of_held_text_waits · waits) (fun laws _ => .of_held_text_waits laws le_rfl waits) (fun _ => rfl)
    (fun idle => idle.held_text_waits tcpRows (stack_time_low bound) waits)
    fun laws same => ⟨same, .of_held_text_waits laws waits⟩)) sweep same

/-- A table whose clock is at `reads` stays there. -/
theorem TcpTablePolled.clock {reads : U64} {before : sockets.tcp.TcpSockets TM TE B G C O} {after : Socks}
    (moved : TcpTablePolled tcp udp reads before after)
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (at_ : before.now = reads) : after.tcp.now = reads := by
  cases moved with
  | polled kept => exact kept.clock at_
  | swept kept sweep same =>
    rw [same]; exact (finish_egress_poll_bookkeeping tcpRows sweep).nowKept.trans (kept.clock at_)

/-- The count of named sockets is still the number of tags, and with none named and nothing pending
the TCP layer has no deadline. -/
theorem TcpTablePolled.ready {reads : U64} {before : sockets.tcp.TcpSockets TM TE B G C O} {after : Socks}
    (moved : TcpTablePolled tcp udp reads before after)
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (sound : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst before.host) (ready : TcpTableReady tcp before) :
    TcpTableReady tcp after.tcp := by
  have rests {one : sockets.tcp.TcpSockets TM TE B G C O} (polled : TcpSocketsPolled tcp reads before one)
      (none : one.count = 0#usize) (quiet : one.pending = false) :
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcp.fictionet_layer_tcpmemoryMemoryInst one.host = ok core.num.U64.MAX := by
    have none := polled.count.symm.trans none
    have start := ready.resting none (polled.pending quiet)
    have rested := polled.rest none quiet (.of_rest ((tcp_wake_max_iff _ tcpRows sound).1 start) sound)
    exact (tcp_wake_max_iff _ tcpRows rested.sound).2 rested.rest
  cases moved with
  | polled kept => exact ⟨ready.entries.keep kept.count (.of_meta kept.entries), rests kept⟩
  | swept kept sweep same =>
    rw [same]
    obtain ⟨count, tags⟩ := finish_egress_poll_tcp_tags tcpEntries sweep
    exact ⟨ready.entries.keep (count.trans kept.count) ((TcpTagsKept.of_meta kept.entries).trans tags),
      tcp_finish_egress_poll_idle_wake tcp udp sweep fun _ none quiet => rests kept none quiet⟩

/-- From its clock step on, a public poll on a reached state moves the table as a poll does. -/
theorem public_poll_tcp_table_polled
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (returned : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ eff timed, iface.InterfaceOf.advance_time lm.mem im.mem start.ifaceState timestamp = ok (eff, timed) ∧
      TcpTablePolled tcp udp out.ifaceState.stack.last_now
        (clockedSockets start.sockets out.ifaceState.stack.last_now timed.clockMicros).tcp out.sockets := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨eff, timed, advance, before, inputBound⟩ := poll_before_egress_tcp_polled tcpRows tcpEntries bound clock prepared
  have loop := egress_loop_tcp_polled tcpRows tcpEntries egress
  rw [← same, loop.clock]
  exact ⟨eff, timed, advance, .ended tcpRows tcpEntries (loop.clock ▸ inputBound) (before.trans (loop.tcp inputBound)) sweep⟩

/-- The clock step that begins a poll keeps the table ready. -/
theorem TcpTableReady.clocked
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {ss : Socks} (sound : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host)
    (ready : TcpTableReady tcp ss.tcp) (now micros : U64) :
    TcpTableReady tcp (clockedSockets ss now micros).tcp :=
  ⟨⟨ready.entries.read⟩, fun none quiet =>
    have rest := (tcp_wake_max_iff _ tcpRows sound).1 (ready.resting none quiet)
    (tcp_wake_max_iff _ tcpRows (host := { ss.tcp.host with micros }) { sound with }).2 { rest with }⟩

/-- A public poll on a reached state keeps the TCP table ready. -/
theorem public_poll_keeps_tcp_table
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (sound : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst start.sockets.tcp.host)
    (ready : TcpTableReady tcp start.sockets.tcp)
    (returned : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    TcpTableReady tcp out.sockets.tcp :=
  let ⟨_, _, _, moved⟩ := public_poll_tcp_table_polled tcpRows tcpEntries bound clock returned
  moved.ready tcpRows tcpEntries { sound with } (ready.clocked tcpRows sound _ _)

/-- After a public poll the TCP table's clock is the stack's. -/
theorem public_poll_sets_tcp_clock
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (returned : iface.InterfaceOf.poll lm.mem im.mem driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    out.sockets.tcp.now = out.ifaceState.stack.last_now :=
  let ⟨_, _, _, moved⟩ := public_poll_tcp_table_polled tcpRows tcpEntries bound clock returned
  moved.clock tcpRows rfl

end StackGlue.Poll
