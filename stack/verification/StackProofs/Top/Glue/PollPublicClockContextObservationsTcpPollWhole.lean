import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpTable
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollClosingSweep

/-! # A whole public poll keeps the TCP table ready -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem advance_time_bound {s timed : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (bound : s.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms s.now.micros = ok s.stack.last_now) (ss : Socks)
    (run : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed)) :
    timed.stack.last_now ≤ facade.MAX_INSTANT_MS ∧ timed.stack.link.medium = s.stack.link.medium := by
  obtain ⟨_, timed', ran, _, _, _, stack, _, _, kept, _⟩ :=
    advance_time_related s timestamp ss (control := ⟨.First, .Nothing, .Nothing⟩) rfl
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  exact ⟨(kept bound clock).2.1, by rw [stack]⟩

/-- The configuration a poll applies first leaves the stack's clock and medium. -/
theorem routes_due_clock {timed cfg : iface.InterfaceOf R MB}
    (run : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    cfg.stack.last_now = timed.stack.last_now ∧ cfg.stack.link.medium = timed.stack.link.medium := by
  split at run
  · unfold iface.InterfaceOf.routes_due at run
    obtain ⟨⟨applied, stack⟩, configured, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨refused, accepted⟩ := stack_configure_return_fields configured
    cases applied with
    | false => rw [refused rfl]; exact ⟨rfl, rfl⟩
    | true => exact ⟨(accepted rfl).2.1, (stack_configure_factor configured).2.1.1⟩
  · cases Library.ok_inj run; exact ⟨rfl, rfl⟩

/-- The part of a public poll before egress keeps the TCP sockets, with their clock at the stack's,
as a poll does, and leaves the stack's clock where the facade can read it. -/
theorem poll_before_egress_tcp_polled
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {start : State} {timestamp : time.Instant} {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    TcpSocketsPolled tcp input.state.ifaceState.stack.last_now
        (clockedSockets start.sockets input.state.ifaceState.stack.last_now).tcp input.state.sockets.tcp ∧
      input.state.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨_, isIpEq, _⟩ := pollBeforeEgress_medium_and_isIp run
  obtain ⟨tick, timed, cfg, synced, advance, routes, first, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp run
  obtain ⟨timedBound, timedMedium⟩ := advance_time_bound bound clock start.sockets advance
  obtain ⟨cfgClock, cfgMedium⟩ := routes_due_clock routes
  have cfgBound : cfg.stack.last_now ≤ facade.MAX_INSTANT_MS := by rw [cfgClock]; exact timedBound
  have sync : TcpSocketsPolled tcp cfg.stack.last_now (clockedSockets start.sockets cfg.stack.last_now).tcp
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
    obtain ⟨received, rxClock⟩ := receive_frames_tcp_polled (reads := cfg.stack.last_now) tcpRows (fun _ => ⟨medium.1, medium.2.1⟩) rx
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
    have acquiring {a b : Stack R MB} {active : Bool} (run : Stack.set_acquiring4 a active = ok b) :
        b.last_now = a.last_now := by
      unfold Stack.set_acquiring4 at run
      split at run <;> (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; rfl)
    obtain ⟨p1, c1⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) tcpRows tcpEntries cfgBound firstPull
    have p2 := prepare_sockets_bootstrap_tcp_polled (reads := cfg.stack.last_now) tcpRows prepare
    have c2 := acquiring acquire
    obtain ⟨p3, c3⟩ := receive_frames_tcp_polled (reads := cfg.stack.last_now) tcpRows (fun h => by cases h) rx
    have c4 := acquiring clear
    obtain ⟨p5, c5⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) tcpRows tcpEntries
      (by dsimp only; rw [c4, c3]; dsimp only; rw [c2, c1]; exact cfgBound) lastPull
    dsimp only
    rw [c5]; dsimp only; rw [c4, c3]; dsimp only; rw [c2, c1]
    exact ⟨((((sync.trans (refreshed refresh)).trans p1).trans p2).trans p3).trans p5, cfgBound⟩

/-- A public poll on a reached state keeps the TCP table ready: the count of
named sockets is the number of tags, and with none named and nothing pending
the TCP layer has no deadline. -/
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
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    TcpTableReady tcp out.sockets.tcp := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, _, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨before, inputBound⟩ := poll_before_egress_tcp_polled tcpRows tcpEntries bound clock prepared
  have polled := (TcpSocketsPolled.clocked start.sockets).trans
    (before.trans ((egress_loop_tcp_polled tcpRows egress).tcp inputBound))
  obtain ⟨sweptCount, sweptTags⟩ := finish_egress_poll_tcp_tags tcpEntries sweep
  refine ⟨ready.entries.keep (sweptCount.trans polled.count) ((TcpTagsKept.of_meta polled.entries).trans sweptTags),
    tcp_finish_egress_poll_idle_wake tcp udp sweep fun _ none quiet => ?_⟩
  obtain ⟨startQuiet, idle⟩ := polled.rest (polled.count.symm.trans none) quiet
  have start := ready.resting (polled.count.symm.trans none) startQuiet
  have rested := idle ⟨(tcp_wake_max_iff _ tcpRows sound).1 start, sound⟩
  exact (tcp_wake_max_iff _ tcpRows rested.sound).2 rested.rest

/-- After a public poll the TCP table's clock is the stack's. -/
theorem public_poll_sets_tcp_clock
    (tcpRows : RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (bound : start.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (clock : fictionet_core.clock.micros_to_ms start.ifaceState.now.micros = ok start.ifaceState.stack.last_now)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    out.sockets.tcp.now = out.ifaceState.stack.last_now := by
  obtain ⟨input, mid, changed, swept, prepared, egress, sweep, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨before, inputBound⟩ := poll_before_egress_tcp_polled tcpRows tcpEntries bound clock prepared
  have loop := egress_loop_tcp_polled tcpRows egress
  rw [← same, loop.clock, (finish_egress_poll_bookkeeping tcpRows sweep).nowKept]
  exact (loop.tcp inputBound).clock (before.clock rfl)

#print axioms public_poll_keeps_tcp_table
#print axioms public_poll_sets_tcp_clock

end StackGlue.Poll
