import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun

/-! # The polls keep the TCP table ready

`poll`, `poll_ingress_single` and `poll_egress` name no socket and let none go, so the table still
counts its named sockets, and rests when it has none (`TcpTableReady`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {timestamp : time.Instant}

/-- The clock a poll reads is the one the clock step left, in the range the facade can give. -/
private theorem PublicReached.poll_clock (reached : PublicReached p before m) {eff : time.Instant} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    timed.stack.last_now = cfg.stack.last_now ∧ cfg.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨_, timed', ran, _, _, _, _, _, _, kept, _⟩ := advance_time_related before.ifaceState timestamp
    before.sockets (control := ⟨.First, .Nothing, .Nothing⟩) rfl
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans advance)
  have same := (routes_due_clock routes).1
  exact ⟨same.symm, same ▸ (kept reached.lower.maxTime reached.lower.timeRead).2.1⟩

theorem PublicReached.tcp_host_sound (reached : PublicReached p before m) :
    TcpHostSound p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host := by
  obtain ⟨rows, clock, ring, order⟩ := tcp_host_sound_of_open_resolution reached.tcp
  exact ⟨rows, clock, ring, order⟩

private theorem PublicReached.polled_ready (reached : PublicReached p before m)
    (ready : TcpTableReady p.tcp before.sockets.tcp) {one : p.TcpTable} {reads : U64}
    (polled : TcpSocketsPolled p.tcp reads (clockedSockets before.sockets reads).tcp one) :
    TcpTableReady p.tcp one := by
  have polled := (TcpSocketsPolled.clocked before.sockets).trans polled
  refine ⟨ready.entries.keep polled.count (.of_meta polled.entries), fun none quiet => ?_⟩
  obtain ⟨startQuiet, idle⟩ := polled.rest (polled.count.symm.trans none) quiet
  have rested := idle ⟨(tcp_wake_max_iff _ p.storage.tcpLayer.rows reached.tcp_host_sound).1
    (ready.resting (polled.count.symm.trans none) startQuiet), reached.tcp_host_sound⟩
  exact (tcp_wake_max_iff _ p.storage.tcpLayer.rows rested.sound).2 rested.rest

/-- A table that a poll moved to `one`, with the sweep that ends the poll. -/
private theorem PublicReached.swept_ready (reached : PublicReached p before m)
    (ready : TcpTableReady p.tcp before.sockets.tcp) {one two : p.Sockets} {swept : Bool} {reads : U64}
    (polled : TcpSocketsPolled p.tcp reads (clockedSockets before.sockets reads).tcp one.tcp)
    (sweep : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp one = ok (swept, two)) :
    TcpTableReady p.tcp two.tcp := by
  have polled := (TcpSocketsPolled.clocked before.sockets).trans polled
  obtain ⟨count, tags⟩ := finish_egress_poll_tcp_tags p.storage.tcpEntries sweep
  refine ⟨ready.entries.keep (count.trans polled.count) ((TcpTagsKept.of_meta polled.entries).trans tags),
    tcp_finish_egress_poll_idle_wake p.tcp p.udp sweep fun _ none quiet => ?_⟩
  obtain ⟨startQuiet, idle⟩ := polled.rest (polled.count.symm.trans none) quiet
  have rested := idle ⟨(tcp_wake_max_iff _ p.storage.tcpLayer.rows reached.tcp_host_sound).1
    (ready.resting (polled.count.symm.trans none) startQuiet), reached.tcp_host_sound⟩
  exact (tcp_wake_max_iff _ p.storage.tcpLayer.rows rested.sound).2 rested.rest

private theorem refreshed_polled {one two : p.Sockets} {active : Bool} {reads : U64}
    (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp one = ok (active, two)) :
    TcpSocketsPolled p.tcp reads one.tcp two.tcp := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at refresh
  obtain ⟨_, _, refresh⟩ := Library.bind_ok_inv refresh
  obtain ⟨_, _, refresh⟩ := Library.bind_ok_inv refresh
  exact .of_eq (by rw [← (Library.ok_pair_inj refresh).2])

/-- `poll_egress` keeps the TCP sockets, with their clock at the stack's, as a poll does, and then sweeps. -/
theorem PublicReached.poll_egress_polled (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    ∃ (last : p.Sockets) (swept : Bool),
      TcpSocketsPolled p.tcp after.ifaceState.stack.last_now
        (clockedSockets before.sockets after.ifaceState.stack.last_now).tcp last.tcp ∧
      sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp last = ok (swept, after.sockets) := by
  obtain ⟨_, timed, cfg, _, _, entry, mid, _, swept, advance, routes, entered, _, _, loop, sweep, _, final⟩ :=
    (standalone_egress_run_iff p.driver p.tcp p.udp).1 ran
  obtain ⟨same, bound⟩ := reached.poll_clock advance routes
  rw [same] at entered
  have rows := p.storage.tcpLayer.rows
  obtain ⟨polled, clock⟩ : TcpSocketsPolled p.tcp cfg.stack.last_now
      (clockedSockets before.sockets cfg.stack.last_now).tcp entry.sockets.tcp ∧
      entry.ifaceState.stack.last_now = cfg.stack.last_now := by
    cases entered with
    | matched _ pull => exact pull_phase_tcp_polled rows p.storage.tcpEntries bound pull
    | regular _ _ sync pull =>
      obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries bound pull
      exact ⟨(sync_sockets_slow_tcp_polled rows sync).trans pulled, clock⟩
    | acquiring _ _ _ sync refresh pull prepare =>
      obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries bound pull
      refine ⟨TcpSocketsPolled.trans ?_ (((refreshed_polled refresh).trans pulled).trans
        (prepare_sockets_bootstrap_tcp_polled rows prepare)), clock⟩
      split at sync
      · exact sync_sockets_slow_tcp_polled rows sync
      · cases Library.ok_inj sync; exact .refl _
  have loop := egress_loop_tcp_polled rows loop
  have last : after.ifaceState.stack.last_now = entry.ifaceState.stack.last_now := by rw [final]; exact loop.clock
  refine ⟨mid.sockets, swept, ?_, sweep⟩
  rw [last]
  exact (clock.symm ▸ polled).trans (loop.tcp (by rw [clock]; exact bound))

theorem PublicReached.poll_egress_ready (reached : PublicReached p before m) {answer : iface.PollResult}
    (ready : TcpTableReady p.tcp before.sockets.tcp)
    (ran : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpTableReady p.tcp after.sockets.tcp := by
  obtain ⟨_, _, polled, sweep⟩ := reached.poll_egress_polled ran
  exact reached.swept_ready ready polled sweep

/-- `poll_ingress_single` keeps the TCP sockets, with their clock at the stack's, as a poll does. After a frame
it sweeps. -/
theorem PublicReached.poll_ingress_single_polled (reached : PublicReached p before m)
    {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    ∃ last : p.Sockets,
      TcpSocketsPolled p.tcp after.ifaceState.stack.last_now
        (clockedSockets before.sockets after.ifaceState.stack.last_now).tcp last.tcp ∧
      (after.sockets = last ∨
        ∃ swept, sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp last = ok (swept, after.sockets)) := by
  obtain ⟨_, timed, cfg, acquiring, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 ran
  obtain ⟨same, bound⟩ := reached.poll_clock advance routes
  rw [same] at entry
  have rows := p.storage.tcpLayer.rows
  obtain ⟨polled, clock⟩ : TcpSocketsPolled p.tcp cfg.stack.last_now
      (clockedSockets before.sockets cfg.stack.last_now).tcp asked.sockets.tcp ∧
      asked.ifaceState.stack.last_now = cfg.stack.last_now := by
    cases entry with
    | matched _ pull => exact pull_phase_tcp_polled rows p.storage.tcpEntries bound pull
    | regular _ _ sync pull =>
      obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries bound pull
      exact ⟨(sync_sockets_slow_tcp_polled rows sync).trans pulled, clock⟩
    | acquiring _ _ prepare pull again =>
      obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries bound pull
      exact ⟨((prepare_sockets_bootstrap_tcp_polled rows prepare).trans pulled).trans
        (prepare_sockets_bootstrap_tcp_polled rows again), clock⟩
  cases receive with
  | empty _ =>
    refine ⟨asked.sockets, ?_, .inl rfl⟩
    dsimp only
    rw [clock]; exact polled
  | frame _ _ enter deliver leave _ pull finish _ =>
    have acquired : ∀ {a b : Stack p.R p.MB} {active : Bool}, (if acquiring then Stack.set_acquiring4 a active
        else ok a) = ok b → b.last_now = a.last_now := by
      intro a b active run
      split at run
      · unfold Stack.set_acquiring4 at run
        split at run <;> (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; rfl)
      · cases Library.ok_inj run; rfl
    have arrived := deliver_frame_tcp_polled (ss := asked.sockets) (reads := cfg.stack.last_now) rows deliver
    have still := (deliver_frame_keeps_fields (socketUpper p.tcp p.udp) deliver).1
    have before_ := (acquired leave).trans (still.trans ((acquired enter).trans clock))
    obtain ⟨pulled, final⟩ := pull_phase_tcp_polled (reads := cfg.stack.last_now) rows p.storage.tcpEntries (by
      dsimp only; rw [before_]; exact bound) pull
    have final := final.trans before_
    unfold sockets.upper.SocketSet.finish_poll at finish
    refine ⟨_, ?_, .inr ⟨_, finish⟩⟩
    dsimp only
    rw [final]
    exact ((polled.trans arrived).trans pulled).trans (.of_host rfl rfl rfl (fun _ => rfl) id)

theorem PublicReached.poll_ingress_single_ready (reached : PublicReached p before m)
    {answer : iface.PollIngressSingleResult} (ready : TcpTableReady p.tcp before.sockets.tcp)
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) : TcpTableReady p.tcp after.sockets.tcp := by
  obtain ⟨_, polled, same | ⟨_, sweep⟩⟩ := reached.poll_ingress_single_polled ran
  · rw [same]; exact reached.polled_ready ready polled
  · exact reached.swept_ready ready polled sweep

theorem PublicReached.sync_sockets_ready (reached : PublicReached p before m) {next : p.Sockets}
    (ready : TcpTableReady p.tcp before.sockets.tcp)
    (ran : iface.InterfaceOf.sync_sockets p.tcp p.udp before.ifaceState before.sockets = ok next) :
    TcpTableReady p.tcp next.tcp := by
  unfold iface.InterfaceOf.sync_sockets at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact reached.polled_ready ready (reads := before.sockets.tcp.now)
      (sync_sockets_slow_tcp_polled p.storage.tcpLayer.rows ran)
  · cases Library.ok_inj ran; exact ready

/-- The transports told that they may send: the neighbour call. -/
theorem PublicReached.unblocked_ready (reached : PublicReached p before m) {next : p.Sockets}
    (ready : TcpTableReady p.tcp before.sockets.tcp)
    (ran : (socketUpper p.tcp p.udp).unblocked before.sockets = ok next) : TcpTableReady p.tcp next.tcp :=
  reached.polled_ready ready (socket_unblocked_tcp_polled p.storage.tcpLayer.rows ran)

#print axioms PublicReached.poll_egress_ready
#print axioms PublicReached.poll_ingress_single_ready

end StackGlue.Poll
