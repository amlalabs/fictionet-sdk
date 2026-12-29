import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicPollEquations
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun

/-! # What the polls move of the TCP table

`poll`, `poll_ingress_single`, `poll_egress` and `tell_ip_addrs` name no socket and let none go (`TcpTablePolled`), so
the table still counts its named sockets, and rests when it has none (`TcpTablePolled.ready`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p} {timestamp : time.Instant}

/-- The clock a poll reads is the one the clock step left, in the range the facade can give. -/
theorem PublicReached.poll_clock (reached : PublicReached p before m) {eff : time.Instant} {timed cfg : p.Iface}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    timed.stack.last_now = cfg.stack.last_now ∧ cfg.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨_, timed', ran, _, _, _, _, _, _, kept, _⟩ := advance_time_related before.ifaceState timestamp
    before.sockets (control := ⟨.First, .Nothing, .Nothing⟩) rfl
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans advance)
  have same := (routes_due_clock routes).1
  exact ⟨same.symm, same ▸ (kept reached.lower.maxTime reached.lower.timeRead).2.1⟩

theorem PublicReached.tcp_host_sound (reached : PublicReached p before m) :
    TcpHostSound p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host := by
  obtain ⟨rows, clock, ring, order, armed⟩ := tcp_host_sound_of_open_resolution reached.tcp.1
  exact ⟨rows, clock, ring, order, armed⟩

theorem refreshed_polled {one two : p.Sockets} {active : Bool} {reads : U64}
    (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp one = ok (active, two)) :
    TcpSocketsPolled p.tcp reads one.tcp two.tcp := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at refresh
  obtain ⟨_, _, refresh⟩ := Library.bind_ok_inv refresh
  obtain ⟨_, _, refresh⟩ := Library.bind_ok_inv refresh
  exact .of_eq (by rw [← (Library.ok_pair_inj refresh).2])

/-- What `poll_egress` moves of the TCP sockets before its loop. -/
theorem PublicReached.egress_entered_polled (reached : PublicReached p before m) {eff : time.Instant}
    {timed cfg : p.Iface} {synced : p.Sockets} {isIp changed swept : Bool} {entry mid : p.State}
    {answer : iface.PollResult}
    (run : StandaloneEgressRun p.driver p.tcp p.udp timestamp before eff timed cfg synced isIp entry mid changed swept
      answer after) :
    TcpSocketsPolled p.tcp cfg.stack.last_now (tableClocked before.sockets cfg.stack.last_now).tcp entry.sockets.tcp ∧
      entry.ifaceState.stack.last_now = cfg.stack.last_now ∧ cfg.stack.last_now ≤ facade.MAX_INSTANT_MS := by
  obtain ⟨same, bound⟩ := reached.poll_clock run.advance run.routes
  have entered := run.entered
  rw [same] at entered
  have rows := p.storage.tcpLayer.rows
  rw [← and_assoc]
  refine ⟨?_, bound⟩
  refine And.imp_left (TcpSocketsPolled.clocked (tableClocked before.sockets _) timed.clockMicros).trans ?_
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

theorem PublicReached.poll_egress_polled (reached : PublicReached p before m) {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    TcpTablePolled p.tcp p.udp after.ifaceState.stack.last_now
      (tableClocked before.sockets after.ifaceState.stack.last_now).tcp after.sockets := by
  obtain ⟨_, _, _, _, _, entry, _, _, _, run⟩ := (standalone_egress_run_iff p.driver p.tcp p.udp).1 ran
  obtain ⟨polled, clock, bound⟩ := reached.egress_entered_polled run
  have loop := egress_loop_tcp_polled p.storage.tcpLayer.rows p.storage.tcpEntries run.loop
  have last : after.ifaceState.stack.last_now = entry.ifaceState.stack.last_now := by rw [run.final]; exact loop.clock
  rw [last]
  exact .ended p.storage.tcpLayer.rows p.storage.tcpEntries (by rw [loop.clock, clock]; exact bound)
    ((clock.symm ▸ polled).trans (loop.tcp (by rw [clock]; exact bound))) run.sweep

theorem PublicReached.poll_ingress_single_polled (reached : PublicReached p before m)
    {answer : iface.PollIngressSingleResult}
    (ran : iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) :
    TcpTablePolled p.tcp p.udp after.ifaceState.stack.last_now
      (tableClocked before.sockets after.ifaceState.stack.last_now).tcp after.sockets := by
  obtain ⟨_, timed, cfg, acquiring, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 ran
  obtain ⟨same, bound⟩ := reached.poll_clock advance routes
  rw [same] at entry
  have rows := p.storage.tcpLayer.rows
  obtain ⟨polled, clock⟩ : TcpSocketsPolled p.tcp cfg.stack.last_now
      (tableClocked before.sockets cfg.stack.last_now).tcp asked.sockets.tcp ∧
      asked.ifaceState.stack.last_now = cfg.stack.last_now := by
    refine And.imp_left (TcpSocketsPolled.clocked (tableClocked before.sockets _) timed.clockMicros).trans ?_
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
  | empty _ _ finish _ =>
    dsimp only
    rw [clock] at finish ⊢
    exact .finished rows bound polled finish
  | frame _ _ enter deliver leave _ pull finish _ =>
    have acquired : ∀ {a b : stackOn! p.link p.ip} {active : Bool}, (if acquiring then Stack.set_acquiring4 p.link.mem p.ip.mem a active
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
    dsimp only
    rw [final] at finish ⊢
    exact .finished rows bound ((polled.trans arrived).trans pulled) finish

theorem sync_sockets_tcp_polled {s : p.Iface} {set next : p.Sockets} {reads : U64}
    (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s set = ok next) : TcpSocketsPolled p.tcp reads set.tcp next.tcp := by
  unfold iface.InterfaceOf.sync_sockets at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact sync_sockets_slow_tcp_polled p.storage.tcpLayer.rows ran
  · cases Library.ok_inj ran; exact .refl _

theorem sync_sockets_polled {s : p.Iface} {set next : p.Sockets}
    (ran : iface.InterfaceOf.sync_sockets p.link.mem p.ip.mem p.tcp p.udp s set = ok next) :
    TcpTablePolled p.tcp p.udp set.tcp.now set.tcp next :=
  .polled (sync_sockets_tcp_polled ran)

theorem PublicReached.tell_ip_addrs_phase (reached : PublicReached p before m) {next : p.Iface} {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, nextSockets)) :
    TcpSocketsPolled p.tcp next.stack.last_now (tableClocked before.sockets next.stack.last_now).tcp nextSockets.tcp := by
  obtain ⟨_, _, told, pull⟩ := tell_ip_addrs_ran ran
  obtain ⟨pulled, clock⟩ := pull_phase_tcp_polled (reads := before.ifaceState.stack.last_now) p.storage.tcpLayer.rows
    p.storage.tcpEntries reached.lower.maxTime pull
  rw [clock]
  exact ((TcpSocketsPolled.clocked (tableClocked before.sockets before.ifaceState.stack.last_now)
    before.ifaceState.clockMicros).trans (sync_sockets_tcp_polled told)).trans pulled

theorem PublicReached.tell_ip_addrs_polled (reached : PublicReached p before m) {next : p.Iface} {nextSockets : p.Sockets}
    (ran : iface.InterfaceOf.tell_ip_addrs p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets = ok (next, nextSockets)) :
    TcpTablePolled p.tcp p.udp next.stack.last_now (tableClocked before.sockets next.stack.last_now).tcp nextSockets :=
  .polled (reached.tell_ip_addrs_phase ran)

/-- The transports told that they may send: the neighbour call. -/
theorem unblocked_polled {next : p.Sockets}
    (ran : (socketUpper p.tcp p.udp).unblocked before.sockets = ok next) :
    TcpTablePolled p.tcp p.udp before.sockets.tcp.now before.sockets.tcp next :=
  .polled (socket_unblocked_tcp_polled p.storage.tcpLayer.rows ran)

end StackGlue.Poll
