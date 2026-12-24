import StackProofs.Top.Glue.PollPublicReachedSettingsIpEgress
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # Every public poll keeps what every IP call keeps

A poll can also apply a changed configuration first, so `P` has to be kept by
`Stack.configure` as well. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

/-- A configuration keeps `P`, accepted or refused. -/
def ConfigureKeepsIp (R MB : Usize) (P : StackEffect.StackIp R MB → Prop) : Prop :=
  ∀ (before after : Stack R MB) addrs4 n4 addrs6 n6 routing applied,
    Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after) → IpKept P before.ip after.ip

variable {R MB : Usize} {P : StackEffect.StackIp R MB → Prop} {D TM UM TE UE B G C O U P' Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P' Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P' Rows Addr

theorem ConfigureKeepsIp.interface (configure : ConfigureKeepsIp R MB P) {before after : iface.InterfaceOf R MB}
    {addressing applied} (ran : iface.InterfaceOf.configure before addressing = ok (applied, after)) :
    IpKept P before.stack.ip after.stack.ip := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨done, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
  have kept := configure _ _ _ _ _ _ _ _ configured
  cases done <;> (cases (Library.ok_pair_inj ran).2; exact kept)

/-- The route changes a poll applies first. -/
private theorem ConfigureKeepsIp.routes_due (configure : ConfigureKeepsIp R MB P)
    {before after : iface.InterfaceOf R MB}
    (ran : (if before.changed then iface.InterfaceOf.routes_due before else ok before) = ok after) :
    IpKept P before.stack.ip after.stack.ip := by
  split at ran
  · unfold iface.InterfaceOf.routes_due at ran
    obtain ⟨⟨_, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
    have kept := configure _ _ _ _ _ _ _ _ configured
    cases Library.ok_inj ran
    exact kept
  · cases Library.ok_inj ran; exact .refl _

/-- The stack's clock moves and nothing of IP does. -/
theorem advance_time_keeps_ip {before after : iface.InterfaceOf R MB} {timestamp now}
    (ran : iface.InterfaceOf.advance_time before timestamp = ok (now, after)) :
    after.stack.ip = before.stack.ip := by
  unfold iface.InterfaceOf.advance_time at ran
  pop ran; pop ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · pop ran; pop ran
    obtain ⟨_, clock, ran⟩ := Library.bind_ok_inv ran
    pop ran
    cases (Library.ok_pair_inj ran).2
    split at clock
    · obtain ⟨⟨_, _⟩, advanced, clock⟩ := Library.bind_ok_inv clock
      cases Library.ok_inj clock
      rw [StackEffect.advance_clock_eq] at advanced
      cases (Library.ok_pair_inj advanced).2
      rfl
    · cases Library.ok_inj clock; rfl

variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P' Rows Addr}

private theorem cfg_ready {s timed cfg : iface.InterfaceOf R MB} {timestamp eff}
    (configure : ConfigureKeepsIp R MB P)
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg)
    (ready : P s.stack.ip) : P cfg.stack.ip := by
  refine configure.routes_due routes ?_
  rw [advance_time_keeps_ip advance]
  exact ready

/-- The public poll. -/
theorem poll_keeps_ip_property (keep : IpKeeper P) (configure : ConfigureKeepsIp R MB P)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : P start.ifaceState.stack.ip) :
    P out.ifaceState.stack.ip := by
  obtain ⟨input, mid, _, _, prepared, egress, _, _, same, _⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 run
  rw [← same]
  refine (egress_loop_keeps_ip_property keep.toIpSendKeeper egress).1 ?_
  obtain ⟨_, _, cfg, _, advance, routes, _, rest⟩ := pollBeforeEgress_first_socket_phase driver tcp udp prepared
  have configured := cfg_ready configure advance routes ready
  cases rest with
  | regular firstPull rx pull =>
    exact (pull_phase_keeps_ip_property keep tcp udp pull).1
      ((receive_frames_keeps_ip_property keep _ _ driver tcp udp rx).1
        ((pull_phase_keeps_ip_property keep tcp udp firstPull).1 configured))
  | bootstrap _ firstPull _ acquire rx clear lastPull _ =>
    have first := (pull_phase_keeps_ip_property keep tcp udp firstPull).1 configured
    refine (pull_phase_keeps_ip_property keep tcp udp lastPull).1 ?_
    refine set_acquiring4_keeps_ip_property keep clear ?_
    refine (receive_frames_keeps_ip_property keep _ _ driver tcp udp rx).1 ?_
    exact set_acquiring4_keeps_ip_property keep acquire first

theorem poll_egress_keeps_ip_property (keep : IpKeeper P) (configure : ConfigureKeepsIp R MB P)
    {start out : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (ready : P start.ifaceState.stack.ip) :
    P out.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, routes, entered, _, _, loop, _, _, final⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  rw [final]
  dsimp only
  refine (egress_loop_keeps_ip_property keep.toIpSendKeeper loop).1 ?_
  have configured := cfg_ready configure advance routes ready
  cases entered with
  | matched _ pull => exact (pull_phase_keeps_ip_property keep tcp udp pull).1 configured
  | regular _ _ _ pull => exact (pull_phase_keeps_ip_property keep tcp udp pull).1 configured
  | acquiring _ _ _ _ _ pull _ => exact (pull_phase_keeps_ip_property keep tcp udp pull).1 configured

theorem poll_ingress_single_keeps_ip_property (keep : IpKeeper P) (configure : ConfigureKeepsIp R MB P)
    {start out : State} {timestamp : time.Instant}
    {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single driver tcp udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) (ready : P start.ifaceState.stack.ip) :
    P out.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, _, asked, _, advance, routes, entry, _, receive⟩ := ingress_single_run_iff.1 run
  have configured := cfg_ready configure advance routes ready
  have first : P asked.ifaceState.stack.ip := by
    cases entry with
    | matched _ pull => exact (pull_phase_keeps_ip_property keep tcp udp pull).1 configured
    | regular _ _ _ pull => exact (pull_phase_keeps_ip_property keep tcp udp pull).1 configured
    | acquiring _ _ _ pull _ => exact (pull_phase_keeps_ip_property keep tcp udp pull).1 configured
  cases receive with
  | empty _ => exact first
  | @frame _ _ _ entered delivered cleared _ _ _ _ _ _ _ _ _ _ enter deliver leave _ pull _ _ =>
    refine (pull_phase_keeps_ip_property keep tcp udp pull).1 ?_
    change P cleared.ip
    have into : P entered.ip := by
      split at enter
      · exact set_acquiring4_keeps_ip_property keep enter first
      · cases Library.ok_inj enter; exact first
    have got := deliver_frame_keeps_ip_property keep _ deliver into
    split at leave
    · exact set_acquiring4_keeps_ip_property keep leave got
    · cases Library.ok_inj leave; exact got

theorem poll_maintenance_keeps_ip_property (keep : IpKeeper P) (configure : ConfigureKeepsIp R MB P)
    {before after : iface.InterfaceOf R MB} {timestamp : time.Instant} {ss ss' : Socks}
    (run : iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss'))
    (ready : P before.stack.ip) : P after.stack.ip := by
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨_, _⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, maintained, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact stack_poll_maintenance_now_keeps_ip_property keep _ maintained (cfg_ready configure advance routes ready)

#print axioms poll_keeps_ip_property
#print axioms poll_egress_keeps_ip_property
#print axioms poll_ingress_single_keeps_ip_property
#print axioms poll_maintenance_keeps_ip_property

end StackGlue.Poll
