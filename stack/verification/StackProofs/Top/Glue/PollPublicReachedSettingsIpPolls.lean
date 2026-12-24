import StackProofs.Top.Glue.PollPublicReachedSettingsIpEgress
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # The polls that read no frame keep what every IP call outside a frame keeps

A poll applies a changed configuration first. `P` has to hold from there on (`BegunWith`), as it does
when `Stack.configure` keeps it. -/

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

/-- `P` holds of IP once a poll at `timestamp` has applied the configuration it applies first. -/
def BegunWith (s : iface.InterfaceOf R MB) (timestamp : time.Instant) (P : StackEffect.StackIp R MB → Prop) : Prop :=
  ∀ ⦃eff timed cfg⦄, iface.InterfaceOf.advance_time s timestamp = ok (eff, timed) →
    (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg → P cfg.stack.ip

theorem ConfigureKeepsIp.begun {s : iface.InterfaceOf R MB} {timestamp} (configure : ConfigureKeepsIp R MB P)
    (ready : P s.stack.ip) : BegunWith s timestamp P := fun _ _ _ advance routes =>
  configure.routes_due routes (advance_time_keeps_ip advance ▸ ready)

/-- A poll begins on the medium the interface has. -/
theorem begun_medium {s timed cfg : iface.InterfaceOf R MB} {timestamp eff : time.Instant}
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg) :
    cfg.stack.link.medium = s.stack.link.medium := by
  have same : timed.stack.link.medium = s.stack.link.medium := by rw [iface_advance_time_stack advance]
  split at routes
  · exact (routes_due_keeps_medium routes).trans same
  · rw [← Library.ok_inj routes, same]

/-- `poll_egress` up to its egress loop. -/
theorem egress_entry_keeps_ip_property (keep : IpQuietKeeper P)
    {s timed cfg entry : iface.InterfaceOf R MB} {timestamp eff : time.Instant} {set synced ready : Socks}
    (advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg)
    (entered : StandaloneEgressEntry tcp udp cfg set synced entry ready) (begun : BegunWith s timestamp P) :
    P entry.stack.ip ∧ entry.stack.link.medium = s.stack.link.medium := by
  have configured := begun advance routes
  have on := begun_medium advance routes
  cases entered with
  | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ =>
    exact ⟨(pull_phase_keeps_ip_property keep tcp udp pull).1 configured, (pull_phase_keeps_medium tcp udp pull).trans on⟩

theorem poll_egress_keeps_ip_property (keep : IpQuietKeeper P)
    {start out : State} (deferral : DeferralKeeps start.ifaceState.stack.link.medium P) {timestamp : time.Instant}
    {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) (begun : BegunWith start.ifaceState timestamp P) :
    P out.ifaceState.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, routes, entered, _, _, loop, _, _, final⟩ :=
    (standalone_egress_run_iff driver tcp udp).1 run
  rw [final]
  obtain ⟨holds, on⟩ := egress_entry_keeps_ip_property keep advance routes entered begun
  exact (egress_loop_keeps_ip_property keep (on ▸ deferral) loop).1 holds

theorem poll_maintenance_keeps_ip_property (keep : IpQuietKeeper P)
    {before after : iface.InterfaceOf R MB} {timestamp : time.Instant} {ss ss' : Socks}
    (run : iface.InterfaceOf.poll_maintenance tcp udp before timestamp ss = ok (after, ss'))
    (begun : BegunWith before timestamp P) : P after.stack.ip := by
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨_, _⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, routes, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, maintained, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact stack_poll_maintenance_now_keeps_ip_property keep _ maintained (begun advance routes)

#print axioms poll_egress_keeps_ip_property
#print axioms poll_maintenance_keeps_ip_property

end StackGlue.Poll
