import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Lemmas.V6.Reasm.V6TimedOut
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.ToldPathsOnly
import IpLayer.Effect.PathMtuClock

/-! # What only a configuration and the setters write, through the host's own steps

`settled host` is the part of the host that only a configuration and the setters write: the IPv4 addresses' places, the static
routes and how many are installed, the limits of the tables, how many IPv6 addresses the host
configured for itself, the link MTU, `any_ip`, the groups joined and the reports still due of them. `fitted host` is that and the
rate limit of IPv4 error messages, and the IPv6 addresses' places. The clock, the settling of owed messages, the link parameters, a
recheck of the owed messages and the end of a reassembly keep them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-- What only a configuration and the setters write. -/
def settled (host : HostState) :=
  (host.v4, host.routes4, host.routes4_len, host.routes6, host.routes6_len, host.route_limits, host.address_limits,
    host.six.len, host.config.mtu, host.config.any_ip, host.groups4, host.groups4_len, host.groups6,
    host.groups6_len, host.reports)

/-- `settled`, the rate limit of IPv4 error messages, and the places of the IPv6 addresses. -/
def fitted (host : HostState) := (settled host, host.limit4, host.v6)

/-- `after` has what `host` has of `settled`. -/
def SameSettled (host after : HostState) : Prop := settled after = settled host

/-- `after` has what `host` has of `fitted`. -/
def SameFit (host after : HostState) : Prop := fitted after = fitted host

theorem SameSettled.refl (host : HostState) : SameSettled host host := rfl

theorem SameSettled.trans {a b c : HostState} (first : SameSettled a b) (second : SameSettled b c) :
    SameSettled a c := Eq.trans second first

theorem SameFit.refl (host : HostState) : SameFit host host := rfl

theorem SameFit.trans {a b c : HostState} (first : SameFit a b) (second : SameFit b c) : SameFit a c :=
  Eq.trans second first

theorem SameFit.settled {host after : HostState} (same : SameFit host after) : SameSettled host after :=
  congrArg Prod.fst same

theorem SameFit.limit4 {host after : HostState} (same : SameFit host after) : after.limit4 = host.limit4 :=
  congrArg (·.2.1) same

/-- A step that writes only the owed messages and the two rate limits keeps `settled`. -/
theorem SameSettled.of_owed {host after : HostState} {run : Result HostState}
    (frame : run = Std.bind run (fun r => ok (IpLayerTop.withOwed host (IpLayerTop.hostOwed r))))
    (ran : run = ok after) : SameSettled host after := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  exact (congrArg settled frame :)

/-- A step that writes only the owed messages and the ICMPv6 rate limit keeps `fitted`. -/
theorem SameFit.of_owed {host after : HostState} {run : Result HostState}
    (frame : run = Std.bind run (fun r => ok (IpLayerTop.withOwedSameLimit4 host r)))
    (ran : run = ok after) : SameFit host after := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  exact (congrArg fitted frame :)

/-- A step that writes only the path MTU tables keeps `fitted`. -/
theorem SameFit.of_paths {host after : HostState} {run : Result HostState}
    (frame : run = Std.bind run (fun r => ok (IpLayerTop.withPaths host (IpLayerTop.hostPaths r))))
    (ran : run = ok after) : SameFit host after := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  exact (congrArg fitted frame :)

theorem tick_fit {mem : Mem} {host after : HostState} {now clock : U64}
    (run : Host.tick mem host now = ok (clock, after)) : SameFit host after := by
  unfold Host.tick at run
  pop run
  split at run <;> (cases (Library.ok_pair_inj run).2; exact .refl host)

theorem set_now_fit {mem : Mem} {host after : HostState} {now : U64}
    (run : Host.set_now mem host now = ok after) : SameFit host after := by
  unfold Host.set_now at run
  pop run; pop run; pop2 run
  split at run <;> (cases Library.ok_inj run; exact .refl host)

theorem path_mtu_clock_fit {mem : Mem} {host after : HostState} {now : U64}
    (run : Host.path_mtu_clock mem host now = ok after) : SameFit host after := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at run
  split at run
  · obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases Library.ok_inj run
    exact tick_fit tick
  · cases Library.ok_inj run
    exact .refl host

theorem settle_owed_fit {mem : Mem} {host after : HostState} {now : U64}
    (run : Host.settle_owed mem host now = ok after) : SameFit host after := by
  unfold Host.settle_owed at run
  pop2 run; pop run; pop run; pop run; pop2 run
  split at run
  · obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases Library.ok_inj run
    exact Eq.trans (tick_fit tick) rfl
  · cases Library.ok_inj run
    exact .refl host

theorem link_parameters_fit {mem : Mem} {host after : HostState}
    {parameters : fictionet_interface_packets.LinkParameters}
    (run : Host.link_parameters mem host parameters = ok after) : SameFit host after := by
  unfold Host.link_parameters at run
  pop run
  split at run
  · iterate 3 pop run
    pop2 run
    cases Library.ok_inj run
    exact .refl host
  · cases Library.ok_inj run
    exact .refl host

theorem revalidate_owed_fit {mem : Mem} {host after : HostState} {now : U64} {family : reasm.Version}
    (run : Host.revalidate_owed mem host now family = ok after) : SameFit host after := by
  unfold Host.revalidate_owed at run
  pop run
  obtain ⟨⟨_, _, _, _, _, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact .refl host

theorem v4_timed_out_fit {mem : Mem} {host after : HostState} {reassembly} {slot : Usize}
    (run : v4.timed_out mem host reassembly slot = ok after) : SameFit host after := by
  have keeps := IpLayerMoves.v4_timed_out_owed mem host reassembly slot
  rw [run, bind_ok, ok.injEq] at keeps
  rw [keeps]
  rfl

theorem v6_timed_out_fit {mem : Mem} {host after : HostState} {reassembly} {slot : Usize} {now : U64}
    (run : v6.timed_out mem host reassembly slot now = ok after) : SameFit host after := by
  have keeps := IpLayerMoves.v6_timed_out_owed (now := now) mem host reassembly slot
  rw [run, bind_ok, ok.injEq] at keeps
  rw [keeps]
  rfl

end IpEffect
