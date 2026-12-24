import IpLayer.Top.Multicast.CallAnswers
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # Reading whether an IP host has joined a multicast group

`Host::has_group4` and `Host::has_group6` read only their group table and its length, and answer
whether the group is in `groups4Of host` or `groups6Of host`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- `Host::has_group4` depends only on the IPv4 group table and its length. -/
theorem host_has_group4_reads (mem : Mem) {a b : HostState}
    (groups : a.groups4 = b.groups4) (len : a.groups4_len = b.groups4_len) (group : U32) :
    Host.has_group4 mem a group = Host.has_group4 mem b group :=
  IpLayerHost.has_group4_reads mem groups len group

/-- `Host::has_group6` depends only on the IPv6 group table and its length. -/
theorem host_has_group6_reads (mem : Mem) {a b : HostState}
    (groups : a.groups6 = b.groups6) (len : a.groups6_len = b.groups6_len) (group : U128) :
    Host.has_group6 mem a group = Host.has_group6 mem b group := by
  unfold Host.has_group6
  rw [groups, len]

/-- `Host::has_group4` answers whether `group` is in `groups4Of host`. -/
theorem host_has_group4_iff (mem : Mem) (host : HostState) (group : U32) (fit : host.groups4_len.val ≤ 8) :
    ∃ b, Host.has_group4 mem host group = ok b ∧ (b = true ↔ group ∈ groups4Of host) := by
  obtain ⟨b, ran, eq⟩ := Library.ok_of_spec (IpLayerHost.host_has_group4_spec mem host group fit)
  refine ⟨b, ran, ?_⟩
  rw [eq, List.any_eq_true]
  constructor
  · rintro ⟨g, mem, eq'⟩
    exact (of_decide_eq_true eq') ▸ mem
  · intro mem
    exact ⟨group, mem, decide_eq_true rfl⟩

/-- `Host::has_group6` answers whether `group` is in `groups6Of host`. -/
theorem host_has_group6_iff (mem : Mem) (host : HostState) (group : U128) (fit : host.groups6_len.val ≤ 8) :
    ∃ b, Host.has_group6 mem host group = ok b ∧ (b = true ↔ group ∈ groups6Of host) := by
  obtain ⟨b, ran, eq⟩ := Library.ok_of_spec (IpLayerHost.host_has_group6_spec mem host group fit)
  refine ⟨b, ran, ?_⟩
  rw [eq, List.any_eq_true]
  constructor
  · rintro ⟨g, mem, eq'⟩
    exact (of_decide_eq_true eq') ▸ mem
  · intro mem
    exact ⟨group, mem, decide_eq_true rfl⟩

#print axioms host_has_group4_reads
#print axioms host_has_group6_reads
#print axioms host_has_group4_iff
#print axioms host_has_group6_iff

end IpLayerTop
