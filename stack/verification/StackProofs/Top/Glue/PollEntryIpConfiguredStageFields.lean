import StackProofs.Top.Glue.PollEntryIpConfigure6StaticOwed

/-! Per-stage auxiliary `Host`/`Ip` field preservation across all 6 native
`applyIpRoutesCall` operations (Lane 33, Slice 1a).

Exports `IpConfigAuxPreserved` (all untouched `Config`, multicast-group,
ICMP-limiter/ring-geometry, IPv4-ident, IPv6-PMTU, limit, and `six.router`
fields), `configure6_preserves_aux_and_caches`, `applyIpRoutesCall_preserves_aux`,
and `applyIpRoutesCall_ipConfigRel_and_aux` (reusing
`applyIpRoutesCall_ipRoutesStep`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section AuxPreservation

variable {R MB : Usize}

/-- All fields of `StackDriven.IpState` untouched across every stage of
`applyIpRoutesCall` and `Stack.configure`. -/
structure IpConfigAuxPreserved (a b : StackDriven.IpState R MB) : Prop where
  stable : IpConfigStable a b
  mtuEq : b.host.config.mtu = a.host.config.mtu
  hopLimitEq : b.host.config.hop_limit = a.host.config.hop_limit
  reasmTimeoutEq : b.host.config.reassembly_timeout_ms = a.host.config.reassembly_timeout_ms
  pmtuExpiryEq : b.host.config.path_mtu_expiry_ms = a.host.config.path_mtu_expiry_ms
  loopbackEq : b.host.config.loopback = a.host.config.loopback
  anyIpEq : b.host.config.any_ip = a.host.config.any_ip
  groups4Eq : b.host.groups4 = a.host.groups4
  groups4LenEq : b.host.groups4_len = a.host.groups4_len
  groups6Eq : b.host.groups6 = a.host.groups6
  groups6LenEq : b.host.groups6_len = a.host.groups6_len
  limitEq : b.host.limit = a.host.limit
  limit4Eq : b.host.limit4 = a.host.limit4
  ident4Eq : b.host.ident4 = a.host.ident4
  ident4WakeEq : b.host.ident4_wake = a.host.ident4_wake
  pmtu6Eq : b.host.pmtu6 = a.host.pmtu6
  pathMtuEntriesEq : b.host.path_mtu_entries = a.host.path_mtu_entries
  hasPmtu6Eq : b.host.has_pmtu6 = a.host.has_pmtu6
  linkMtu6Eq : b.host.link_mtu6 = a.host.link_mtu6
  addressLimitsEq : b.host.address_limits = a.host.address_limits
  routeLimitsEq : b.host.route_limits = a.host.route_limits
  icmpCountEq : b.host.icmp.count = a.host.icmp.count
  icmpSizeEq : b.host.icmp.size = a.host.icmp.size
  icmpStartEq : b.host.icmp.start = a.host.icmp.start
  sixRouterEq : b.host.six.router = a.host.six.router

theorem IpConfigAuxPreserved.refl (a : StackDriven.IpState R MB) :
    IpConfigAuxPreserved a a :=
  ⟨.refl a, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IpConfigAuxPreserved.trans {a b c : StackDriven.IpState R MB}
    (h1 : IpConfigAuxPreserved a b) (h2 : IpConfigAuxPreserved b c) :
    IpConfigAuxPreserved a c :=
  ⟨h1.stable.trans h2.stable,
    h2.mtuEq.trans h1.mtuEq, h2.hopLimitEq.trans h1.hopLimitEq,
    h2.reasmTimeoutEq.trans h1.reasmTimeoutEq, h2.pmtuExpiryEq.trans h1.pmtuExpiryEq,
    h2.loopbackEq.trans h1.loopbackEq, h2.anyIpEq.trans h1.anyIpEq,
    h2.groups4Eq.trans h1.groups4Eq, h2.groups4LenEq.trans h1.groups4LenEq,
    h2.groups6Eq.trans h1.groups6Eq, h2.groups6LenEq.trans h1.groups6LenEq,
    h2.limitEq.trans h1.limitEq, h2.limit4Eq.trans h1.limit4Eq,
    h2.ident4Eq.trans h1.ident4Eq, h2.ident4WakeEq.trans h1.ident4WakeEq,
    h2.pmtu6Eq.trans h1.pmtu6Eq, h2.pathMtuEntriesEq.trans h1.pathMtuEntriesEq,
    h2.hasPmtu6Eq.trans h1.hasPmtu6Eq, h2.linkMtu6Eq.trans h1.linkMtu6Eq,
    h2.addressLimitsEq.trans h1.addressLimitsEq, h2.routeLimitsEq.trans h1.routeLimitsEq,
    h2.icmpCountEq.trans h1.icmpCountEq, h2.icmpSizeEq.trans h1.icmpSizeEq,
    h2.icmpStartEq.trans h1.icmpStartEq, h2.sixRouterEq.trans h1.sixRouterEq⟩

theorem IpConfigAuxPreserved.configEq_of_gateways {a b : StackDriven.IpState R MB}
    (h : IpConfigAuxPreserved a b) :
    b.host.config =
      { a.host.config with gateway4 := b.host.config.gateway4, gateway6 := b.host.config.gateway6 } := by
  have h1 := h.hopLimitEq; have h2 := h.mtuEq; have h3 := h.pmtuExpiryEq
  have h4 := h.reasmTimeoutEq; have h5 := h.anyIpEq; have h6 := h.loopbackEq
  cases ha : a.host.config; cases hb : b.host.config
  simp only [ha, hb] at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6; rfl

theorem IpConfigAuxPreserved.hostMtu6Eq {a b : StackDriven.IpState R MB}
    (h : IpConfigAuxPreserved a b) :
    IpLayerPmtu.hostMtu6 b.host = IpLayerPmtu.hostMtu6 a.host := by
  simp only [IpLayerPmtu.hostMtu6, h.mtuEq, h.linkMtu6Eq]

theorem add4_preserves_aux {ip : StackDriven.IpState R MB} {host' : StackHost R MB}
    {cidr : Cidr4} {added : Bool}
    (hrun : Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr = ok (added, host')) :
    IpConfigAuxPreserved ip { ip with host := host' } := by
  rw [IpEffect.add4_eq] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  change ite _ _ _ = _ at hrun
  split at hrun
  · obtain ⟨-, hEq⟩ := Prod.mk.inj (Result.ok_injective hrun)
    rw [← hEq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · obtain ⟨-, hEq⟩ := Prod.mk.inj (Result.ok_injective hrun)
      rw [← hEq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨-, hEq⟩ := Prod.mk.inj (Result.ok_injective hrun)
      rw [← hEq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact auxiliary-field and cleared-cache preservation across `Ip.configure6`
(unconditional on `routes6_len` and `icmp.len`). -/
theorem configure6_preserves_aux_and_caches {floor : Nat} {ip ip' : StackDriven.IpState R MB}
    (hb : IpLiveBounds ip floor)
    {fs : List StackBoundary.Frame} (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    {now : U64} {addrs6 : Slice Cidr6} {router6 : U128}
    (hrun : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip now addrs6 router6 = ok ip') :
    IpConfigAuxPreserved ip ip' ∧
    ip'.host.redirect4_set = ip.host.redirect4_set ∧
    ip'.host.redirect4_gw = ip.host.redirect4_gw ∧
    ip'.host.last4 = ip.host.last4 ∧
    ip'.host.has_pmtu4 = ip.host.has_pmtu4 ∧
    ip'.host.pmtu4 = ip.host.pmtu4 ∧
    ip'.host.payload_max = ip.host.payload_max := by
  obtain ⟨six, count, loop, countEq, router, _, _⟩ := configure6_loop_table addrs6 ip.host.six hb.sixLen
  let asked : StackDriven.IpState R MB :=
    { ip with host := { ip.host with six := { six with len := count, gateway := router6 } } }
  obtain ⟨after, post⟩ := ip_apply6_answers asked now hb.memLaws
    (by show count.val ≤ 8; omega) fs howed hb.icmpCountHalf
  have same : after = ip' := by
    unfold Ip.configure6 at hrun
    rw [loop, bind_ok] at hrun
    exact Result.ok_injective (post.run.symm.trans hrun)
  have frame := post.frame
  have shape := And.intro post.count (And.intro post.size post.start)
  rw [same] at frame shape
  generalize ip'.host.v6 = v6, ip'.host.v6_len = v6Len, ip'.host.icmp = ring at frame shape
  subst frame
  exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, shape.1, shape.2.1, shape.2.2, router⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every constructor of `applyIpRoutesCall` preserves `IpConfigAuxPreserved`
unconditionally (reusing the exact native specs across all 6 stages). -/
theorem applyIpRoutesCall_preserves_aux {floor : Nat} {ip ip' : StackDriven.IpState R MB}
    {fs : List StackBoundary.Frame}
    (hb : IpLiveBounds ip floor) (howed : Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp fs)
    {ic : IpRoutesCall} (hrun : applyIpRoutesCall ip ic = ok ip') :
    IpConfigAuxPreserved ip ip' := by
  cases ic with
  | takeRedirect4 now =>
    unfold applyIpRoutesCall Host.take_redirect4 at hrun
    obtain ⟨⟨_, _⟩, took, hrun⟩ := Library.bind_ok_inv hrun
    cases Result.ok_injective hrun
    split at took
    · obtain ⟨_, _, took⟩ := Library.bind_ok_inv took
      cases Result.ok_injective took
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases Result.ok_injective took
      exact .refl ip
  | keepRedirect4 now learned =>
    obtain ⟨after, kept, same⟩ := keep_redirect4_answers hb now learned
    simp only [applyIpRoutesCall, kept, bind_ok] at hrun
    cases Result.ok_injective hrun
    rcases same with rfl | ⟨_, rfl⟩
    · exact .refl ip
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | recheckOwedV4 now =>
    unfold applyIpRoutesCall at hrun
    obtain ⟨after, recheck, hrun⟩ := Library.bind_ok_inv hrun
    cases Result.ok_injective hrun
    obtain ⟨_, frame, count, size, start, _⟩ := IpLayerDropTo.native_revalidate_owed_of_run
      (StackEffect.Tx.ipMem R MB) hb.memLaws now .V4 fs howed hb.icmpCountHalf recheck
    generalize after.icmp = ring at frame count size start
    subst frame
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, count, size, start, rfl⟩
  | clearAddrs4 =>
    cases Result.ok_injective hrun
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | add4 cidr =>
    unfold applyIpRoutesCall at hrun
    obtain ⟨⟨added, host'⟩, hadd, hrun⟩ := Library.bind_ok_inv hrun
    cases Result.ok_injective hrun
    exact add4_preserves_aux hadd
  | setRouter4 gw4 =>
    cases Result.ok_injective hrun
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | installRoutes routing =>
    unfold applyIpRoutesCall at hrun
    obtain ⟨host', hinst, hrun⟩ := Library.bind_ok_inv hrun
    cases Result.ok_injective hrun
    obtain ⟨t4, c4, t6, c6, hread, -⟩ := StackEffect.install_routes_readback ip.host routing
    have hEq : host' = StackEffect.withRoutes6 (StackEffect.withRoutes4 ip.host t4 c4) t6 c6 :=
      Result.ok_injective (hinst.symm.trans hread)
    rw [hEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | configured =>
    obtain ⟨_, rC⟩ := IpEffect.configured_to_run (StackEffect.Tx.ipMem R MB) ip ip' hrun
    rw [rC.outEq]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | configure6 now addrs6 router6 =>
    exact (configure6_preserves_aux_and_caches hb howed hrun).1

/-- Combined unconditional `IpConfigRel` + `IpConfigAuxPreserved` step across
all 6 `applyIpRoutesCall` constructors (reusing `applyIpRoutesCall_ipRoutesStep`). -/
theorem applyIpRoutesCall_ipConfigRel_and_aux
    {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}
    (ic : IpRoutesCall) (rel : IpConfigRel hosts ctor ip g₂ h₂) :
    ∃ ip' es₂,
      applyIpRoutesCall ip ic = ok ip' ∧
      IpConfigRel hosts ctor ip' (g₂ ++ es₂) h₂ ∧
      IpConfigAuxPreserved ip ip' := by
  obtain ⟨q, liveOwed, body⟩ := rel
  obtain ⟨ip', es₂, hrun, rel'⟩ :=
    applyIpRoutesCall_ipRoutesStep hosts ctor ip g₂ h₂ ic ⟨q, liveOwed, body⟩
  exact ⟨ip', es₂, hrun, rel', applyIpRoutesCall_preserves_aux body.bounds body.live_owed hrun⟩

end AuxPreservation

#print axioms IpConfigAuxPreserved.refl
#print axioms IpConfigAuxPreserved.trans
#print axioms IpConfigAuxPreserved.configEq_of_gateways
#print axioms IpConfigAuxPreserved.hostMtu6Eq
#print axioms add4_preserves_aux
#print axioms configure6_preserves_aux_and_caches
#print axioms applyIpRoutesCall_preserves_aux
#print axioms applyIpRoutesCall_ipConfigRel_and_aux

end StackGlue.Poll
