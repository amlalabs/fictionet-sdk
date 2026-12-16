import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
import StackProofs.Top.Glue.PollEntryIpNativeCapOps

/-! Actual address and route configuration on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open IpLayerReconfig (assigned_configuredOf)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section UnifiedIpCoreOps

variable {R MB : Usize}

/-- Completed `Stack.configure = ok (true, out)` preserves `IpNativeUnifiedRel`
for arbitrary nonempty IPv4/IPv6 static routes and arbitrary IPv6 address tables
(zero `SixFitAddressing` restriction), resetting `q'.paths.routes = []` and
establishing `noStale4`, `clean6`, and `assignedFrom out.ip.host.six 0 = []`. -/
theorem ipNativeUnifiedRel_configure_commit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor before.ip l h)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ∃ es₂,
      IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor out.ip (l ++ es₂) h ∧
      assignedFrom out.ip.host.six 0 = [] := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨post, owed⟩ :=
    stack_configure_native_readback atSt.inv.nativeBounds atSt.inv.shadowRouted.owed returned
  let c' : Config :=
    { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
  let six' : Whole.Six :=
    ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
      routerOf out.ip.host.six.router⟩
  let ev : IpNativeRoutedEv := .evolved (.commit routing.gateway4 (liveGateway6 out.ip)
    (liveAddrs4 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip) six')
  have hDefR : six'.defaultRouter = routerOf (liveGateway6 out.ip) := by
    rw [post.gateway6Eq]
    unfold Whole.Six.defaultRouter IpLayerSix.gatewayOf
    by_cases hg : out.ip.host.six.gateway = 0#u128 <;> simp [six', hg, routerOf]
  let st' : IpEvolvedState :=
    { gateway4 := routing.gateway4, addrs4 := liveAddrs4 out.ip
      routes4 := liveRoutes4 out.ip, routes6 := liveRoutes6 out.ip
      q := { st.q with
        paths := { st.q.paths with routes := [] }
        owed := st.q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨st.q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := six' } }
  have hRuns' : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ [ev]) st' := .snoc atSt.runs ⟨rfl, hDefR, rfl⟩
  have hRunsInit' : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st' :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩)
      hRuns'
  have hCfgBase' : c' = { st'.settings c₀ with gateway4 := st'.gateway4, gateway6 := c'.gateway6 } := by
    show { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six } = _
    rw [atSt.cfgBase]
  have postSh : IpNativePostCommit { before with ip := withShadowSix before.ip e6 }
      addrs6 addrs6Len routing out :=
    ⟨⟨post.aux.stable, post.aux.mtuEq, post.aux.hopLimitEq, post.aux.reasmTimeoutEq,
      post.aux.pmtuExpiryEq, post.aux.loopbackEq, post.aux.anyIpEq, post.aux.groups4Eq,
      post.aux.groups4LenEq, post.aux.groups6Eq, post.aux.groups6LenEq, post.aux.limitEq,
      post.aux.limit4Eq, post.aux.ident4Eq, post.aux.ident4WakeEq, post.aux.pmtu6Eq,
      post.aux.pathMtuEntriesEq, post.aux.hasPmtu6Eq, post.aux.linkMtu6Eq,
      post.aux.addressLimitsEq, post.aux.routeLimitsEq, post.aux.icmpCountEq,
      post.aux.icmpSizeEq, post.aux.icmpStartEq, post.aux.sixRouterEq⟩,
      post.bounds, post.configEq, post.v4Ok, post.v6Empty, post.liveAddrs6Empty,
      post.gateway4Eq, post.gateway6Eq, post.sixLenEq, post.sixGatewayEq, post.sixChangesEq,
      post.sixAddrsEq, post.sixAssignedFalse, post.sixDeprecatedFalse, post.sixValid,
      post.routes4LenEq, post.routes6LenEq, post.routes4Eq, post.routes6Eq,
      post.redirect4Cleared, post.last4Cleared, post.last6Cleared, post.pmtu4Cleared,
      post.payloadMax4, post.payloadMax6⟩
  obtain ⟨hInvR, hClean6'⟩ :=
    ipNativeRoutedInv_post_commit_rebuild atSt.inv.shadowRouted postSh owed
  have hAssEmpty : st'.q.six.assigned = [] := hInvR.six.held_assigned.symm
  have hAssFromEmpty : assignedFrom out.ip.host.six 0 = [] := by
    have hMap := assigned_configuredOf out.ip.host.six st'.q.six hInvR.six.configured
    rw [hAssEmpty] at hMap
    exact List.map_eq_nil_iff.mp hMap.symm
  have hInvUni : IpNativeUnifiedInv c' (liveAddrs4 out.ip) []
      (liveRoutes4 out.ip) (liveRoutes6 out.ip) st.groups4 st.groups6 out.ip st'.q :=
    hInvR.toUnified (by rw [hAssEmpty]; exact Nat.zero_le _)
  refine ⟨[ev], ⟨c', liveAddrs4 out.ip, [], liveRoutes4 out.ip, liveRoutes6 out.ip, st', {
    cfgBase := hCfgBase', addrs4Eq := rfl, routes4Eq := rfl, routes6Eq := rfl
    runs := hRuns', inv := hInvUni
    noStale4 := Or.inr fun _ hm => by cases hm
    clean6 := hClean6'
    lt1280NoV6 := fun _ => hAssFromEmpty
    v6_entries := atSt.v6_entries
    kept := ⟨⟨st', hRunsInit'⟩,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedBelow, ipEvolvedBelow, ev,
          List.flatMap_append] using atSt.kept.below,
      by simpa [ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedAbove, ipEvolvedAbove, ev,
          List.flatMap_append] using atSt.kept.above,
      by simpa [Machines.Rfc.madeUp, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedUp,
          ipEvolvedUp, ev, List.flatMap_append] using atSt.kept.up,
      by simpa [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, ipNativeRoutedDown,
          ipEvolvedDown, ev, List.flatMap_append] using atSt.kept.down⟩
    now_eq := by
      rw [post.aux.stable.2.2.2.2.1, atSt.now_eq, IpLayerTop.latest_append,
        latest_singleton_none _ _ rfl, Nat.max_zero]
    aged := by show st.q.aged = out.ip.host.now.val; rw [post.aux.stable.2.2.2.2.1]; exact atSt.aged }⟩,
    hAssFromEmpty⟩

theorem ipNativeUnifiedRel_commitReadback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) :
    IpNativeLiveBounds ip ∧ ∃ frames, IpLayerQueue.Owes (ipMem R MB) ip.host.icmp frames := by
  obtain ⟨_, _, _, _, _, st, atSt⟩ := rel
  exact ⟨atSt.inv.nativeBounds, st.q.owed, atSt.inv.shadowRouted.owed⟩

end UnifiedIpCoreOps

#print axioms ipNativeUnifiedRel_configure_commit
#print axioms ipNativeUnifiedRel_commitReadback

end StackGlue.Poll
