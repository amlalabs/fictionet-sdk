import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Top.Glue.PollNativeSetGateway4Stages
import StackProofs.Top.Glue.PollNativeConfigureGateway
import StackProofs.Effect.Stack.InstallRoutes
import IpLayer.Lemmas.NativeApply6Owed

/-! The original owed queue follows both native family passes and the exact
returned Stack of one successful configuration call. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerDropTo
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

private theorem configure_add4_address_frame {before after : StackDifftest.StackHost im}
    {cidr : Cidr4} {added : Bool} (run : Host.add4 (ipMem im) before cidr = ok (added, after)) :
    after = { before with
      v4 := after.v4, v4_len := after.v4_len, last4 := after.last4, last4_until := after.last4_until } := by
  unfold Host.add4 at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases limits : before.address_limits
  simp [limits] at run
  split at run
  · cases (Library.ok_pair_inj run).2
    rfl
  · iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · cases (Library.ok_pair_inj run).2
      rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      rfl

/-- Installing the IPv4 addresses writes the IPv4 address table and the kept next hop only. -/
theorem configure_loop1_address_frame {addrs : Array Cidr4 8#usize} {len kept count count' i : Usize}
    {host host' : StackDifftest.StackHost im} {link link'}
    {broadcasts broadcasts' : Array U32 4#usize}
    (run : Stack.configure_loop1 lm.mem im.mem addrs len host link kept broadcasts count i = ok (host', link', broadcasts', count')) :
    host' = { host with
      v4 := host'.v4, v4_len := host'.v4_len, last4 := host'.last4, last4_until := host'.last4_until } := by
  replace run := StackEffect.configure_loop1_rounds.mp run
  induction run with
  | done _ => rfl
  | round _ _ _ _ add _ _ _ _ _ _ ih => exact ih.trans (by rw [configure_add4_address_frame add])

theorem NativeStackConfigureStages.keeps_owed_before_recheck {before out : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out)
    (gw : SetGateway4Stages stages.configured before.last_now routing.gateway4 stages.redirect
      stages.gatewaySet) :
    gw.kept.icmp = before.ip.host.icmp := by
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  have tookFrame : stages.hostTaken.icmp = before.ip.host.icmp := by
    rcases took with ⟨_, _, hostEq⟩ | ⟨_, hostEq, _⟩
    · have queueEq := congrArg (fun host : StackDifftest.StackHost im => host.icmp) hostEq
      exact queueEq
    · have queueEq := congrArg (fun host : StackDifftest.StackHost im => host.icmp) hostEq
      exact queueEq
  have addresses := configure_loop1_address_frame stages.address4
  have addressesQueue := congrArg (fun host : StackDifftest.StackHost im => host.icmp) addresses
  have addrsFrame : stages.hostV4.icmp = stages.hostTaken.icmp := addressesQueue
  obtain ⟨_, _, _, _, _, routeRun, _⟩ :=
    StackEffect.install_routes_readback stages.hostV4 before.last_now routing
  have routeEq := Library.ok_inj (stages.routes.symm.trans routeRun)
  have routeFrame : stages.routed.icmp = stages.hostV4.icmp := by
    rw [routeEq]
    rfl
  obtain ⟨_, _, configured⟩ := native_configured_readback stages.configureIp
  have configuredFrame : stages.configured.host.icmp = stages.routed.icmp :=
    congrArg (fun ip : StackEffect.StackIp im => ip.host.icmp) configured
  have keptFrame : gw.kept.icmp = stages.configured.host.icmp := by
    have queueEq := congrArg (fun host : StackDifftest.StackHost im => host.icmp) gw.kept_frame
    exact queueEq
  exact keptFrame.trans (configuredFrame.trans (routeFrame.trans (addrsFrame.trans tookFrame)))

private def configurePathMtu (host : StackDifftest.StackHost im) :=
  (host.pmtu4, host.has_pmtu4, host.pmtu6, host.has_pmtu6, host.path_mtu_entries, host.now)

/-- Installing new addresses and routes does not clear learned path MTUs.
The actual returned stack preserves both tables, occupancy flags, geometry
and the host clock at which those entries are interpreted. -/
theorem NativeStackConfigureStages.keeps_learned_mtu {before out : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    out.ip.host.pmtu4 = before.ip.host.pmtu4 ∧ out.ip.host.has_pmtu4 = before.ip.host.has_pmtu4 ∧
    out.ip.host.pmtu6 = before.ip.host.pmtu6 ∧ out.ip.host.has_pmtu6 = before.ip.host.has_pmtu6 ∧
    out.ip.host.path_mtu_entries = before.ip.host.path_mtu_entries ∧ out.ip.host.now = before.ip.host.now := by
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  have tookFrame : configurePathMtu stages.hostTaken = configurePathMtu before.ip.host := by
    rcases took with ⟨_, _, hostEq⟩ | ⟨_, hostEq, _⟩
    · have projected := congrArg configurePathMtu hostEq
      exact projected
    · have projected := congrArg configurePathMtu hostEq
      exact projected
  have addresses := configure_loop1_address_frame stages.address4
  have addressMtu := congrArg configurePathMtu addresses
  have addressFrame : configurePathMtu stages.hostV4 = configurePathMtu stages.hostTaken :=
    addressMtu
  obtain ⟨tick, _, _, _, _, routeRun, time, _⟩ :=
    StackEffect.install_routes_readback stages.hostV4 before.last_now routing
  have routeEq := Library.ok_inj (stages.routes.symm.trans routeRun)
  have clock : tick = stages.hostV4.now := by
    have stored : stages.hostV4.now = before.ip.host.now :=
      congrArg (·.2.2.2.2.2) (addressFrame.trans tookFrame)
    have reached := stages.reached
    apply UScalar.eq_of_val_eq
    rw [time, stored]
    split_ifs <;> omega
  have routeFrame : configurePathMtu stages.routed = configurePathMtu stages.hostV4 := by
    rw [routeEq, clock]
    rfl
  obtain ⟨_, _, configured⟩ := native_configured_readback stages.configureIp
  have configuredFrame : configurePathMtu stages.configured.host = configurePathMtu stages.routed :=
    congrArg (fun ip : StackEffect.StackIp im => configurePathMtu ip.host) configured
  obtain ⟨gw⟩ := set_gateway4_stages stages.setGateway
  have gatewayFrame : configurePathMtu stages.gatewaySet.host = configurePathMtu stages.configured.host := by
    have projected := congrArg configurePathMtu gw.host_frame
    exact projected
  have configuredV6 := native_configure6_field_frame (ipMem im) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  have v6Frame : configurePathMtu stages.configuredV6.host = configurePathMtu stages.gatewaySet.host := by
    have projected := congrArg (fun ip : StackEffect.StackIp im => configurePathMtu ip.host) configuredV6
    exact projected
  rw [stages.returned_layers.2.1]
  simpa only [configurePathMtu, Prod.mk.injEq] using
    v6Frame.trans (gatewayFrame.trans
      (configuredFrame.trans (routeFrame.trans (addressFrame.trans tookFrame))))

private def nativeStaticRouteFields (host : StackDifftest.StackHost im) :=
  (host.routes4, host.routes4_len, host.routes6, host.routes6_len, host.route_limits)

theorem NativeStackConfigureStages.returned_static_routes {before out : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    {routing : fictionet_layer_ip.given.Routing} (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    out.ip.host.routes4_len.val = min routing.routes4_len.val (min 8 before.ip.host.route_limits.1.val) ∧
    out.ip.host.routes6_len.val = min routing.routes6_len.val (min 8 before.ip.host.route_limits.2.val) ∧
    out.ip.host.routes4.val.take out.ip.host.routes4_len.val =
      routing.routes4.val.take out.ip.host.routes4_len.val ∧
    out.ip.host.routes6.val.take out.ip.host.routes6_len.val =
      routing.routes6.val.take out.ip.host.routes6_len.val ∧
    out.ip.host.route_limits = before.ip.host.route_limits := by
  have took := native_configure_take_redirect4_readback
    (before := before) (after := { before with ip := { before.ip with host := stages.hostTaken } })
    stages.takeRedirect
  have takenLimits : stages.hostTaken.route_limits = before.ip.host.route_limits := by
    rcases took with ⟨_, _, hostEq⟩ | ⟨_, hostEq, _⟩
    · have projected := congrArg (fun host : StackDifftest.StackHost im => host.route_limits) hostEq
      exact projected
    · have projected := congrArg (fun host : StackDifftest.StackHost im => host.route_limits) hostEq
      exact projected
  have addresses := configure_loop1_address_frame stages.address4
  have addressLimits := congrArg (fun host : StackDifftest.StackHost im => host.route_limits) addresses
  let routeInput := stages.hostV4
  obtain ⟨_, route4, len4, route6, len6, installed, _, limits4, limits6, prefix4, prefix6⟩ :=
    StackEffect.install_routes_readback routeInput before.last_now routing
  have routeEq := Library.ok_inj (stages.routes.symm.trans installed)
  obtain ⟨_, _, configured⟩ := native_configured_readback stages.configureIp
  have configureRoutes : nativeStaticRouteFields stages.configured.host =
      nativeStaticRouteFields stages.routed :=
    congrArg (fun ip : StackEffect.StackIp im => nativeStaticRouteFields ip.host) configured
  obtain ⟨gw⟩ := set_gateway4_stages stages.setGateway
  have gatewayRoutes : nativeStaticRouteFields stages.gatewaySet.host =
      nativeStaticRouteFields stages.configured.host := by
    have projected := congrArg nativeStaticRouteFields gw.host_frame
    exact projected
  have configuredV6 := native_configure6_field_frame (ipMem im) before.last_now
    stages.valid6 routing.gateway6 stages.configure6
  have v6Routes : nativeStaticRouteFields stages.configuredV6.host =
      nativeStaticRouteFields stages.gatewaySet.host := by
    have projected := congrArg (fun ip : StackEffect.StackIp im => nativeStaticRouteFields ip.host) configuredV6
    exact projected
  have finalFields := v6Routes.trans (gatewayRoutes.trans configureRoutes)
  rw [← stages.returned_layers.2.1, routeEq] at finalFields
  change (out.ip.host.routes4, out.ip.host.routes4_len, out.ip.host.routes6,
    out.ip.host.routes6_len, out.ip.host.route_limits) =
      (route4, len4, route6, len6, stages.hostV4.route_limits) at finalFields
  simp only [Prod.mk.injEq] at finalFields
  obtain ⟨r4, n4, r6, n6, limits⟩ := finalFields
  have routeLimits : stages.hostV4.route_limits = before.ip.host.route_limits :=
    addressLimits.trans takenLimits
  change len4.val = min routing.routes4_len.val (min 8 stages.hostV4.route_limits.1.val) at limits4
  change len6.val = min routing.routes6_len.val (min 8 stages.hostV4.route_limits.2.val) at limits6
  rw [routeLimits] at limits4 limits6
  rw [r4, n4, r6, n6, limits]
  exact ⟨limits4, limits6, prefix4, prefix6, routeLimits⟩

end StackGlue.Poll
