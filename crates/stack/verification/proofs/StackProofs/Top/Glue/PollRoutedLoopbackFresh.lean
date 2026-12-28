import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: the freshly built stack

The readbacks of the freshly built bare-IP loopback stack (MTU 1500, standard
arenas) that the routed configure uses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The readbacks of the freshly built bare-IP loopback stack that configure uses. -/
structure RoutedFreshStack (s : Stack R0 MB0) : Prop where
  medium : s.link.medium = .Ip
  deviceMtu : s.link.device_mtu = 1500#u32
  noNotices : s.link.owed_up_len = 0#usize
  linkOwed : s.link.owed_len = 0#usize
  receiveLimit : s.link.receive_limit = core.num.Usize.MAX
  linkClock : Machines.callNow s.last_now ≤ s.link.now
  ipNow : s.ip.host.now = 0#u64
  turn : s.turn = .First
  lookups : s.lookups = .Last
  reassembly : s.ip.reasm.earliest = core.num.U64.MAX
  resolution : s.ip.host.want_wake = core.num.U64.MAX
  noPmtu4 : s.ip.host.has_pmtu4 = false
  noRedirect : s.ip.host.redirect4_set = false
  noPmtu6 : s.ip.host.has_pmtu6 = false
  idleLink : s.link.due = core.num.U64.MAX
  clockBound : s.last_now ≤ facade.MAX_INSTANT_MS
  linkEmpty : s.link.addresses_len = 0#usize
  noBroadcasts : s.link.broadcasts_len = 0#usize
  neighbours : s.link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR
  neighboursUsed : s.link.neighbours_used = 0#usize
  ndEmpty : s.link.nd.own_len = 0#usize
  host4Empty : s.ip.host.v4_len = 0#usize
  host6Empty : s.ip.host.v6_len = 0#usize
  addressLimit : s.ip.host.address_limits.1 = 4#usize
  routeLimit : s.ip.host.route_limits.1 = 8#usize
  config : s.ip.host.config = initStackIpConfig 1500#usize true s.ip.host.config.ipv4_id_key
  linkMtu6 : s.ip.host.link_mtu6 = 0#u32
  icmpEmpty : s.ip.host.icmp.len = 0#usize
  routes4Empty : s.ip.host.routes4_len = 0#usize
  routes6Empty : s.ip.host.routes6_len = 0#usize
  last4 : s.ip.host.last4 = (0#u32, none)
  last4Until : s.ip.host.last4_until = core.num.U64.MAX
  last6 : s.ip.host.last6 = (0#u128, 0#u128, none)
  last6Until : s.ip.host.last6_until = core.num.U64.MAX
  sixEmpty : s.ip.host.six.len = 0#usize
  sixGateway : s.ip.host.six.gateway = 0#u128
  sixRouter : s.ip.host.six.router = 0#u128

/-- The freshly built bare-IP loopback interface at MTU 1500 has those readbacks. -/
theorem routed_loopback_fresh (s : iface.InterfaceOf R0 MB0)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (time : time.Instant)
    (make : iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ time =
      ok (some s, ⟨[], none⟩))
    (mtu : s.cx.device_ip_mtu = 1500#u32) : RoutedFreshStack s.stack := by
  have made := iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ time s make
  obtain ⟨caps, medium, mac, n, arenas, link, limits, ip0, ipCfg, capRead, linkOf, _,
    linkNew, linkEq, _, _, mtuVal, limitsRead, _, ipNew, cfgRun, ipEq, cfgEq, _⟩ := made.readback
  have capEq : caps = ⟨.Ip, 1500#usize, true⟩ := (Result.ok_injective capRead).symm
  subst caps
  have nEq : n = 1500#usize := by
    apply UScalar.eq_of_val_eq
    exact mtuVal.symm.trans (congrArg UScalar.val mtu)
  subst n
  obtain ⟨_, linkCall⟩ := linkOf
  have mediumEq : medium = .Ip := (link_of_picks linkCall).1
  obtain ⟨linkMedium, linkMtu, _, noAddrs, noBroadcasts, noNeighbours, noUsed, noOwn, _, linkDue, _⟩ :=
    link_new_initial_fields arenas medium mac sources s.cx.device_ip_mtu link linkNew
  have queues : link.owed_up_len = 0#usize ∧ link.owed_len = 0#usize ∧
      link.receive_limit = core.num.Usize.MAX := by
    match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
        arenas medium mac sources s.cx.device_ip_mtu (some link) linkNew with
    | .created (fields := fields) .. => exact ⟨fields.owedUpLenEq, fields.owedLenEq, fields.receiveLimitEq⟩
  obtain ⟨_, configured⟩ := IpEffect.configured_to_run (ipMem R0 MB0) ip0 ipCfg cfgRun
  have fields : s.stack.ip.host.now = 0#u64 ∧ s.stack.ip.host.v4_len = 0#usize ∧ s.stack.ip.host.v6_len = 0#usize ∧
      s.stack.ip.host.address_limits.1 = 4#usize ∧ s.stack.ip.host.route_limits.1 = 8#usize ∧
      s.stack.ip.host.link_mtu6 = 0#u32 ∧
      s.stack.ip.host.icmp.len = 0#usize ∧ s.stack.ip.host.routes4_len = 0#usize ∧
      s.stack.ip.host.routes6_len = 0#usize ∧ s.stack.ip.host.six.len = 0#usize ∧
      s.stack.ip.host.six.gateway = 0#u128 ∧ s.stack.ip.host.six.router = 0#u128 ∧
      s.stack.ip.host.want_wake = core.num.U64.MAX ∧
      s.stack.ip.host.has_pmtu4 = false ∧ s.stack.ip.host.redirect4_set = false ∧
      s.stack.ip.host.has_pmtu6 = false ∧ s.stack.ip.reasm.earliest = core.num.U64.MAX := by
    obtain ⟨_, _, limitsCall⟩ := Library.bind_ok_inv limitsRead
    obtain ⟨_, _, limitsCall⟩ := Library.bind_ok_inv limitsCall
    have limit4 : limits.addresses4 = 4#usize := by
      unfold memory.Limits.new at limitsCall
      rw [← Result.ok_injective limitsCall]
      unfold ADDRESSES
      rfl
    have limitRoutes : limits.routes4 = 8#usize := by
      unfold memory.Limits.new at limitsCall
      rw [← Result.ok_injective limitsCall]
      unfold routes.ROUTES
      rfl
    cases (IpEffect.ip_new_effect (ipMem R0 MB0) _ _ _ _).mp ipNew with
    | created _ layoutCall _ icmpNew hostNew reasmNew hostEq reasmEq =>
      obtain ⟨_, layout⟩ := IpEffect.layout_to_run _ _ layoutCall
      obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem R0 MB0) _ _ _ _ _ _ _ _).mp hostNew
      obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect (ipMem R0 MB0) _ _ _ _).mp icmpNew
      rw [ipEq, configured.outEq, hostEq, host.outEq]
      have reasmWake : ip0.reasm.earliest = core.num.U64.MAX := by
        rw [reasmEq]
        unfold reasm.Reassembly.new at reasmNew
        obtain ⟨⟨_, _⟩, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
        obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
        obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
        rw [← Result.ok_injective reasmNew]
      simpa [IpEffect.clearedHost, IpEffect.hostNewState, owed.lenEq, NO_CONFIGURED6,
        initStackIpConfig, layout.addresses4Eq, limit4, layout.routes4Eq, limitRoutes] using reasmWake
  obtain ⟨ipNow, has4, has6, cap4, routeCap, mtu6, quietIcmp, r4, r6, sixLen, sixGw, sixRouter, resolution, noPmtu4, noRedirect,
    noPmtu6, reassembly⟩ := fields
  have cleared : s.stack.ip.host.last4 = (0#u32, none) ∧
      s.stack.ip.host.last4_until = core.num.U64.MAX ∧
      s.stack.ip.host.last6 = (0#u128, 0#u128, none) ∧
      s.stack.ip.host.last6_until = core.num.U64.MAX := by
    rw [ipEq, configured.outEq]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact {
    medium := by rw [linkEq]; exact linkMedium.trans mediumEq
    deviceMtu := by rw [linkEq]; exact linkMtu.trans mtu
    noNotices := by rw [linkEq]; exact queues.1
    linkOwed := by rw [linkEq]; exact queues.2.1
    receiveLimit := by rw [linkEq]; exact queues.2.2
    linkClock := by
      rw [linkEq]
      change Machines.callNow s.stack.last_now ≤ LinkEffect.advancedNow link.now s.stack.last_now
      unfold LinkEffect.advancedNow
      split
      · exact le_rfl
      · exact le_of_not_gt ‹_›
    ipNow := ipNow
    turn := made.turnFirst
    lookups := StackEffect.iface_new_lookups make
    reassembly := reassembly
    resolution := resolution
    noPmtu4 := noPmtu4
    noRedirect := noRedirect
    noPmtu6 := noPmtu6
    idleLink := by rw [linkEq]; exact linkDue
    clockBound := made.ifaceInvariants.lastNowLeMax
    linkEmpty := by rw [linkEq]; exact noAddrs
    noBroadcasts := by rw [linkEq]; exact noBroadcasts
    neighbours := by rw [linkEq]; exact noNeighbours
    neighboursUsed := by rw [linkEq]; exact noUsed
    ndEmpty := by rw [linkEq]; exact noOwn
    host4Empty := has4
    host6Empty := has6
    addressLimit := cap4
    routeLimit := routeCap
    config := initStackIpConfig_own cfgEq
    linkMtu6 := mtu6
    icmpEmpty := quietIcmp
    routes4Empty := r4
    routes6Empty := r6
    last4 := cleared.1
    last4Until := cleared.2.1
    last6 := cleared.2.2.1
    last6Until := cleared.2.2.2
    sixEmpty := sixLen
    sixGateway := sixGw
    sixRouter := sixRouter }

end StackGlue.Poll
