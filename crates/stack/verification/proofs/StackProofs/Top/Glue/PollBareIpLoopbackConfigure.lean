import LinkLayer.Top.HasIpv4Broadcasts
import StackProofs.Effect.Stack.ConfigureLookups
import StackProofs.Top.Glue.PollBareIpLoopbackLowerIdle
import StackProofs.Top.Glue.PollBareIpLoopbackAddress
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem count_within (count : Usize) (small : count < 8#usize) :
    address_count count = ok count := by
  have maximum : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT ADDRESSES
    obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run, ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using value)
  unfold address_count
  simp only [maximum, Std.bind_ok, small, ↓reduceIte]

private structure FreshBareIpStack (s : stackOn! lm R0 MB0) : Prop where
  medium : s.link.medium = .Ip
  deviceMtu : s.link.device_mtu = 1500#u32
  noNotices : s.link.owed_up_len = 0#usize
  linkOwed : s.link.owed_len = 0#usize
  receiveLimit : s.link.receive_limit = core.num.Usize.MAX
  linkClock : Machines.callNow s.last_now ≤ s.link.now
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
  table : 0 < s.link.neighbours.val.length
  neighbours : s.link.neighbours.val = List.replicate s.link.neighbours.val.length fictionet_layer_link.NO_NEIGHBOUR
  neighboursUsed : s.link.neighbours_used = 0#usize
  ndEmpty : s.link.nd.own_len = 0#usize
  host4Empty : s.ip.host.v4_len = 0#usize
  host6Empty : s.ip.host.v6_len = 0#usize
  addressLimit : s.ip.host.address_limits.1 = 4#usize
  config : s.ip.host.config = initStackIpConfig 1500#usize true s.ip.host.config.ipv4_id_key
  linkMtu6 : s.ip.host.link_mtu6 = 0#u32
  icmpEmpty : s.ip.host.icmp.len = 0#usize
  routes4Empty : s.ip.host.routes4_len = 0#usize
  routes6Empty : s.ip.host.routes6_len = 0#usize
  firstDefaults : s.ip.host.default4 = 0#usize ∧ s.ip.host.default6 = 0#usize
  last6 : s.ip.host.last6 = (0#u128, 0#u128, none)
  last6Until : s.ip.host.last6_until = core.num.U64.MAX
  sixEmpty : s.ip.host.six.len = 0#usize
  sixGateway : s.ip.host.six.gateway = 0#u128
  sixRouter : s.ip.host.six.router = 0#u128

/-- The IPv4 send state installed by configuration on the bare-IP loopback. -/
structure BareIpLoopbackIpv4Ready (h : StackHost R0 MB0) : Prop where
  addressCount : h.v4_len = 1#usize
  address : h.v4.val[0]? = some bareIpLoopbackCidr
  config : h.config = initStackIpConfig 1500#usize true h.config.ipv4_id_key
  lastRoute : h.last4 = (0#u32, none)
  noRedirect : h.redirect4_set = false
  emptyRoutes : h.routes4_len = 0#usize
  noPmtu : h.has_pmtu4 = false
  payloadLimit : h.payload_max.1 = 1480#u32

private theorem bare_ip_loopback_fresh (s : ifaceOn! lm R0 MB0)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (time : time.Instant)
    (make : iface.InterfaceOf.new R0 MB0 lm.mem bareIpLoopbackDevice arenas none sources ports ipv4Ids ⟨[], none⟩ time =
      ok (some s, ⟨[], none⟩))
    (mtu : s.cx.device_ip_mtu = 1500#u32) : FreshBareIpStack s.stack := by
  have made := iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ time s make
  obtain ⟨caps, medium, mac, n, link, limits, ip0, ipCfg, capRead, linkOf,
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
    match LinkEffect.link_new_to_run lm.mem _
        arenas medium mac sources s.cx.device_ip_mtu (some link) linkNew with
    | .created (fields := fields) .. => exact ⟨fields.owedUpLenEq, fields.owedLenEq, fields.receiveLimitEq⟩
  obtain ⟨_, configured⟩ := IpEffect.configured_to_run (ipMem R0 MB0) ip0 ipCfg cfgRun
  have fields : s.stack.ip.host.v4_len = 0#usize ∧ s.stack.ip.host.v6_len = 0#usize ∧
      s.stack.ip.host.address_limits.1 = 4#usize ∧ s.stack.ip.host.link_mtu6 = 0#u32 ∧
      s.stack.ip.host.icmp.len = 0#usize ∧ s.stack.ip.host.routes4_len = 0#usize ∧
      s.stack.ip.host.routes6_len = 0#usize ∧ s.stack.ip.host.six.len = 0#usize ∧
      s.stack.ip.host.six.gateway = 0#u128 ∧ s.stack.ip.host.six.router = 0#u128 ∧
      s.stack.ip.host.want_wake = core.num.U64.MAX ∧
      s.stack.ip.host.has_pmtu4 = false ∧ s.stack.ip.host.redirect4_set = false ∧
      s.stack.ip.host.has_pmtu6 = false ∧ s.stack.ip.reasm.earliest = core.num.U64.MAX := by
    obtain ⟨_, _, limitsCall⟩ := Library.bind_ok_inv limitsRead
    have limit4 : limits.addresses4 = 4#usize := by
      unfold memory.Limits.new at limitsCall
      rw [← Result.ok_injective limitsCall]
      unfold ADDRESSES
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
        initStackIpConfig, layout.addresses4Eq, limit4] using reasmWake
  obtain ⟨has4, has6, cap4, mtu6, quietIcmp, r4, r6, sixLen, sixGw, sixRouter, resolution, noPmtu4, noRedirect,
    noPmtu6, reassembly⟩ := fields
  have cleared : s.stack.ip.host.last6 = (0#u128, 0#u128, none) ∧
      s.stack.ip.host.last6_until = core.num.U64.MAX := by
    rw [ipEq, configured.outEq]
    exact ⟨rfl, rfl⟩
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
    table := by rw [linkEq]; exact (LinkLayerState.new_places linkNew).room.neighbour
    neighbours := by rw [linkEq]; exact noNeighbours
    neighboursUsed := by rw [linkEq]; exact noUsed
    ndEmpty := by rw [linkEq]; exact noOwn
    host4Empty := has4
    host6Empty := has6
    addressLimit := cap4
    config := initStackIpConfig_own cfgEq
    linkMtu6 := mtu6
    icmpEmpty := quietIcmp
    routes4Empty := r4
    routes6Empty := r6
    firstDefaults := by rw [ipEq, configured.outEq]; exact (ip_new_first_defaults ipNew :)
    last6 := cleared.1
    last6Until := cleared.2
    sixEmpty := sixLen
    sixGateway := sixGw
    sixRouter := sixRouter }

/-- The clock step forgets no hop of a new stack, which has none. -/
private theorem FreshBareIpStack.after_clock {s : stackOn! lm R0 MB0} (fresh : FreshBareIpStack s) :
    FreshBareIpStack (clocked s) := { fresh with
  last6 := by simp only [fresh.last6, ite_self]
  last6Until := by simp only [fresh.last6Until, ite_self] }

private theorem bare_ip_loopback_stack_configure (before s : stackOn! lm R0 MB0) (clock : clocked before = s)
    (fresh : FreshBareIpStack s) :
    ∃ next, Stack.configure lm.mem before bareIpLoopbackAddressing.v4 bareIpLoopbackAddressing.n4
      bareIpLoopbackAddressing.v6 bareIpLoopbackAddressing.n6 bareIpLoopbackAddressing.routing =
        ok (true, next) ∧
      next.sources = (bareIpLoopbackCidr.address, 0#u128) ∧ next.link.medium = .Ip ∧
      next.ip.host.v4_len = 1#usize ∧ next.ip.host.v4.val[0]? = some bareIpLoopbackCidr ∧
      next.addresses.v4.val[0]? = some bareIpLoopbackCidr.address ∧
      next.sizes = (1480#usize, 1460#usize) ∧
      StackConfigGenMarked next.config_gen ∧
      next.link.owed_up_len = 0#usize ∧ next.last_now < next.link_due ∧
      next.ip.host.six.changes = next.generation ∧ BareIpLoopbackIpv4Ready next.ip.host ∧
      next.turn = .First ∧ BareIpLoopbackLowerIdle next ∧
      next.link.receive_limit = core.num.Usize.MAX ∧ Stack.sync_link_due lm.mem next = ok next := by
  have n4 : bareIpLoopbackAddressing.n4 = 1#usize := rfl
  have n6 : bareIpLoopbackAddressing.n6 = 0#usize := by unfold bareIpLoopbackAddressing iface.Addressing.NONE; rfl
  have routing : bareIpLoopbackAddressing.routing = fictionet_layer_ip.given.Routing.NONE := by
    unfold bareIpLoopbackAddressing iface.Addressing.NONE
    rfl
  have hostReset : ({ s.ip.host with v4_len := 0#usize } : StackHost R0 MB0) = s.ip.host := by
    rw [← fresh.host4Empty]
  let broadcasts := Array.repeat 4#usize 0#u32
  obtain ⟨kept, hostPlaces, linkPlaces, keeps, installed, hostHead, _⟩ :=
    bare_ip_loopback_install_address s.ip.host s.link broadcasts fresh.host4Empty
      (by rw [fresh.addressLimit]; decide) (.inl fresh.linkEmpty) fresh.table fresh.neighbours
  let h : StackHost R0 MB0 := { s.ip.host with
    v4 := hostPlaces, v4_len := 1#usize, last4 := (0#u32, none), last4_until := core.num.U64.MAX }
  let link : lm.State := { s.link with
    addresses := linkPlaces
    addresses_len := 1#usize
    arp_due := core.num.U64.MAX }
  have emptyRoutes := install_routes_none_id h s.last_now fresh.routes4Empty fresh.routes6Empty
    fresh.firstDefaults rfl rfl fresh.last6 fresh.last6Until
  let ip : StackEffect.StackIp R0 MB0 := { s.ip with host := h }
  obtain ⟨_, configuredIp, applyConfig⟩ := fresh_ip_configured ip (mtu := 1500#usize) (by decide)
    (by change s.ip.host.config.mtu = _; rw [fresh.config]; rfl) fresh.linkMtu6
  have configuredRun := IpEffect.configured_of_run _ _ _ applyConfig
  have ip6 : Ip.configure6 (ipMem R0 MB0) configuredIp s.last_now (initEmptySlice Cidr6) fictionet_layer_ip.given.Routing.NONE.gateway6 =
      ok { configuredIp with host := { configuredIp.host with six := { configuredIp.host.six with
        changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } } := by
    rw [show fictionet_layer_ip.given.Routing.NONE.gateway6 = 0#u128 from by unfold fictionet_layer_ip.given.Routing.NONE; rfl]
    apply ip_configure6_empty_on_empty
    · rw [applyConfig.outEq]; exact fresh.host6Empty
    · rw [applyConfig.outEq]; exact fresh.icmpEmpty
    · rw [applyConfig.outEq]; change s.ip.host.config.gateway6 = _; rw [fresh.config]; rfl
    · rw [applyConfig.outEq]; rfl
    · rw [applyConfig.outEq]; rfl
    · rw [applyConfig.outEq]; exact fresh.sixEmpty
    · rw [applyConfig.outEq]; exact fresh.sixGateway
    · rw [applyConfig.outEq]; exact fresh.sixRouter
  let ip6Out : StackEffect.StackIp R0 MB0 := { configuredIp with host := { configuredIp.host with six :=
    { configuredIp.host.six with changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } }
  let beforeCopy : stackOn! lm R0 MB0 := { s with ip := ip6Out, link }
  have one : beforeCopy.ip.host.v4_len = 1#usize := by change configuredIp.host.v4_len = _; rw [applyConfig.outEq]; rfl
  have sixEmpty : beforeCopy.ip.host.v6_len = 0#usize := by
    change configuredIp.host.v6_len = _; rw [applyConfig.outEq]; exact fresh.host6Empty
  have head : beforeCopy.ip.host.v4.val[0]? = some bareIpLoopbackCidr := by
    change configuredIp.host.v4.val[0]? = _; rw [applyConfig.outEq]; exact hostHead
  have ipReady : BareIpLoopbackIpv4Ready beforeCopy.ip.host := by
    have payloadCall : payload_limits 1500#usize = ok (1480#u32, 1460#u32) := by
      obtain ⟨lim, run, read4, read6⟩ := Library.ok_of_spec
        (IpLayerHost.payload_limits_spec 1500#usize (by decide) (by decide))
      have val4 : lim.1 = 1480#u32 := UScalar.eq_of_val_eq read4
      have val6 : lim.2 = 1460#u32 := UScalar.eq_of_val_eq read6
      exact run.trans (congrArg ok (Prod.ext val4 val6))
    have limit := applyConfig.payload4Call
    change payload_limits s.ip.host.config.mtu = _ at limit
    have mtu : s.ip.host.config.mtu = 1500#usize := by rw [fresh.config]; rfl
    rw [mtu, payloadCall] at limit
    have p4 := congrArg Prod.fst (Result.ok_injective limit).symm
    refine ⟨one, head, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change configuredIp.host.config = initStackIpConfig _ _ configuredIp.host.config.ipv4_id_key
      rw [applyConfig.outEq]
      exact initStackIpConfig_own fresh.config
    · change configuredIp.host.last4 = _
      rw [applyConfig.outEq]
      rfl
    · change configuredIp.host.redirect4_set = _
      rw [applyConfig.outEq]
      rfl
    · change configuredIp.host.routes4_len = _
      rw [applyConfig.outEq]
      exact fresh.routes4Empty
    · change configuredIp.host.has_pmtu4 = _
      rw [applyConfig.outEq]
      exact fresh.noPmtu4
    · change configuredIp.host.payload_max.1 = _
      rw [applyConfig.outEq]
      exact p4
  obtain ⟨out, copied, source4, copiedAddresses, _, _, copyIp, copyLink, copyTurn, copyNow, copiedSizes,
    sixCurrent, generation⟩ :=
    bare_ip_loopback_copy_address beforeCopy one sixEmpty head
  let next := if out.link.due < out.link.arp_due then { out with link_due := out.link.due }
    else { out with link_due := out.link.arp_due }
  have upperClock : out.last_now < core.num.U64.MAX := by
    rw [copyNow]
    exact lt_of_le_of_lt fresh.clockBound (by unfold facade.MAX_INSTANT_MS core.num.U64.MAX; decide)
  have due : out.link.due = core.num.U64.MAX := by rw [copyLink]; exact fresh.idleLink
  have arpDue : out.link.arp_due = core.num.U64.MAX := by rw [copyLink]
  have nextLater : next.last_now < next.link_due := by
    simpa only [next, due, arpDue, lt_irrefl, ↓reduceIte] using upperClock
  have sync : Stack.sync_link_due lm.mem out = ok next := by
    rw [StackEffect.sync_link_due_eq]
    dsimp only [next]
    split <;> rfl
  have hc0 : ∀ v4 n4, Stack.configure_loop0 lm.mem v4 n4 s.link 0#usize = ok
      (s.link.medium, s.link.receive_limit, s.link.device_mtu, s.link.address, s.link.addresses,
       s.link.addresses_len, s.link.ipv4_broadcasts, s.link.broadcasts_capacity, s.link.broadcasts_len,
       s.link.neighbours, s.link.neighbours_used, s.link.neighbour_hint, s.link.keep_ms,
       s.link.unreachable_ms, s.link.nd, s.link.owed, s.link.owed_start,
       s.link.owed_len, s.link.owed_up, s.link.owed_up_start, s.link.owed_up_len,
       s.link.upward_notices, s.link.now, s.link.due, s.link.arp_due, s.link.deferred,
       s.link.last_deferral, s.link.prior_deferral) := by
    intro v4 n4
    rw [StackEffect.configure_loop0_eq]; simp [fresh.linkEmpty]
  have hc2 : Stack.configure_loop2 lm.mem bareIpLoopbackAddressing.v6
      s.last_now 0#usize link 0#usize = ok
      (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses,
       link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
       link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms,
       link.unreachable_ms, link.nd.own, link.nd.own_len,
       link.nd.cache, link.nd.routers, link.nd.base_reachable_ms, link.nd.reachable_ms,
       link.nd.retrans_ms, link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
       link.nd.solicitations, link.nd.solicit_at, link.nd.random, link.nd.nonces,
       link.nd.generation, link.nd.router_told, link.nd.router_next, link.nd.dests,
       link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
       link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
       link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now,
       link.due, link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) := by
    rw [StackEffect.configure_loop2_eq]; simp [link, fresh.ndEmpty]
  have hc3 : Stack.configure_loop3 lm.mem bareIpLoopbackAddressing.v6
      s.last_now 0#usize link 0#usize = ok link := by
    rw [StackEffect.configure_loop3_eq]
    simp
  obtain ⟨v4, addressPrefix, addressValid⟩ :=
    Library.bind_ok_inv (bare_ip_loopback_address_valid R0 MB0)
  have addresses4 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) bareIpLoopbackAddressing.v4
      { «end» := 1#usize } = ok v4 := by
    rwa [n4] at addressPrefix
  have noneOwed : out.link.owed_up_len = 0#usize := by rw [copyLink]; exact fresh.noNotices
  refine ⟨next, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nextLater, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst clock
    rw [fictionet_stack.Stack.configure, n4, n6, routing]
    refine thenOk (count_within _ (by decide)) (thenOk (count_within _ (by decide)) ?_)
    refine thenOk addresses4 (thenOk (empty_prefix _) (thenOk addressValid ?_))
    simp only [↓reduceIte]
    refine thenOk (IpLayerHost.set_now_route_cache_eq _ _ _) ?_
    refine thenOk (take_redirect4_unset (clocked before).ip _ fresh.noRedirect) ?_
    refine thenOk (hc0 _ _) ?_
    rw [hostReset]
    have installedOne := installed
    rw [n4] at installedOne
    refine thenOk keeps (thenOk installedOne ?_)
    refine thenOk (empty_prefix broadcasts) (thenOk (LinkLayerTop.has_no_ipv4_broadcasts link fresh.noBroadcasts _ rfl)
      (thenOk (a := link) rfl (thenOk hc2 (thenOk hc3 ?_))))
    have written : gatewayWritten configuredIp.host fictionet_layer_ip.given.Routing.NONE.gateway4 = configuredIp.host := by
      have zero : fictionet_layer_ip.given.Routing.NONE.gateway4 = 0#u32 := by unfold fictionet_layer_ip.given.Routing.NONE; rfl
      rw [applyConfig.outEq, zero, ← show h.config.gateway4 = 0#u32 from
        congrArg Config.gateway4 fresh.config]
      rfl
    have unsetCfg : configuredIp.host.redirect4_set = false := by rw [applyConfig.outEq]; rfl
    exact thenOk emptyRoutes (thenOk configuredRun
      (thenOk (set_gateway4_settled unsetCfg (by rw [applyConfig.outEq]; exact fresh.icmpEmpty) written)
      (thenOk (empty_prefix _) (thenOk ip6 (thenOk copied (thenOk sync rfl))))))
  · dsimp only [next]; split <;> exact source4
  · dsimp only [next]; split <;> (change out.link.medium = _; rw [copyLink]; exact fresh.medium)
  · dsimp only [next]; split <;> (change out.ip.host.v4_len = _; rw [copyIp]; exact one)
  · dsimp only [next]; split <;> (change out.ip.host.v4.val[0]? = _; rw [copyIp]; exact head)
  · dsimp only [next]; split <;> (change out.addresses.v4.val[0]? = _; rw [copiedAddresses]; rfl)
  · have ipMtu : beforeCopy.ip.host.config.mtu = 1500#usize := by
      change configuredIp.host.config.mtu = _
      rw [applyConfig.outEq]
      change s.ip.host.config.mtu = _
      rw [fresh.config]
      rfl
    have deviceMtu : beforeCopy.link.device_mtu = 1500#u32 := fresh.deviceMtu
    have enabled : ¬ 1500#u32 < fictionet_layer_link.nd.MIN_LINK_MTU := by
      unfold fictionet_layer_link.nd.MIN_LINK_MTU
      decide
    have limits : out.sizes = (1480#usize, 1460#usize) := by
      rw [copiedSizes, ipMtu, deviceMtu]
      simp only [enabled, ↓reduceIte]
      apply Prod.ext
      · apply UScalar.eq_of_val_eq
        rw [CodecMeaning.usize_sat_sub_val]
        unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
        rfl
      · apply UScalar.eq_of_val_eq
        rw [CodecMeaning.usize_sat_sub_val]
        unfold fictionet_layer_ip.v6.HEADER fictionet_proto_ip.ipv6.HEADER
        rfl
    dsimp only [next]
    split <;> exact limits
  · dsimp only [next]
    split <;> exact generation
  · dsimp only [next]
    split <;> exact noneOwed
  · dsimp only [next]
    split <;> exact sixCurrent.symm
  · have ready : BareIpLoopbackIpv4Ready out.ip.host := by rw [copyIp]; exact ipReady
    dsimp only [next]
    split <;> exact ready
  · have first : out.turn = .First := by rw [copyTurn]; exact fresh.turn
    dsimp only [next]
    split <;> exact first
  · have lowers (deadline : U64) (later : out.last_now < deadline) :
        BareIpLoopbackLowerIdle { out with link_due := deadline } := by
      refine ⟨?_, ?_, later, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (StackEffect.copied_keeps_lookups copied).trans fresh.lookups⟩
      · rw [copyLink]; exact fresh.noNotices
      · rw [copyLink]; exact fresh.linkOwed
      · rw [copyLink, copyNow]; exact fresh.linkClock
      · rw [copyIp]; change configuredIp.host.icmp.len = _
        rw [applyConfig.outEq]; exact fresh.icmpEmpty
      · rw [copyIp]; change configuredIp.host.routes4_len = _
        rw [applyConfig.outEq]; exact fresh.routes4Empty
      · rw [copyIp]; change configuredIp.host.routes6_len = _
        rw [applyConfig.outEq]; exact fresh.routes6Empty
      · have wake : out.ip.reasm.earliest = core.num.U64.MAX := by
          rw [copyIp]; change configuredIp.reasm.earliest = _
          rw [applyConfig.outEq]; exact fresh.reassembly
        rwa [wake]
      · have wake : out.ip.host.want_wake = core.num.U64.MAX := by
          rw [copyIp]; change configuredIp.host.want_wake = _
          rw [applyConfig.outEq]; exact fresh.resolution
        rwa [wake]
      · rw [copyIp]; exact ipReady.noPmtu
      · rw [copyIp]; change configuredIp.host.has_pmtu6 = _
        rw [applyConfig.outEq]; exact fresh.noPmtu6
    have same : next = { out with link_due := core.num.U64.MAX } := by
      simp [next, due, arpDue]
    rw [same]
    exact lowers _ upperClock
  · have limit : out.link.receive_limit = core.num.Usize.MAX := by
      rw [copyLink]; exact fresh.receiveLimit
    dsimp only [next]
    split <;> exact limit
  · rw [StackEffect.sync_link_due_eq]
    simp [next, due, arpDue]

/-- The bare-IP loopback's actual public constructor and configuration
install its single local IPv4 source for subsequent UDP synchronization. -/
theorem bare_ip_loopback_interface_configure (room : StackEffect.LinkRoom arenas) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant) :
    ∃ (s next : ifaceOn! lm R0 MB0),
      iface.InterfaceOf.new R0 MB0 lm.mem bareIpLoopbackDevice arenas none sources ports ipv4Ids ⟨[], none⟩ stamp =
        ok (some s, ⟨[], none⟩) ∧
      iface.InterfaceOf.give_ip_addrs lm.mem s bareIpLoopbackCidrs = ok (true, next) ∧
      next.cx.addressing = bareIpLoopbackAddressing ∧ next.cx.device_ip_mtu = 1500#u32 ∧
      next.stack.sources = (bareIpLoopbackCidr.address, 0#u128) ∧ next.stack.link.medium = .Ip ∧
      next.stack.ip.host.v4_len = 1#usize ∧
      next.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr ∧
      next.stack.addresses.v4.val[0]? = some bareIpLoopbackCidr.address ∧
      next.stack.sizes = (1480#usize, 1460#usize) ∧
      next.now = stamp ∧ next.changed = false ∧
      StackConfigGenMarked next.stack.config_gen ∧
      next.stack.link.owed_up_len = 0#usize ∧ next.stack.last_now < next.stack.link_due ∧
      next.stack.ip.host.six.changes = next.stack.generation ∧ BareIpLoopbackIpv4Ready next.stack.ip.host ∧
      next.stack.turn = .First ∧ BareIpLoopbackLowerIdle next.stack ∧
      next.stack.link.receive_limit = core.num.Usize.MAX ∧ Stack.sync_link_due lm.mem next.stack = ok next.stack := by
  obtain ⟨s, make, mtu⟩ := bare_ip_loopback_interface room sources ports ipv4Ids stamp
  obtain ⟨stack, setup, localSource, medium, one, head, copiedHead, limits, generation,
    noNotices, notDue, sixCurrent, ready, turn, lower, limit, linkDueCurrent⟩ :=
    bare_ip_loopback_stack_configure s.stack _ rfl
      (bare_ip_loopback_fresh s sources ports ipv4Ids stamp make mtu).after_clock
  have configured : iface.InterfaceOf.configure lm.mem s bareIpLoopbackAddressing =
      ok (true, { s with cx := { s.cx with addressing := bareIpLoopbackAddressing }, changed := false, stack }) := by
    unfold iface.InterfaceOf.configure
    exact thenOk setup rfl
  obtain ⟨kept, setRun⟩ := bare_ip_loopback_set_ip_addrs (StackEffect.iface_new_addresses make).1
    (iface_new_given_routes make) configured
  let installed : ifaceOn! lm R0 MB0 :=
    { s with cx := { s.cx with addressing := bareIpLoopbackAddressing }, changed := false, stack := stack }
  refine ⟨s, { installed with cx := { installed.cx with given_addrs := kept } }, make, setRun, rfl, mtu, localSource, medium, one, head, copiedHead, limits,
    (iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ stamp s make).nowEq, rfl, generation,
    noNotices, notDue, sixCurrent, ready, turn, lower, limit, linkDueCurrent⟩

/-- A fresh interface over the bare-IP loopback has no address. -/
theorem bare_ip_loopback_unaddressed {s : ifaceOn! lm R0 MB0} {sources : fictionet_layer_link.Sources}
    {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {stamp : time.Instant}
    (make : iface.InterfaceOf.new R0 MB0 lm.mem bareIpLoopbackDevice arenas none sources ports ipv4Ids ⟨[], none⟩ stamp =
      ok (some s, ⟨[], none⟩)) : Unaddressed s.stack := by
  obtain ⟨_, again, mtu⟩ := bare_ip_loopback_interface (interface_new_some make).1 sources ports ipv4Ids stamp
  obtain rfl := Option.some.inj (Prod.mk.inj (Library.ok_inj (make.symm.trans again))).1
  have fresh := bare_ip_loopback_fresh s sources ports ipv4Ids stamp make mtu
  exact ⟨fresh.host4Empty, fresh.host6Empty, by rw [fresh.config]; rfl⟩

#print axioms bare_ip_loopback_interface_configure
#print axioms bare_ip_loopback_unaddressed

end StackGlue.Poll
