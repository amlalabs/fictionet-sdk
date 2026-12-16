import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Effect.Stack.InstallRoutes
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! # Routed bare-IP loopback fixture: builder and configure with static routes

The bare-IP loopback interface (`192.0.2.1/32`, MTU 1500, standard arenas)
configured through the actual `InterfaceOf.configure` with two native IPv4
static route rows and a default gateway `203.0.113.254`. The rows used by the
examples all cover the peer `198.51.100.7`: `198.51.100.0/24` via
`203.0.113.1`, `198.51.100.0/25` via `203.0.113.2` and `198.51.100.0/24` via
`203.0.113.3`. The configure readback holds for any two rows: the native
`install_routes` installs them in order without inspecting them. The last
section evaluates the ordered route match and the next-hop selection rule on
the example rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- The peer `198.51.100.7`, inside every example prefix. -/
def routedPeer4 : U32 := 3325256711#u32
/-- `198.51.101.7`, outside every example prefix: the default gateway applies. -/
def routedOffTable4 : U32 := 3325256967#u32
/-- `198.51.100.0`. -/
def routedPrefix4 : U32 := 3325256704#u32
/-- `203.0.113.1`. -/
def routedHopWide : U32 := 3405803777#u32
/-- `203.0.113.2`. -/
def routedHopNarrow : U32 := 3405803778#u32
/-- `203.0.113.3`. -/
def routedHopTwin : U32 := 3405803779#u32
/-- The default gateway `203.0.113.254`. -/
def routedDefault4 : U32 := 3405804030#u32

/-- `198.51.100.0/24` via `203.0.113.1`, never expiring. -/
def routedRowWide : routes.Route4 := ⟨routedPrefix4, 24#u8, routedHopWide, 18446744073709551615#u64⟩
/-- `198.51.100.0/25` via `203.0.113.2`, never expiring. -/
def routedRowNarrow : routes.Route4 := ⟨routedPrefix4, 25#u8, routedHopNarrow, 18446744073709551615#u64⟩
/-- `198.51.100.0/24` via `203.0.113.3`, never expiring. -/
def routedRowTwin : routes.Route4 := ⟨routedPrefix4, 24#u8, routedHopTwin, 18446744073709551615#u64⟩

/-- The default gateway and the two static IPv4 rows `r0, r1`, in that order. -/
def routedLoopbackRouting (r0 r1 : routes.Route4) : Routing where
  gateway4 := routedDefault4
  gateway6 := 0#u128
  routes4 := Array.make 8#usize [r0, r1, routes.NO_ROUTE4, routes.NO_ROUTE4, routes.NO_ROUTE4,
    routes.NO_ROUTE4, routes.NO_ROUTE4, routes.NO_ROUTE4]
  routes4_len := 2#usize
  routes6 := Array.repeat 8#usize routes.NO_ROUTE6
  routes6_len := 0#usize

/-- The loopback address `192.0.2.1/32` with the routing above. -/
def routedLoopbackAddressing (r0 r1 : routes.Route4) : iface.Addressing :=
  { bareIpLoopbackAddressing with routing := routedLoopbackRouting r0 r1 }

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem count_within (count : Usize) (small : count < 8#usize) :
    address_count count = ok count := by
  have maximum : IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold IFACE_MAX_ADDR_COUNT ADDRESSES
    obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run, ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using value)
  unfold address_count
  simp only [maximum, Std.bind_ok, small, ↓reduceIte]

private theorem empty_prefix {α : Type} {n : Usize} (a : Array α n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
      ok (initEmptySlice α) := by
  obtain ⟨part, run, value⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      a.to_slice (by simp [Slice.length, Array.val_to_slice]))
  change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice = _
  rw [run]
  congr 1
  apply Slice.ext
  rw [value.1]
  simp [initEmptySlice, List.slice]

/-- The readbacks of the freshly built bare-IP loopback stack that configure uses. -/
structure RoutedFreshStack (s : Stack R0 MB0) : Prop where
  medium : s.link.medium = .Ip
  deviceMtu : s.link.device_mtu = 1500#u32
  noNotices : s.link.owed_up_len = 0#usize
  linkOwed : s.link.owed_len = 0#usize
  receiveLimit : s.link.receive_limit = core.num.Usize.MAX
  linkClock : Machines.callNow s.last_now ≤ s.link.now
  turn : s.turn = .First
  identRetry : s.ip.host.ident4_wake = 0#u64
  reassembly : s.ip.reasm.earliest = core.num.U64.MAX
  resolution : s.ip.host.want_wake = core.num.U64.MAX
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
  config : s.ip.host.config = initStackIpConfig 1500#usize true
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
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (time : time.Instant)
    (make : iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ⟨[], none⟩ time =
      ok (some s, ⟨[], none⟩))
    (mtu : s.cx.device_ip_mtu = 1500#u32) : RoutedFreshStack s.stack := by
  have made := iface_new_initial_facts bareIpLoopbackDevice none sources ports _ _ time s make
  obtain ⟨caps, medium, mac, n, arenas, link, limits, ip0, ipCfg, capRead, linkOf, _,
    linkNew, linkEq, _, _, mtuVal, limitsRead, _, ipNew, cfgRun, ipEq, cfgEq, _⟩ := made.readback
  have capEq : caps = ⟨.Ip, 1500#usize, true⟩ := (Result.ok_injective capRead).symm
  subst caps
  have nEq : n = 1500#usize := by
    apply UScalar.eq_of_val_eq
    exact mtuVal.symm.trans (congrArg UScalar.val mtu)
  subst n
  obtain ⟨_, linkCall⟩ := linkOf
  have mediumEq : medium = .Ip := by
    exact (congrArg Prod.fst (Result.ok_injective linkCall)).symm
  obtain ⟨linkMedium, linkMtu, _, noAddrs, noBroadcasts, noNeighbours, noUsed, noOwn, _, linkDue, _⟩ :=
    link_new_initial_fields arenas medium mac sources s.cx.device_ip_mtu link linkNew
  have queues : link.owed_up_len = 0#usize ∧ link.owed_len = 0#usize ∧
      link.receive_limit = core.num.Usize.MAX := by
    match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
        arenas medium mac sources s.cx.device_ip_mtu (some link) linkNew with
    | .created (fields := fields) .. => exact ⟨fields.owedUpLenEq, fields.owedLenEq, fields.receiveLimitEq⟩
  obtain ⟨_, configured⟩ := IpEffect.configured_to_run (ipMem R0 MB0) ip0 ipCfg cfgRun
  have fields : s.stack.ip.host.v4_len = 0#usize ∧ s.stack.ip.host.v6_len = 0#usize ∧
      s.stack.ip.host.address_limits.1 = 4#usize ∧ s.stack.ip.host.route_limits.1 = 8#usize ∧
      s.stack.ip.host.link_mtu6 = 0#u32 ∧
      s.stack.ip.host.icmp.len = 0#usize ∧ s.stack.ip.host.routes4_len = 0#usize ∧
      s.stack.ip.host.routes6_len = 0#usize ∧ s.stack.ip.host.six.len = 0#usize ∧
      s.stack.ip.host.six.gateway = 0#u128 ∧ s.stack.ip.host.six.router = 0#u128 ∧
      s.stack.ip.host.ident4_wake = 0#u64 ∧ s.stack.ip.host.want_wake = core.num.U64.MAX ∧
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
  obtain ⟨has4, has6, cap4, routeCap, mtu6, quietIcmp, r4, r6, sixLen, sixGw, sixRouter, identRetry, resolution, noPmtu6, reassembly⟩ := fields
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
    turn := made.turnFirst
    identRetry := identRetry
    reassembly := reassembly
    resolution := resolution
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
    config := cfgEq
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

/-- The configured routed loopback stack: the readbacks the first poll and the
next-hop selection use. -/
structure RoutedLoopbackReady (r0 r1 : routes.Route4) (s : Stack R0 MB0) : Prop where
  medium : s.link.medium = .Ip
  sources : s.sources = (bareIpLoopbackCidr.address, 0#u128)
  addresses : s.addresses.v4.val[0]? = some bareIpLoopbackCidr.address
  sizes : s.sizes = (1480#usize, 1460#usize)
  generation : ∃ raw : U64, s.config_gen = (raw ||| 1#u64) &&& ~~~9223372036854775808#u64
  noNotices : s.link.owed_up_len = 0#usize
  linkOwed : s.link.owed_len = 0#usize
  linkLater : s.last_now < s.link_due
  linkClock : Machines.callNow s.last_now ≤ s.link.now
  receiveLimit : s.link.receive_limit = core.num.Usize.MAX
  linkDue : Stack.sync_link_due s = ok s
  sixCurrent : s.ip.host.six.changes = s.generation
  turn : s.turn = .First
  clockBound : s.last_now ≤ facade.MAX_INSTANT_MS
  identRetry : s.ip.host.ident4_wake = 0#u64
  icmpEmpty : s.ip.host.icmp.len = 0#usize
  reassembly : s.ip.reasm.earliest = core.num.U64.MAX
  resolution : s.ip.host.want_wake = core.num.U64.MAX
  noPmtu4 : s.ip.host.has_pmtu4 = false
  noPmtu6 : s.ip.host.has_pmtu6 = false
  v4Len : s.ip.host.v4_len = 1#usize
  v4Head : s.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  v6Len : s.ip.host.v6_len = 0#usize
  config : s.ip.host.config = { initStackIpConfig 1500#usize true with gateway4 := routedDefault4 }
  payloadLimit : s.ip.host.payload_max.1 = 1480#u32
  routes4Len : s.ip.host.routes4_len = 2#usize
  routes4 : s.ip.host.routes4.val.take 2 = [r0, r1]
  routes6Len : s.ip.host.routes6_len = 0#usize
  noRedirect : s.ip.host.redirect4_set = false
  last4 : s.ip.host.last4 = (0#u32, none)
  last4Until : s.ip.host.last4_until = core.num.U64.MAX
  last6Until : s.ip.host.last6_until = core.num.U64.MAX

private theorem routed_loopback_stack_configure (r0 r1 : routes.Route4) (s : Stack R0 MB0)
    (fresh : RoutedFreshStack s) :
    ∃ next, Stack.configure s (routedLoopbackAddressing r0 r1).v4 (routedLoopbackAddressing r0 r1).n4
      (routedLoopbackAddressing r0 r1).v6 (routedLoopbackAddressing r0 r1).n6
      (routedLoopbackAddressing r0 r1).routing = ok (true, next) ∧
      RoutedLoopbackReady r0 r1 next := by
  have n4 : (routedLoopbackAddressing r0 r1).n4 = 1#usize := rfl
  have n6 : (routedLoopbackAddressing r0 r1).n6 = 0#usize := by
    unfold routedLoopbackAddressing bareIpLoopbackAddressing iface.Addressing.NONE; rfl
  have routing : (routedLoopbackAddressing r0 r1).routing = routedLoopbackRouting r0 r1 := rfl
  have hostReset : ({ s.ip.host with v4_len := 0#usize } : StackHost R0 MB0) = s.ip.host := by
    rw [← fresh.host4Empty]
  let broadcasts := Array.repeat 4#usize 0#u32
  obtain ⟨hostPlaces, linkPlaces, installed, hostHead, _⟩ :=
    bare_ip_loopback_install_address s.ip.host s.link broadcasts fresh.host4Empty
      (by rw [fresh.addressLimit]; decide) fresh.linkEmpty fresh.neighbours
  let h : StackHost R0 MB0 := { s.ip.host with v4 := hostPlaces, v4_len := 1#usize }
  let link : LinkLayerState.ArrayLink := { s.link with
    addresses := linkPlaces
    addresses_len := 1#usize
    arp_due := core.num.U64.MAX }
  have noBroadcastChange := set_ipv4_broadcasts_noop_on_fresh link fresh.noBroadcasts fresh.neighbours
    fresh.neighboursUsed rfl (initEmptySlice U32) rfl
  let hG : StackHost R0 MB0 := { h with config := { h.config with gateway4 := routedDefault4 } }
  obtain ⟨table4, count4, table6, count6, installRun, count4Val, count6Val, prefix4, _⟩ :=
    StackEffect.install_routes_readback hG (routedLoopbackRouting r0 r1)
  have count4Two : count4 = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [count4Val]
    change min 2 (min 8 s.ip.host.route_limits.1.val) = 2
    rw [fresh.routeLimit]
    rfl
  have count6Zero : count6 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [count6Val]
    rfl
  subst count4Two count6Zero
  let hR : StackHost R0 MB0 :=
    StackEffect.withRoutes6 (StackEffect.withRoutes4 hG table4 2#usize) table6 0#usize
  let ip : StackEffect.StackIp R0 MB0 := { s.ip with host := hR }
  obtain ⟨_, configuredIp, applyConfig⟩ := standard_ip_configured ip
    (by change s.ip.host.config.mtu = _; rw [fresh.config]; rfl) fresh.linkMtu6
  have configuredRun := IpEffect.configured_of_run _ _ _ applyConfig
  have ip6 : Ip.configure6 (ipMem R0 MB0) configuredIp s.last_now (initEmptySlice Cidr6)
      (routedLoopbackRouting r0 r1).gateway6 =
      ok { configuredIp with host := { configuredIp.host with six := { configuredIp.host.six with
        changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } } := by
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
  let beforeCopy : Stack R0 MB0 := { s with ip := ip6Out, link }
  have hostOut : beforeCopy.ip.host = { IpEffect.clearedHost hR (configuredIp.host.pmtu4) with
      payload_max := configuredIp.host.payload_max,
      six := { hR.six with changes := core.num.U64.wrapping_add hR.six.changes 1#u64 } } := by
    change ({ configuredIp.host with six := _ } : StackHost R0 MB0) = _
    rw [applyConfig.outEq]
    rfl
  have one : beforeCopy.ip.host.v4_len = 1#usize := by rw [hostOut]; rfl
  have sixEmpty : beforeCopy.ip.host.v6_len = 0#usize := by rw [hostOut]; exact fresh.host6Empty
  have head : beforeCopy.ip.host.v4.val[0]? = some bareIpLoopbackCidr := by rw [hostOut]; exact hostHead
  have payloadCall : payload_limits 1500#usize = ok (1480#u32, 1460#u32) := by
    obtain ⟨lim, run, read4, read6⟩ := Library.ok_of_spec
      (IpLayerHost.payload_limits_spec 1500#usize (by decide) (by decide))
    have val4 : lim.1 = 1480#u32 := UScalar.eq_of_val_eq read4
    have val6 : lim.2 = 1460#u32 := UScalar.eq_of_val_eq read6
    exact run.trans (congrArg ok (Prod.ext val4 val6))
  have payload4 : beforeCopy.ip.host.payload_max.1 = 1480#u32 := by
    have limit := applyConfig.payload4Call
    change payload_limits s.ip.host.config.mtu = _ at limit
    have mtu : s.ip.host.config.mtu = 1500#usize := by rw [fresh.config]; rfl
    rw [mtu, payloadCall] at limit
    have p4 := congrArg Prod.fst (Result.ok_injective limit).symm
    change configuredIp.host.payload_max.1 = _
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
  have same : next = { out with link_due := core.num.U64.MAX } := by
    simp [next, due, arpDue]
  have sync : Stack.sync_link_due out = ok next := by
    rw [StackEffect.sync_link_due_eq]
    dsimp only [next]
    split <;> rfl
  have hc0 : Stack.configure_loop0 s.link = ok
      (s.link.medium, s.link.receive_limit, s.link.device_mtu, s.link.address, s.link.addresses,
       s.link.addresses_len, s.link.ipv4_broadcasts, s.link.broadcasts_capacity, s.link.broadcasts_len,
       s.link.neighbours, s.link.neighbours_used, s.link.neighbour_hint, s.link.keep_ms,
       s.link.unreachable_ms, s.link.resolution_serial, s.link.nd, s.link.owed, s.link.owed_start,
       s.link.owed_len, s.link.owed_up, s.link.owed_up_start, s.link.owed_up_len,
       s.link.upward_notices, s.link.now, s.link.due, s.link.arp_due, s.link.deferred,
       s.link.last_deferral, s.link.prior_deferral) := by
    rw [StackEffect.configure_loop0_eq]; simp [fresh.linkEmpty]
  have hc3 : Stack.configure_loop3 (routedLoopbackAddressing r0 r1).v6
      s.last_now 0#usize link 0#usize = ok
      (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses,
       link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
       link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms,
       link.unreachable_ms, link.resolution_serial, link.nd.own, link.nd.own_len,
       link.nd.cache, link.nd.routers, link.nd.base_reachable_ms, link.nd.reachable_ms,
       link.nd.retrans_ms, link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
       link.nd.solicitations, link.nd.solicit_at, link.nd.random, link.nd.nonces,
       link.nd.generation, link.nd.router_told, link.nd.router_next, link.nd.dests,
       link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
       link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
       link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now,
       link.due, link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) := by
    rw [StackEffect.configure_loop3_eq]; simp [link, fresh.ndEmpty]
  have hc2 : Stack.configure_loop2 (routedLoopbackAddressing r0 r1).v6
      s.last_now 0#usize link 0#usize = ok link := by
    rw [StackEffect.configure_loop2_eq]
    simp
  obtain ⟨v4, addressPrefix, addressValid⟩ :=
    Library.bind_ok_inv (bare_ip_loopback_address_valid R0 MB0)
  have addresses4 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) (routedLoopbackAddressing r0 r1).v4
      { «end» := 1#usize } = ok v4 := addressPrefix
  refine ⟨next, ?_, ?_⟩
  · rw [StackEffect.configure_eq, n4, n6, routing]
    refine thenOk (count_within _ (by decide)) (thenOk (count_within _ (by decide)) ?_)
    refine thenOk addresses4 (thenOk (empty_prefix _) (thenOk addressValid ?_))
    simp only [↓reduceIte]
    refine thenOk hc0 ?_
    rw [hostReset]
    refine thenOk installed ?_
    refine thenOk (empty_prefix broadcasts) (thenOk noBroadcastChange (thenOk hc2 (thenOk hc3 ?_)))
    exact thenOk installRun (thenOk configuredRun
      (thenOk (empty_prefix _) (thenOk ip6 (thenOk copied (thenOk sync rfl)))))
  rw [same]
  have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
  have ipMtu : beforeCopy.ip.host.config.mtu = 1500#usize := by
    rw [hostOut]; change s.ip.host.config.mtu = _; rw [fresh.config]; rfl
  have enabled : ¬ 1500#u32 < fictionet_layer_link.nd.MIN_LINK_MTU := by
    unfold fictionet_layer_link.nd.MIN_LINK_MTU
    decide
  have deviceMtu : beforeCopy.link.device_mtu = 1500#u32 := fresh.deviceMtu
  exact {
    medium := by change out.link.medium = _; rw [copyLink]; exact fresh.medium
    sources := source4
    addresses := by change out.addresses.v4.val[0]? = _; rw [copiedAddresses]; rfl
    sizes := by
      change out.sizes = _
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
    generation := generation
    noNotices := by change out.link.owed_up_len = _; rw [copyLink]; exact fresh.noNotices
    linkOwed := by change out.link.owed_len = _; rw [copyLink]; exact fresh.linkOwed
    linkLater := upperClock
    linkClock := by change Machines.callNow out.last_now ≤ out.link.now; rw [copyLink, copyNow]; exact fresh.linkClock
    receiveLimit := by change out.link.receive_limit = _; rw [copyLink]; exact fresh.receiveLimit
    linkDue := by
      rw [StackEffect.sync_link_due_eq]
      simp [due, arpDue]
    sixCurrent := sixCurrent.symm
    turn := by change out.turn = _; rw [copyTurn]; exact fresh.turn
    clockBound := by change out.last_now ≤ _; rw [copyNow]; exact fresh.clockBound
    identRetry := by change out.ip.host.ident4_wake = _; rw [ipOut, hostOut]; exact fresh.identRetry
    icmpEmpty := by change out.ip.host.icmp.len = _; rw [ipOut, hostOut]; exact fresh.icmpEmpty
    reassembly := by
      change out.ip.reasm.earliest = _
      rw [copyIp]; change configuredIp.reasm.earliest = _
      rw [applyConfig.outEq]; exact fresh.reassembly
    resolution := by change out.ip.host.want_wake = _; rw [ipOut, hostOut]; exact fresh.resolution
    noPmtu4 := by change out.ip.host.has_pmtu4 = _; rw [ipOut, hostOut]; rfl
    noPmtu6 := by change out.ip.host.has_pmtu6 = _; rw [ipOut, hostOut]; exact fresh.noPmtu6
    v4Len := by change out.ip.host.v4_len = _; rw [ipOut]; exact one
    v4Head := by change out.ip.host.v4.val[0]? = _; rw [ipOut]; exact head
    v6Len := by change out.ip.host.v6_len = _; rw [ipOut]; exact sixEmpty
    config := by
      change out.ip.host.config = _; rw [ipOut, hostOut]
      change ({ s.ip.host.config with gateway4 := routedDefault4 } : Config) = _
      rw [fresh.config]
    payloadLimit := by change out.ip.host.payload_max.1 = _; rw [ipOut]; exact payload4
    routes4Len := by change out.ip.host.routes4_len = _; rw [ipOut, hostOut]; rfl
    routes4 := by
      change out.ip.host.routes4.val.take 2 = _; rw [ipOut, hostOut]
      change table4.val.take (2#usize : Usize).val = _
      rw [prefix4]
      rfl
    routes6Len := by change out.ip.host.routes6_len = _; rw [ipOut, hostOut]; rfl
    noRedirect := by change out.ip.host.redirect4_set = _; rw [ipOut, hostOut]; rfl
    last4 := by change out.ip.host.last4 = _; rw [ipOut, hostOut]; rfl
    last4Until := by change out.ip.host.last4_until = _; rw [ipOut, hostOut]; rfl
    last6Until := by change out.ip.host.last6_until = _; rw [ipOut, hostOut]; rfl }

/-- The bare-IP loopback's actual public constructor and configuration install
the loopback address, the default gateway and the two static rows in order. -/
theorem routed_loopback_interface_configure (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
      configured.cx.addressing = routedLoopbackAddressing r0 r1 ∧ configured.cx.device_ip_mtu = 1500#u32 ∧
      configured.now = stamp ∧ configured.changed = false ∧
      RoutedLoopbackReady r0 r1 configured.stack := by
  obtain ⟨s, make, mtu⟩ := bare_ip_loopback_interface sources ports stamp
  obtain ⟨stack, setup, ready⟩ :=
    routed_loopback_stack_configure r0 r1 s.stack (routed_loopback_fresh s sources ports stamp make mtu)
  refine ⟨s, { s with cx := { s.cx with addressing := routedLoopbackAddressing r0 r1 }, changed := false, stack },
    make, ?_, rfl, mtu,
    (iface_new_initial_facts bareIpLoopbackDevice none sources ports _ _ stamp s make).nowEq, rfl, ready⟩
  unfold iface.InterfaceOf.configure
  exact thenOk setup rfl

#print axioms routed_loopback_interface_configure

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

/-- The host configuration the routed configure installs. -/
def routedHopConfig : Config := { initStackIpConfig 1500#usize true with gateway4 := routedDefault4 }

theorem routed_not_direct (c : Config) (dst : U32) (which : dst = routedPeer4 ∨ dst = routedOffTable4) :
    direct4 (hostOf c [bareIpLoopbackCidr] [] [] [])
      (natBytes 4 bareIpLoopbackCidr.address.val) (natBytes 4 dst.val) = false := by
  rcases which with rfl | rfl <;>
  · unfold direct4 connected4 sameNet4 broadcastTo4 hostOf RfcFormIpReading.ipHostOf
    dsimp only [bareIpLoopbackCidr, routedPeer4, routedOffTable4]
    decide

theorem routed_static_hop (g : U32)
    (which : g = routedHopWide ∨ g = routedHopNarrow ∨ g = routedHopTwin) :
    hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none (some g) bareIpLoopbackCidr.address
      routedPeer4 0#u8 = some g := by
  unfold hop4WithStatic
  rw [routed_not_direct _ _ (Or.inl rfl)]
  rcases which with rfl | rfl | rfl <;> decide

theorem routed_default_hop :
    hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none none bareIpLoopbackCidr.address
      routedOffTable4 0#u8 = some routedDefault4 := by
  unfold hop4WithStatic
  rw [routed_not_direct _ _ (Or.inr rfl)]
  decide

theorem routed_row_matches (row : routes.Route4) (now : Nat) (early : now < 18446744073709551615)
    (which : row = routedRowWide ∨ row = routedRowNarrow ∨ row = routedRowTwin) :
    routeMatches4 now routedPeer4.bv (toSpecRoute4 row) := by
  rcases which with rfl | rfl | rfl <;>
  · refine ⟨early, ?_, ?_, ?_⟩
    · simp [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin]
    · simp only [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin, routedHopWide, routedHopNarrow,
        routedHopTwin]
      decide
    · simp only [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin, routedPrefix4, routedPeer4]
      decide

theorem routed_off_table (r0 r1 : routes.Route4) (now : Nat)
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin) :
    OrderedRoute4Match [r0, r1] routedOffTable4.bv now none := by
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  have which : r = routedRowWide ∨ r = routedRowNarrow ∨ r = routedRowTwin := by
    rcases member with rfl | rfl
    · exact which0
    · exact which1
  intro matched
  have masked := matched.2.2.2
  revert masked
  rcases which with rfl | rfl | rfl <;>
  · simp only [toSpecRoute4, routedRowWide, routedRowNarrow, routedRowTwin, routedPrefix4, routedOffTable4]
    decide

/-- `[/24 via .1, /25 via .2]`: the later, longer row wins. -/
theorem routed_overlap_order (now : Nat) (early : now < 18446744073709551615) :
    OrderedRoute4Match [routedRowWide, routedRowNarrow] routedPeer4.bv now (some routedHopNarrow) := by
  refine ⟨1, routedRowNarrow, ⟨by simp, rfl, routed_row_matches _ now early (Or.inr (Or.inl rfl)), ?_, ?_⟩, rfl⟩
  · intro j bound _
    match j with
    | 0 => simp [routedRowWide, routedRowNarrow]
    | 1 => simp [routedRowNarrow]
    | n + 2 => simp at bound
  · intro j bound _
    match j with
    | 0 => simp [routedRowWide, routedRowNarrow]

/-- `[/24 via .1, /24 via .3]`: equal prefixes, the earlier row wins. -/
theorem routed_tie_order (now : Nat) (early : now < 18446744073709551615) :
    OrderedRoute4Match [routedRowWide, routedRowTwin] routedPeer4.bv now (some routedHopWide) := by
  refine ⟨0, routedRowWide, ⟨by simp, rfl, routed_row_matches _ now early (Or.inl rfl), ?_, ?_⟩, rfl⟩
  · intro j bound _
    match j with
    | 0 => simp [routedRowWide]
    | 1 => simp [routedRowWide, routedRowTwin]
    | n + 2 => simp at bound
  · intro j bound
    omega

/-- `[/24 via .3, /24 via .1]`: the same tie reversed, the earlier row wins. -/
theorem routed_tie_reversed_order (now : Nat) (early : now < 18446744073709551615) :
    OrderedRoute4Match [routedRowTwin, routedRowWide] routedPeer4.bv now (some routedHopTwin) := by
  refine ⟨0, routedRowTwin, ⟨by simp, rfl, routed_row_matches _ now early (Or.inr (Or.inr rfl)), ?_, ?_⟩, rfl⟩
  · intro j bound _
    match j with
    | 0 => simp [routedRowTwin]
    | 1 => simp [routedRowWide, routedRowTwin]
    | n + 2 => simp at bound
  · intro j bound
    omega

end Hops

end StackGlue.Poll
