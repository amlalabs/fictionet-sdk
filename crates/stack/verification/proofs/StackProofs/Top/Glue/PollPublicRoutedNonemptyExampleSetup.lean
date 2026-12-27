import LinkLayer.Top.HasIpv4Broadcasts
import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Effect.Stack.InstallRoutes
import StackProofs.Top.Glue.PollRoutedLoopbackFresh
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback fixture: builder and configure with static routes

The bare-IP loopback interface (`192.0.2.1/32`, MTU 1500, standard arenas)
configured through the actual `InterfaceOf.configure` with two native IPv4
static route rows and a default gateway `203.0.113.254`. The rows used by the
examples all cover the peer `198.51.100.7`: `198.51.100.0/24` via
`203.0.113.1`, `198.51.100.0/25` via `203.0.113.2` and `198.51.100.0/24` via
`203.0.113.3`. The configure readback holds for any two rows: the native
`install_routes` installs them in order without inspecting them.
`PollRoutedLoopbackHops` evaluates the ordered route match and the next-hop
selection rule on the example rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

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
def routedLoopbackRouting (r0 r1 : routes.Route4) : fictionet_layer_ip.given.Routing where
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
  have maximum : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT ADDRESSES
    obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run, ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using value)
  unfold address_count
  simp only [maximum, Std.bind_ok, small, ↓reduceIte]

/-- The configured routed loopback stack: the readbacks the first poll and the
next-hop selection use. -/
structure RoutedLoopbackReady (r0 r1 : routes.Route4) (s : Stack R0 MB0) : Prop where
  medium : s.link.medium = .Ip
  sources : s.sources = (bareIpLoopbackCidr.address, 0#u128)
  addresses : s.addresses.v4.val[0]? = some bareIpLoopbackCidr.address
  sizes : s.sizes = (1480#usize, 1460#usize)
  generation : StackConfigGenMarked s.config_gen
  noNotices : s.link.owed_up_len = 0#usize
  linkOwed : s.link.owed_len = 0#usize
  linkLater : s.last_now < s.link_due
  linkClock : Machines.callNow s.last_now ≤ s.link.now
  /-- The IP clock is not ahead of the stack's clock. -/
  ipClock : s.ip.host.now.val ≤ (Machines.callNow s.last_now).val
  receiveLimit : s.link.receive_limit = core.num.Usize.MAX
  linkDue : Stack.sync_link_due s = ok s
  sixCurrent : s.ip.host.six.changes = s.generation
  turn : s.turn = .First
  lookups : s.lookups = .Last
  clockBound : s.last_now ≤ facade.MAX_INSTANT_MS
  icmpEmpty : s.ip.host.icmp.len = 0#usize
  reassembly : s.ip.reasm.earliest = core.num.U64.MAX
  resolution : s.ip.host.want_wake = core.num.U64.MAX
  noPmtu4 : s.ip.host.has_pmtu4 = false
  noPmtu6 : s.ip.host.has_pmtu6 = false
  v4Len : s.ip.host.v4_len = 1#usize
  v4Head : s.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  v6Len : s.ip.host.v6_len = 0#usize
  config : s.ip.host.config = { initStackIpConfig 1500#usize true s.ip.host.config.ipv4_id_key with gateway4 := routedDefault4 }
  payloadLimit : s.ip.host.payload_max.1 = 1480#u32
  routes4Len : s.ip.host.routes4_len = 2#usize
  routes4 : s.ip.host.routes4.val.take 2 = [r0, r1]
  routes6Len : s.ip.host.routes6_len = 0#usize
  noRedirect : s.ip.host.redirect4_set = false
  last4 : s.ip.host.last4 = (0#u32, none)
  last4Until : s.ip.host.last4_until = core.num.U64.MAX
  last6Until : s.ip.host.last6_until = core.num.U64.MAX

/-- The link and host readbacks of the configured routed stack that a second
`Stack.configure` reads: the one link address, the idle ARP and link clocks,
the empty neighbour, broadcast and IPv6 tables, and the host's limits. -/
structure RoutedRestackReady (s : Stack R0 MB0) : Prop where
  linkCount : s.link.addresses_len = 1#usize
  linkHead : s.link.addresses.val[0]? = some bareIpLoopbackCidr.address
  arpDue : s.link.arp_due = core.num.U64.MAX
  linkIdle : s.link.due = core.num.U64.MAX
  deviceMtu : s.link.device_mtu = 1500#u32
  noBroadcasts : s.link.broadcasts_len = 0#usize
  neighbours : s.link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR
  neighboursUsed : s.link.neighbours_used = 0#usize
  ndEmpty : s.link.nd.own_len = 0#usize
  addressLimit : s.ip.host.address_limits.1 = 4#usize
  routeLimit : s.ip.host.route_limits.1 = 8#usize
  linkMtu6 : s.ip.host.link_mtu6 = 0#u32
  sixEmpty : s.ip.host.six.len = 0#usize
  sixGateway : s.ip.host.six.gateway = 0#u128
  sixRouter : s.ip.host.six.router = 0#u128
  addresses4 : s.addresses.v4.val = [bareIpLoopbackCidr.address, 0#u32, 0#u32, 0#u32]
  addresses6 : s.addresses.v6.val = [0#u128, 0#u128, 0#u128, 0#u128]
  anyIp : s.addresses.any_ip = s.ip.host.config.any_ip
  payload : s.ip.host.payload_max = (1480#u32, 1460#u32)

/-- The stack and link-after-withdrawal readbacks one routed `Stack.configure`
uses: `configure_loop0` has withdrawn the link IPv4 addresses left out and left the
link `link0`; the host's other tables are empty or at their limits. -/
structure RoutedConfigureInput (s : Stack R0 MB0) (link0 : LinkLayerState.ArrayLink) : Prop where
  loop0 : Stack.configure_loop0 bareIpLoopbackAddressing.v4 1#usize s.link 0#usize = ok
      (link0.medium, link0.receive_limit, link0.device_mtu, link0.address, link0.addresses,
       link0.addresses_len, link0.ipv4_broadcasts, link0.broadcasts_capacity, link0.broadcasts_len,
       link0.neighbours, link0.neighbours_used, link0.neighbour_hint, link0.keep_ms,
       link0.unreachable_ms, link0.nd, link0.owed, link0.owed_start,
       link0.owed_len, link0.owed_up, link0.owed_up_start, link0.owed_up_len,
       link0.upward_notices, link0.now, link0.due, link0.arp_due, link0.deferred,
       link0.last_deferral, link0.prior_deferral)
  medium : link0.medium = .Ip
  deviceMtu : link0.device_mtu = 1500#u32
  noNotices : link0.owed_up_len = 0#usize
  linkOwed : link0.owed_len = 0#usize
  receiveLimit : link0.receive_limit = core.num.Usize.MAX
  linkClock : Machines.callNow s.last_now ≤ link0.now
  ipClock : s.ip.host.now.val ≤ (Machines.callNow s.last_now).val
  idleLink : link0.due = core.num.U64.MAX
  linkFits : LoopbackAddressFits link0
  noBroadcasts : link0.broadcasts_len = 0#usize
  neighbours : link0.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR
  neighboursUsed : link0.neighbours_used = 0#usize
  ndEmpty : link0.nd.own_len = 0#usize
  turn : s.turn = .First
  lookups : s.lookups = .Last
  reassembly : s.ip.reasm.earliest = core.num.U64.MAX
  resolution : s.ip.host.want_wake = core.num.U64.MAX
  noPmtu4 : s.ip.host.has_pmtu4 = false
  noRedirect : s.ip.host.redirect4_set = false
  noPmtu6 : s.ip.host.has_pmtu6 = false
  clockBound : s.last_now ≤ facade.MAX_INSTANT_MS
  host6Empty : s.ip.host.v6_len = 0#usize
  addressLimit : s.ip.host.address_limits.1 = 4#usize
  routeLimit : s.ip.host.route_limits.1 = 8#usize
  config : ({ s.ip.host.config with gateway4 := routedDefault4 } : Config) =
    { initStackIpConfig 1500#usize true s.ip.host.config.ipv4_id_key with gateway4 := routedDefault4 }
  linkMtu6 : s.ip.host.link_mtu6 = 0#u32
  icmpEmpty : s.ip.host.icmp.len = 0#usize
  sixEmpty : s.ip.host.six.len = 0#usize
  sixGateway : s.ip.host.six.gateway = 0#u128
  sixRouter : s.ip.host.six.router = 0#u128

/-- One routed `Stack.configure` from any stack whose link `configure_loop0`
leaves with no other address: the configured readbacks, the readbacks a further configure reads,
and the parts it leaves: the link apart from its IPv4 addresses and ARP
deadline, the clock, the reassembly state and the IP clock. -/
theorem routed_loopback_stack_configure_from (r0 r1 : routes.Route4) (s : Stack R0 MB0)
    (link0 : LinkLayerState.ArrayLink) (input : RoutedConfigureInput s link0) :
    ∃ next linkPlaces, Stack.configure s (routedLoopbackAddressing r0 r1).v4 (routedLoopbackAddressing r0 r1).n4
      (routedLoopbackAddressing r0 r1).v6 (routedLoopbackAddressing r0 r1).n6
      (routedLoopbackAddressing r0 r1).routing = ok (true, next) ∧
      RoutedLoopbackReady r0 r1 next ∧ RoutedRestackReady next ∧
      next.link = { link0 with addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX } ∧
      next.last_now = s.last_now ∧ next.ip.reasm = s.ip.reasm ∧ next.ip.host.now = (clocked s).ip.host.now ∧
      next.ip.host.payload_max = (1480#u32, 1460#u32) ∧
      next.ip.host.six.changes = core.num.U64.wrapping_add s.ip.host.six.changes 1#u64 ∧
      next.ip.host.config.ipv4_id_key = s.ip.host.config.ipv4_id_key := by
  have mtuIn : s.ip.host.config.mtu = 1500#usize := congrArg (fun c : Config => c.mtu) input.config
  have gateway6In : s.ip.host.config.gateway6 = 0#u128 :=
    congrArg (fun c : Config => c.gateway6) input.config
  have n4 : (routedLoopbackAddressing r0 r1).n4 = 1#usize := rfl
  have n6 : (routedLoopbackAddressing r0 r1).n6 = 0#usize := by
    unfold routedLoopbackAddressing bareIpLoopbackAddressing iface.Addressing.NONE; rfl
  have routing : (routedLoopbackAddressing r0 r1).routing = routedLoopbackRouting r0 r1 := rfl
  let broadcasts := Array.repeat 4#usize 0#u32
  obtain ⟨kept, hostPlaces, linkPlaces, keeps, installed, hostHead, linkHead⟩ :=
    bare_ip_loopback_install_address { (clocked s).ip.host with v4_len := 0#usize } link0 broadcasts rfl
      (by change 0#usize < s.ip.host.address_limits.1; rw [input.addressLimit]; decide)
      input.linkFits input.neighbours
  let h : StackHost R0 MB0 := { (clocked s).ip.host with
    v4 := hostPlaces, v4_len := 1#usize, last4 := (0#u32, none), last4_until := core.num.U64.MAX }
  let link : LinkLayerState.ArrayLink := { link0 with
    addresses := linkPlaces
    addresses_len := 1#usize
    arp_due := core.num.U64.MAX }
  let hG : StackHost R0 MB0 := { h with config := { h.config with gateway4 := routedDefault4 } }
  obtain ⟨tick, table4, count4, table6, count6, installRun, time, count4Val, count6Val, prefix4, _⟩ :=
    StackEffect.install_routes_readback h s.last_now (routedLoopbackRouting r0 r1)
  have reached : tick = h.now := by
    have stored : h.now.val = _ := clocked_now s
    apply UScalar.eq_of_val_eq
    rw [time]
    split_ifs <;> omega
  subst reached
  have count4Two : count4 = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [count4Val]
    change min 2 (min 8 s.ip.host.route_limits.1.val) = 2
    rw [input.routeLimit]
    rfl
  have count6Zero : count6 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [count6Val]
    rfl
  subst count4Two count6Zero
  let hR : StackHost R0 MB0 :=
    StackEffect.withRoutes6 (StackEffect.withRoutes4 hG table4 2#usize) table6 0#usize
  let hI : StackHost R0 MB0 :=
    StackEffect.withRoutes6 (StackEffect.withRoutes4 h table4 2#usize) table6 0#usize
  let ip : StackEffect.StackIp R0 MB0 := { (clocked s).ip with host := hI }
  obtain ⟨cw, configuredIp0, applyConfig⟩ := fresh_ip_configured ip (mtu := 1500#usize) (by decide)
    mtuIn input.linkMtu6
  have configuredRun := IpEffect.configured_of_run _ _ _ applyConfig
  let configuredIp : StackEffect.StackIp R0 MB0 :=
    { configuredIp0 with host := gatewayWritten configuredIp0.host routedDefault4 }
  have configEq : configuredIp =
      { ip with
        host := { IpEffect.clearedHost hR with payload_max := (cw.p4, cw.p6) }
        deferred_at := core.num.U64.MAX
        retry := none } := by
    change ({ configuredIp0 with host := gatewayWritten configuredIp0.host routedDefault4 } :
      StackEffect.StackIp R0 MB0) = _
    rw [applyConfig.outEq]
    rfl
  have gatewayRun : Ip.set_gateway4 (ipMem R0 MB0) configuredIp0 s.last_now
      (routedLoopbackRouting r0 r1).gateway4 none = ok configuredIp := by
    unfold Ip.set_gateway4
    refine Library.bind_eq_ok.mpr ⟨(none, configuredIp0.host),
      take_redirect4_unset configuredIp0 _ (by rw [applyConfig.outEq]; rfl), ?_⟩
    refine Library.bind_eq_ok.mpr ⟨none, rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨gatewayWritten configuredIp0.host routedDefault4, rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨gatewayWritten configuredIp0.host routedDefault4,
      revalidate_empty_owed configuredIp _ .V4
        (by change configuredIp0.host.icmp.len = _; rw [applyConfig.outEq]; exact input.icmpEmpty), ?_⟩
    rfl
  have ip6 : Ip.configure6 (ipMem R0 MB0) configuredIp s.last_now (initEmptySlice Cidr6)
      (routedLoopbackRouting r0 r1).gateway6 =
      ok { configuredIp with host := { configuredIp.host with six := { configuredIp.host.six with
        changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } } := by
    apply ip_configure6_empty_on_empty
    · rw [configEq]; exact input.host6Empty
    · rw [configEq]; exact input.icmpEmpty
    · rw [configEq]; exact gateway6In
    · rw [configEq]; rfl
    · rw [configEq]; rfl
    · rw [configEq]; exact input.sixEmpty
    · rw [configEq]; exact input.sixGateway
    · rw [configEq]; exact input.sixRouter
  let ip6Out : StackEffect.StackIp R0 MB0 := { configuredIp with host := { configuredIp.host with six :=
    { configuredIp.host.six with changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } }
  let beforeCopy : Stack R0 MB0 := { s with ip := ip6Out, link }
  have hostOut : beforeCopy.ip.host = { IpEffect.clearedHost hR with
      payload_max := configuredIp.host.payload_max,
      six := { hR.six with changes := core.num.U64.wrapping_add hR.six.changes 1#u64 } } := by
    change ({ configuredIp.host with six := _ } : StackHost R0 MB0) = _
    rw [configEq]
    rfl
  have one : beforeCopy.ip.host.v4_len = 1#usize := by rw [hostOut]; rfl
  have sixEmpty : beforeCopy.ip.host.v6_len = 0#usize := by rw [hostOut]; exact input.host6Empty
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
    have mtu : s.ip.host.config.mtu = 1500#usize := mtuIn
    rw [mtu, payloadCall] at limit
    have p4 := congrArg Prod.fst (Result.ok_injective limit).symm
    change configuredIp.host.payload_max.1 = _
    rw [configEq]
    exact p4
  obtain ⟨out, copied, source4, copiedAddresses, copiedAddresses6, copiedAny, copyIp, copyLink, copyTurn, copyNow, copiedSizes,
    sixCurrent, generation⟩ :=
    bare_ip_loopback_copy_address beforeCopy one sixEmpty head
  let next := if out.link.due < out.link.arp_due then { out with link_due := out.link.due }
    else { out with link_due := out.link.arp_due }
  have upperClock : out.last_now < core.num.U64.MAX := by
    rw [copyNow]
    exact lt_of_le_of_lt input.clockBound (by unfold facade.MAX_INSTANT_MS core.num.U64.MAX; decide)
  have due : out.link.due = core.num.U64.MAX := by rw [copyLink]; exact input.idleLink
  have arpDue : out.link.arp_due = core.num.U64.MAX := by rw [copyLink]
  have same : next = { out with link_due := core.num.U64.MAX } := by
    simp [next, due, arpDue]
  have sync : Stack.sync_link_due out = ok next := by
    rw [StackEffect.sync_link_due_eq]
    dsimp only [next]
    split <;> rfl
  have hc2 : Stack.configure_loop2 (routedLoopbackAddressing r0 r1).v6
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
    rw [StackEffect.configure_loop2_eq]; simp [link, input.ndEmpty]
  have hc3 : Stack.configure_loop3 (routedLoopbackAddressing r0 r1).v6
      s.last_now 0#usize link 0#usize = ok link := by
    rw [StackEffect.configure_loop3_eq]
    simp
  obtain ⟨v4, addressPrefix, addressValid⟩ :=
    Library.bind_ok_inv (bare_ip_loopback_address_valid R0 MB0)
  have addresses4 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) (routedLoopbackAddressing r0 r1).v4
      { «end» := 1#usize } = ok v4 := addressPrefix
  have frameLink : next.link = link := by rw [same]; change out.link = _; rw [copyLink]
  have frameNow : next.last_now = s.last_now := by rw [same]; change out.last_now = _; rw [copyNow]
  have frameReasm : next.ip.reasm = s.ip.reasm := by
    rw [same]; change out.ip.reasm = _
    rw [copyIp]; change configuredIp.reasm = _
    rw [configEq]
  have frameIpNow : next.ip.host.now = (clocked s).ip.host.now := by
    rw [same]; change out.ip.host.now = _
    have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
    rw [ipOut, hostOut]; rfl
  have framePayload : next.ip.host.payload_max = (1480#u32, 1460#u32) := by
    rw [same]; change out.ip.host.payload_max = _
    have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
    rw [ipOut]
    have limit := applyConfig.payload4Call
    change payload_limits s.ip.host.config.mtu = _ at limit
    rw [mtuIn, payloadCall] at limit
    have p4 : cw.p4 = 1480#u32 := (congrArg Prod.fst (Result.ok_injective limit)).symm
    have m6 := applyConfig.mtu6Call
    unfold Host.mtu6 at m6
    have zero : (IpEffect.clearedHost ip.host).link_mtu6 = 0#u32 := input.linkMtu6
    rw [ite_eq_left_of_eq_true _ _ (eq_true zero)] at m6
    have m6v : cw.mtu6 = 1500#usize := (Result.ok_injective m6).symm.trans mtuIn
    have l6 := applyConfig.payload6Call
    rw [m6v, payloadCall] at l6
    have p6 : cw.p6 = 1460#u32 := (congrArg Prod.snd (Result.ok_injective l6)).symm
    change configuredIp.host.payload_max = _
    rw [configEq]
    change (cw.p4, cw.p6) = _
    rw [p4, p6]
  have frameChanges : next.ip.host.six.changes = core.num.U64.wrapping_add s.ip.host.six.changes 1#u64 := by
    rw [same]; change out.ip.host.six.changes = _
    have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
    rw [ipOut, hostOut]; rfl
  have frameKey : next.ip.host.config.ipv4_id_key = s.ip.host.config.ipv4_id_key := by
    rw [same]; change out.ip.host.config.ipv4_id_key = _
    have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
    rw [ipOut, hostOut]; rfl
  have restack : RoutedRestackReady next := by
    rw [same]
    have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
    exact {
      linkCount := by change out.link.addresses_len = _; rw [copyLink]
      linkHead := by change out.link.addresses.val[0]? = _; rw [copyLink]; exact linkHead
      arpDue := by change out.link.arp_due = _; rw [copyLink]
      linkIdle := due
      deviceMtu := by change out.link.device_mtu = _; rw [copyLink]; exact input.deviceMtu
      noBroadcasts := by change out.link.broadcasts_len = _; rw [copyLink]; exact input.noBroadcasts
      neighbours := by change out.link.neighbours.val = _; rw [copyLink]; exact input.neighbours
      neighboursUsed := by change out.link.neighbours_used = _; rw [copyLink]; exact input.neighboursUsed
      ndEmpty := by change out.link.nd.own_len = _; rw [copyLink]; exact input.ndEmpty
      addressLimit := by change out.ip.host.address_limits.1 = _; rw [ipOut, hostOut]; exact input.addressLimit
      routeLimit := by change out.ip.host.route_limits.1 = _; rw [ipOut, hostOut]; exact input.routeLimit
      linkMtu6 := by change out.ip.host.link_mtu6 = _; rw [ipOut, hostOut]; exact input.linkMtu6
      sixEmpty := by change out.ip.host.six.len = _; rw [ipOut, hostOut]; exact input.sixEmpty
      sixGateway := by change out.ip.host.six.gateway = _; rw [ipOut, hostOut]; exact input.sixGateway
      sixRouter := by change out.ip.host.six.router = _; rw [ipOut, hostOut]; exact input.sixRouter
      addresses4 := copiedAddresses
      addresses6 := copiedAddresses6
      anyIp := by change out.addresses.any_ip = out.ip.host.config.any_ip; rw [copiedAny, copyIp]
      payload := by rw [← same]; exact framePayload }
  refine ⟨next, linkPlaces, ?_, ?_, restack, frameLink, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges, frameKey⟩
  · rw [fictionet_stack.Stack.configure, n4, n6, routing]
    refine thenOk (count_within _ (by decide)) (thenOk (count_within _ (by decide)) ?_)
    refine thenOk addresses4 (thenOk (empty_prefix _) (thenOk addressValid ?_))
    simp only [↓reduceIte]
    refine thenOk (IpLayerHost.set_now_route_cache_eq _ _ _) ?_
    refine thenOk (take_redirect4_unset (clocked s).ip s.last_now input.noRedirect) ?_
    refine thenOk input.loop0 ?_
    refine thenOk keeps (thenOk installed ?_)
    refine thenOk (empty_prefix broadcasts) (thenOk (LinkLayerTop.has_no_ipv4_broadcasts link input.noBroadcasts _ rfl)
      (thenOk (a := link) rfl (thenOk hc2 (thenOk hc3 ?_))))
    exact thenOk installRun (thenOk configuredRun
      (thenOk gatewayRun
      (thenOk (empty_prefix _) (thenOk ip6 (thenOk copied (thenOk sync rfl))))))
  rw [same]
  have ipOut : out.ip.host = beforeCopy.ip.host := by rw [copyIp]
  have ipMtu : beforeCopy.ip.host.config.mtu = 1500#usize := by
    rw [hostOut]; exact mtuIn
  have enabled : ¬ 1500#u32 < fictionet_layer_link.nd.MIN_LINK_MTU := by
    unfold fictionet_layer_link.nd.MIN_LINK_MTU
    decide
  have deviceMtu : beforeCopy.link.device_mtu = 1500#u32 := input.deviceMtu
  exact {
    medium := by change out.link.medium = _; rw [copyLink]; exact input.medium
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
    noNotices := by change out.link.owed_up_len = _; rw [copyLink]; exact input.noNotices
    linkOwed := by change out.link.owed_len = _; rw [copyLink]; exact input.linkOwed
    linkLater := upperClock
    linkClock := by change Machines.callNow out.last_now ≤ out.link.now; rw [copyLink, copyNow]; exact input.linkClock
    ipClock := by
      change out.ip.host.now.val ≤ (Machines.callNow out.last_now).val
      have e : out.ip.host.now = (clocked s).ip.host.now := by rw [ipOut, hostOut]; rfl
      rw [e, copyNow, clocked_now]; exact max_le input.ipClock le_rfl
    receiveLimit := by change out.link.receive_limit = _; rw [copyLink]; exact input.receiveLimit
    linkDue := by
      rw [StackEffect.sync_link_due_eq]
      simp [due, arpDue]
    sixCurrent := sixCurrent.symm
    turn := by change out.turn = _; rw [copyTurn]; exact input.turn
    lookups := (StackEffect.copied_keeps_lookups copied).trans input.lookups
    clockBound := by change out.last_now ≤ _; rw [copyNow]; exact input.clockBound
    icmpEmpty := by change out.ip.host.icmp.len = _; rw [ipOut, hostOut]; exact input.icmpEmpty
    reassembly := by
      change out.ip.reasm.earliest = _
      rw [copyIp]; change configuredIp.reasm.earliest = _
      rw [configEq]; exact input.reassembly
    resolution := by change out.ip.host.want_wake = _; rw [ipOut, hostOut]; exact input.resolution
    noPmtu4 := by change out.ip.host.has_pmtu4 = _; rw [ipOut, hostOut]; exact input.noPmtu4
    noPmtu6 := by change out.ip.host.has_pmtu6 = _; rw [ipOut, hostOut]; exact input.noPmtu6
    v4Len := by change out.ip.host.v4_len = _; rw [ipOut]; exact one
    v4Head := by change out.ip.host.v4.val[0]? = _; rw [ipOut]; exact head
    v6Len := by change out.ip.host.v6_len = _; rw [ipOut]; exact sixEmpty
    config := by
      change out.ip.host.config = _; rw [ipOut, hostOut]
      exact input.config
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

private theorem routed_loopback_stack_configure (r0 r1 : routes.Route4) (s : Stack R0 MB0)
    (fresh : RoutedFreshStack s) :
    ∃ next, Stack.configure s (routedLoopbackAddressing r0 r1).v4 (routedLoopbackAddressing r0 r1).n4
      (routedLoopbackAddressing r0 r1).v6 (routedLoopbackAddressing r0 r1).n6
      (routedLoopbackAddressing r0 r1).routing = ok (true, next) ∧
      RoutedLoopbackReady r0 r1 next ∧ RoutedRestackReady next := by
  have loop0 : Stack.configure_loop0 bareIpLoopbackAddressing.v4 1#usize s.link 0#usize = ok
      (s.link.medium, s.link.receive_limit, s.link.device_mtu, s.link.address, s.link.addresses,
       s.link.addresses_len, s.link.ipv4_broadcasts, s.link.broadcasts_capacity, s.link.broadcasts_len,
       s.link.neighbours, s.link.neighbours_used, s.link.neighbour_hint, s.link.keep_ms,
       s.link.unreachable_ms, s.link.nd, s.link.owed, s.link.owed_start,
       s.link.owed_len, s.link.owed_up, s.link.owed_up_start, s.link.owed_up_len,
       s.link.upward_notices, s.link.now, s.link.due, s.link.arp_due, s.link.deferred,
       s.link.last_deferral, s.link.prior_deferral) := by
    rw [StackEffect.configure_loop0_eq]; simp [fresh.linkEmpty]
  have input : RoutedConfigureInput s s.link := {
    loop0 := loop0
    medium := fresh.medium
    deviceMtu := fresh.deviceMtu
    noNotices := fresh.noNotices
    linkOwed := fresh.linkOwed
    receiveLimit := fresh.receiveLimit
    linkClock := fresh.linkClock
    ipClock := by rw [fresh.ipNow]; exact Nat.zero_le _
    idleLink := fresh.idleLink
    linkFits := .inl fresh.linkEmpty
    noBroadcasts := fresh.noBroadcasts
    neighbours := fresh.neighbours
    neighboursUsed := fresh.neighboursUsed
    ndEmpty := fresh.ndEmpty
    turn := fresh.turn
    lookups := fresh.lookups
    reassembly := fresh.reassembly
    resolution := fresh.resolution
    noPmtu4 := fresh.noPmtu4
    noRedirect := fresh.noRedirect
    noPmtu6 := fresh.noPmtu6
    clockBound := fresh.clockBound
    host6Empty := fresh.host6Empty
    addressLimit := fresh.addressLimit
    routeLimit := fresh.routeLimit
    config := congrArg (fun c : Config => { c with gateway4 := routedDefault4 }) fresh.config
    linkMtu6 := fresh.linkMtu6
    icmpEmpty := fresh.icmpEmpty
    sixEmpty := fresh.sixEmpty
    sixGateway := fresh.sixGateway
    sixRouter := fresh.sixRouter }
  obtain ⟨next, _, run, ready, restack, _⟩ := routed_loopback_stack_configure_from r0 r1 s s.link input
  exact ⟨next, run, ready, restack⟩

/-- The bare-IP loopback's actual public constructor and configuration install
the loopback address, the default gateway and the two static rows in order. -/
theorem routed_loopback_interface_configure (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
      configured.cx.addressing = routedLoopbackAddressing r0 r1 ∧ configured.cx.device_ip_mtu = 1500#u32 ∧
      configured.now = stamp ∧ configured.changed = false ∧
      RoutedLoopbackReady r0 r1 configured.stack := by
  obtain ⟨s, make, mtu⟩ := bare_ip_loopback_interface sources ports ipv4Ids stamp
  obtain ⟨stack, setup, ready, _⟩ :=
    routed_loopback_stack_configure r0 r1 s.stack (routed_loopback_fresh s sources ports ipv4Ids stamp make mtu)
  refine ⟨s, { s with cx := { s.cx with addressing := routedLoopbackAddressing r0 r1 }, changed := false, stack },
    make, ?_, rfl, mtu,
    (iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ stamp s make).nowEq, rfl, ready⟩
  unfold iface.InterfaceOf.configure
  exact thenOk setup rfl

/-- The same constructor and configuration, with the readbacks a second
configure of the reached stack reads. -/
theorem routed_loopback_interface_configure_restack (r0 r1 : routes.Route4)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : time.Instant) :
    ∃ (fresh configured : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 bareIpLoopbackDevice none sources ports ipv4Ids ⟨[], none⟩ stamp =
        ok (some fresh, ⟨[], none⟩) ∧
      iface.InterfaceOf.configure fresh (routedLoopbackAddressing r0 r1) = ok (true, configured) ∧
      configured.cx.addressing = routedLoopbackAddressing r0 r1 ∧ configured.cx.device_ip_mtu = 1500#u32 ∧
      configured.now = stamp ∧ configured.changed = false ∧
      RoutedLoopbackReady r0 r1 configured.stack ∧ RoutedRestackReady configured.stack := by
  obtain ⟨s, make, mtu⟩ := bare_ip_loopback_interface sources ports ipv4Ids stamp
  obtain ⟨stack, setup, ready, restack⟩ :=
    routed_loopback_stack_configure r0 r1 s.stack (routed_loopback_fresh s sources ports ipv4Ids stamp make mtu)
  refine ⟨s, { s with cx := { s.cx with addressing := routedLoopbackAddressing r0 r1 }, changed := false, stack },
    make, ?_, rfl, mtu,
    (iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ stamp s make).nowEq, rfl, ready, restack⟩
  unfold iface.InterfaceOf.configure
  exact thenOk setup rfl

#print axioms routed_loopback_interface_configure_restack
#print axioms routed_loopback_interface_configure

end StackGlue.Poll
