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
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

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

/-- The configured routed loopback stack: the readbacks the first poll and the
next-hop selection use. -/
structure RoutedLoopbackReady (r0 r1 : routes.Route4) (s : stackOn! lm R0 MB0) : Prop where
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
  linkDue : Stack.sync_link_due lm.mem s = ok s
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
structure RoutedRestackReady (s : stackOn! lm R0 MB0) : Prop where
  linkCount : s.link.addresses_len = 1#usize
  linkHead : s.link.addresses.val[0]? = some bareIpLoopbackCidr.address
  arpDue : s.link.arp_due = core.num.U64.MAX
  linkIdle : s.link.due = core.num.U64.MAX
  deviceMtu : s.link.device_mtu = 1500#u32
  noBroadcasts : s.link.broadcasts_len = 0#usize
  table : 0 < s.link.neighbours.val.length
  neighbours : s.link.neighbours.val = List.replicate s.link.neighbours.val.length fictionet_layer_link.NO_NEIGHBOUR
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
structure RoutedConfigureInput (s : stackOn! lm R0 MB0) (link0 : lm.State) : Prop where
  loop0 : Stack.configure_loop0 lm.mem bareIpLoopbackAddressing.v4 1#usize s.link 0#usize = ok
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
  table : 0 < link0.neighbours.val.length
  neighbours : link0.neighbours.val = List.replicate link0.neighbours.val.length fictionet_layer_link.NO_NEIGHBOUR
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


end StackGlue.Poll
