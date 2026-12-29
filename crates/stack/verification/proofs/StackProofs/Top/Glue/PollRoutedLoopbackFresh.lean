import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: the freshly built stack

The readbacks of the freshly built bare-IP loopback stack (MTU 1500, standard
arenas) that the routed configure uses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

/-- The readbacks of the freshly built bare-IP loopback stack that configure uses. -/
structure RoutedFreshStack (s : stackOn! lm R0 MB0) : Prop where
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
  table : 0 < s.link.neighbours.val.length
  neighbours : s.link.neighbours.val = List.replicate s.link.neighbours.val.length fictionet_layer_link.NO_NEIGHBOUR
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


end StackGlue.Poll
