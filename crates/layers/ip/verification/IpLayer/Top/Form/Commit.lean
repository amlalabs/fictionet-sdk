import IpLayer.Inv.Six
import IpLayer.Top.Form.AdmissionView

/-! One configuration of the IP host, as the RFC model sees it: what was asked for, what
became of the IPv6 addresses, and the Redirect in force before it. Whether the Redirect
stands is worked out from these; the event does not choose. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The route entry of the Redirect in force, and no other: a configuration forgets the
paths cached by the old default router. -/
def redirectRoutes (redirect : Option (U32 × U32 × U8 × U32)) : List RouteEntry :=
  (redirect.map fun (source, destination, tos, gateway) =>
    (⟨⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩,
      natBytes 4 gateway.val⟩ : RouteEntry)).toList

/-- A configuration the host accepted at the call's clock `now`, its own clock being
`stored`: the new routers, addresses and routes, the IPv6 table with the places IP has for
addresses, and the Redirect in force before. -/
structure IpCommit where
  gateway4 : U32
  gateway6 : U128
  addrs4 : List Cidr4
  addrs6 : Addresses6
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  six : Whole.Six
  room : Nat
  learned : Option (U32 × U32 × U8 × U32)
  now : U64
  stored : U64

/-- The later of the two clocks: the one owed messages are checked at. -/
def IpCommit.clock (change : IpCommit) : U64 :=
  core.cmp.impls.OrdU64.max change.now change.stored

/-- The host's reading after the change, with `redirect` in force. `base` gives the
settings no configuration changes, `any_ip` among them. -/
def IpCommit.view (change : IpCommit) (base : Config)
    (redirect : Option (U32 × U32 × U8 × U32)) : IpAdmissionView where
  config := { base with gateway4 := change.gateway4, gateway6 := change.gateway6 }
  addresses4 := change.addrs4
  addresses6 := change.addrs6
  routes4 := change.routes4
  routes6 := change.routes6
  redirect4 := redirect
  stored := change.stored

/-- The IPv4 router, addresses and routes of the host before the change. -/
structure IpRouting4 where
  gateway4 : U32
  addrs4 : List Cidr4
  routes4 : List routes.Route4

/-- The first hop at `now` of a path, with no Redirect in force. `stored` is the host's own
clock, by which `any_ip` asks whether the host takes the source in. -/
def IpRouting4.hop (routing : IpRouting4) (base : Config) (now stored : U64)
    (source destination : U32) (tos : U8) : Option U32 :=
  let view : IpAdmissionView :=
    { config := { base with gateway4 := routing.gateway4 }, addresses4 := routing.addrs4
      addresses6 := ⟨[], []⟩, routes4 := routing.routes4, routes6 := [], redirect4 := none, stored }
  view.nextHop4 now source destination tos

/-- The address lies on the network of one of `addrs4`. -/
def onNetwork4 (addrs4 : List Cidr4) (address : U32) : Bool :=
  addrs4.any fun cidr => decide
    ((cidr.address.bv &&& maskOf cidr.«prefix».val) = (address.bv &&& maskOf cidr.«prefix».val))

/-- Whether a path is on the link after the change: from an address the host only takes in,
to that address or a network of the host; else by the host's addresses (RFC 1122 3.3.1.1). -/
def IpCommit.direct (change : IpCommit) (base : Config) (source destination : U32) : Bool :=
  ((change.view base none).takes4 source && takenDirect4 change.addrs4 source destination) ||
    direct4 (hostOf (change.view base none).config change.addrs4 ⟨[], []⟩ [] [])
      (natBytes 4 source.val) (natBytes 4 destination.val)

/-- A Redirect stands after the change when the host still sends from its source, its
gateway lies on a network of the new addresses and is no broadcast address and no address the
host sends from, and its path is off the link and has, without it, the same first hop as
before, a router (RFC 1122 3.2.2.2: a Redirect counts from "the current first-hop gateway for
the specified destination"). -/
def IpCommit.stands (change : IpCommit) (base : Config) (before : IpRouting4)
    (redirect : U32 × U32 × U8 × U32) : Bool :=
  (change.view base none).sends4 redirect.1 &&
    onNetwork4 change.addrs4 redirect.2.2.2 && !bcastHop4 change.addrs4 redirect.2.2.2 &&
    !(change.view base none).sends4 redirect.2.2.2 &&
    !change.direct base redirect.1 redirect.2.1 &&
    (before.hop base change.now change.stored redirect.1 redirect.2.1 redirect.2.2.1).isSome &&
    decide (before.hop base change.now change.stored redirect.1 redirect.2.1 redirect.2.2.1 =
      (⟨change.gateway4, change.addrs4, change.routes4⟩ : IpRouting4).hop base change.now
        change.stored redirect.1 redirect.2.1 redirect.2.2.1)

/-- The Redirect in force after the change: the one before if it stands, and none else. -/
def IpCommit.redirect (change : IpCommit) (base : Config) (before : IpRouting4) :
    Option (U32 × U32 × U8 × U32) :=
  change.learned.filter (change.stands base before)

/-- What the RFC model holds of an IPv6 address: whether unique and whether deprecated, by
its first entry, and neither when it has none. -/
def sixFlags (six : Whole.Six) (address : List UInt8) : Bool × Bool :=
  ((six.configured.find? fun entry => decide (entry.cidr.1 = address)).map fun entry =>
    (entry.assigned, entry.deprecated)).getD (false, false)

/-- The change fits the state `q` before it: the IPv6 addresses keep what the link reported,
the router the link named stays, IP holds the addresses reported unique as far as it has
places, the host's clock is the state's, and `learned` is the Redirect in force. A path with
another first hop than the default router can only be that Redirect's. -/
structure IpCommit.Fits (change : IpCommit) (gateway4 : U32) (q : Whole.State) : Prop where
  held : change.six.held = change.addrs6.held.map cidr6Of
  networks : change.six.configured.map (·.cidr) = change.addrs6.configured.map cidr6Of
  held_assigned : change.six.held = change.six.assigned.take change.room
  flags : ∀ entry ∈ change.six.configured,
    (entry.assigned, entry.deprecated) = sixFlags q.six entry.cidr.1
  router : change.six.router = q.six.router
  default : change.six.defaultRouter = routerOf change.gateway6
  clock : change.stored.val = q.aged
  inForce : ∀ rs rd rt rg, change.learned = some (rs, rd, rt, rg) →
    q.paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val⟩
  named : ∀ entry ∈ q.paths.routes, entry.key.ipv6 = false →
    entry ∈ redirectRoutes change.learned ∨ entry.gateway = natBytes 4 gateway4.val

/-- The RFC state after the change. The learned path MTUs of both families are not touched. -/
def IpCommit.state (change : IpCommit) (base : Config) (before : IpRouting4) (q : Whole.State) :
    Whole.State :=
  { q with
    paths := { q.paths with routes := redirectRoutes (change.redirect base before) }
    owed := q.owed.filterMap
      ((change.view base (change.redirect base before)).recheckBoth change.clock)
    six := change.six
    gateway4 := RfcFormIpReading.ipGateway4 change.gateway4 }

end IpLayerTop
