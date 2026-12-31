import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Top.Form.Defaults
import IpLayer.Top.Form.SelectRoute

/-! What the IP host reads when it checks an owed message: its addresses, its
static routes, its settings, its learned Redirect and the clock it stores. The
functions below say, for a message of each family, whether it stays and to
which next hop it goes. They read the message only through its octets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The parts of the IP host an owed message is checked against. -/
structure IpAdmissionView where
  config : Config
  addresses4 : List Cidr4
  addresses6 : Addresses6
  routes4 : List routes.Route4
  routes6 : List routes.Route6
  /-- The places from which the default routes are tried: 0 when the routes were just set. -/
  default4 : Nat := 0
  default6 : Nat := 0
  redirect4 : Option (U32 × U32 × U8 × U32)
  /-- The router in whose place `redirect4` stands. -/
  router4 : U32
  stored : U64

/-- The routes in the order the host tries them. -/
abbrev IpAdmissionView.tried4 (view : IpAdmissionView) : List routes.Route4 :=
  triedOrder (·.prefix_len) view.default4 view.routes4
abbrev IpAdmissionView.tried6 (view : IpAdmissionView) : List routes.Route6 :=
  triedOrder (·.prefix_len) view.default6 view.routes6

/-- The host has the IPv4 address `address`. -/
def IpAdmissionView.holds4 (view : IpAdmissionView) (address : U32) : Bool :=
  view.addresses4.any fun cidr => decide (cidr.address = address)

/-- The host has the IPv6 address `address`. -/
def IpAdmissionView.holds6 (view : IpAdmissionView) (address : U128) : Bool :=
  view.addresses6.held.any fun cidr => decide (cidr.address = address)

/-- A unicast IPv4 source: not `0/8`, not `127/8`, below `224/4`, and not 169.254.255.255, the broadcast address of the Link-Local
prefix (RFC 3927 2.6.2). -/
def unicastSource4 (address : U32) : Bool :=
  address.val / 2 ^ 24 != 0 && address.val / 2 ^ 24 != 127 && decide (address.val / 2 ^ 28 < 14) &&
    address.val != 0xA9FEFFFF

/-- A unicast IPv6 source: not `::`, not `::1`, not multicast. -/
def unicastSource6 (address : U128) : Bool :=
  address.val != 0 && address.val != 1 && address.val / 2 ^ 120 != 255

/-- The host takes in the IPv4 address `address` under `any_ip`: the static route
selected for it at the stored clock names a held address. -/
def IpAdmissionView.takes4 (view : IpAdmissionView) (address : U32) : Bool :=
  view.config.any_ip && unicastSource4 address &&
    (selectRoute4 view.tried4 address view.stored).any view.holds4

/-- The host sends from the IPv4 address `source`: it holds it, or takes it in and
it is no broadcast address of the host's networks (RFC 1122 3.2.1.3 (d), (e)). -/
def IpAdmissionView.sends4 (view : IpAdmissionView) (source : U32) : Bool :=
  view.holds4 source || (view.takes4 source && !bcast4 view.addresses4 source)

/-- The host sends from the IPv6 address `source`: it holds it, or `any_ip` is
on, `source` is not a duplicate, and the static route selected for it at the
stored clock names a held address. -/
def IpAdmissionView.sends6 (view : IpAdmissionView) (source : U128) : Bool :=
  view.holds6 source ||
    (view.config.any_ip && unicastSource6 source &&
      !(view.addresses6.duplicates.any fun d => decide (d = source)) &&
      (selectRoute6 view.tried6 source view.stored).any view.holds6)

/-- The source, destination and TOS that the octets of an IPv4 datagram name. -/
def wireSource4 (bytes : List UInt8) : U32 := ⟨BitVec.ofNat 32 (v4Src bytes)⟩
def wireDestination4 (bytes : List UInt8) : U32 := ⟨BitVec.ofNat 32 (v4Dst bytes)⟩
def wireTos4 (bytes : List UInt8) : U8 := ⟨BitVec.ofNat 8 (v4Tos bytes)⟩
def wireSource6 (bytes : List UInt8) : U128 := ⟨BitVec.ofNat 128 (v6Src bytes)⟩
def wireDestination6 (bytes : List UInt8) : U128 := ⟨BitVec.ofNat 128 (v6Dst bytes)⟩

/-- The IPv4 source rule for an owed datagram: an IGMP message may go from the
unspecified address, any other datagram only from an address the host sends from. -/
def IpAdmissionView.admits4 (view : IpAdmissionView) (bytes : List UInt8) : Prop :=
  (wireSource4 bytes = 0#u32 ∧ v4Protocol bytes = 2) ∨ view.sends4 (wireSource4 bytes) = true

/-- The IPv6 source rule for an owed packet: a message to the MLDv2 routers may go
from the unspecified address, any other only from an address the host sends from. -/
def IpAdmissionView.admits6 (view : IpAdmissionView) (bytes : List UInt8) : Prop :=
  (wireSource6 bytes = 0#u128 ∧ wireDestination6 bytes = mld.ALL_MLDV2_ROUTERS) ∨
    view.sends6 (wireSource6 bytes) = true

instance (view : IpAdmissionView) (bytes : List UInt8) : Decidable (view.admits4 bytes) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (view : IpAdmissionView) (bytes : List UInt8) : Decidable (view.admits6 bytes) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The IPv4 next hop at `clock`. From an address the host only takes in, that
address itself and every network of the host are on-link; all else is routed as
from an address the host holds. The Redirect counts only while the routes give the
router in whose place it stands. -/
def IpAdmissionView.nextHop4 (view : IpAdmissionView) (clock : U64)
    (source destination : U32) (tos : U8) : Option U32 :=
  if view.takes4 source && takenDirect4 view.addresses4 source destination then some destination
  else
    let hop := fun redirect => hop4WithStatic view.config view.addresses4 redirect
      (selectRoute4 view.tried4 destination clock) source destination tos
    if hop none = some view.router4 then hop view.redirect4 else hop none

/-- The next hop at `clock` of an IPv4 datagram with these octets. -/
def IpAdmissionView.hop4 (view : IpAdmissionView) (clock : U64) (bytes : List UInt8) : Option U32 :=
  view.nextHop4 clock (wireSource4 bytes) (wireDestination4 bytes) (wireTos4 bytes)

/-- The IPv6 next hop at `clock`. -/
def IpAdmissionView.nextHop6 (view : IpAdmissionView) (clock : U64) (destination : U128) : Option U128 :=
  hop6Of ((selectRoute6 view.tried6 destination clock).getD view.config.gateway6) view.addresses6 destination

/-- The next hop at `clock` of an IPv6 packet with these octets. -/
def IpAdmissionView.hop6 (view : IpAdmissionView) (clock : U64) (bytes : List UInt8) : Option U128 :=
  view.nextHop6 clock (wireDestination6 bytes)

instance (bytes : List UInt8) : Decidable (WellFormed4 bytes) :=
  inferInstanceAs (Decidable (20 ≤ bytes.length ∧ byteAt bytes 0 / 16 = 4 ∧ 5 ≤ v4Ihl bytes ∧
    v4Ihl bytes * 4 ≤ v4TotalLength bytes ∧ v4TotalLength bytes ≤ bytes.length ∧
    Wire.onesSum (toWire (header4 bytes)) = 65535))

instance (bytes : List UInt8) : Decidable (Clean4 bytes) :=
  inferInstanceAs (Decidable (optionsFault4 bytes true = none ∧ routeOpen4 bytes true = false))

/-- The check of an owed IPv4 datagram: it keeps its octets and goes to the next
hop its octets name, or it is dropped. The rest of a datagram that has `begun` to
leave keeps the hop it has, and is dropped when that is a router's address that is a broadcast address now (`Whole.OwedHop`). -/
def IpAdmissionView.recheck4 (view : IpAdmissionView) (clock : U64) (begun : Bool)
    (frame : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if WellFormed4 frame.bytes ∧ Clean4 frame.bytes ∧ view.admits4 frame.bytes then
    if begun then
      if LinkBroadcastLegal (hostOf view.config view.addresses4 view.addresses6 [] []) (Whole.key4 frame.bytes) frame.nextHop then
          some frame else none
    else (view.hop4 clock frame.bytes).map fun hop => { frame with nextHop := natBytes 4 hop.val }
  else none

/-- The check of an owed IPv6 packet: as for IPv4 (`recheck4`). -/
def IpAdmissionView.recheck6 (view : IpAdmissionView) (clock : U64) (begun : Bool)
    (frame : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if 40 ≤ frame.bytes.length ∧ v6Version frame.bytes = 6 ∧ view.admits6 frame.bytes then
    if begun then some frame
    else (view.hop6 clock frame.bytes).map fun hop => { frame with nextHop := natBytes 16 hop.val }
  else none

/-- The check of one family: a message of the other family stays as it is. The
family of an owed message is that of its next hop. -/
def IpAdmissionView.recheck (view : IpAdmissionView) (family : reasm.Version)
    (clock : U64) (begun : Bool) (frame : StackBoundary.Frame) : Option StackBoundary.Frame :=
  match family with
  | .V4 => if frame.nextHop.length = 4 then view.recheck4 clock begun frame else some frame
  | .V6 => if frame.nextHop.length = 4 then some frame else view.recheck6 clock begun frame

/-- The check of both families against one reading of the host. -/
def IpAdmissionView.recheckBoth (view : IpAdmissionView) (clock : U64) (begun : Bool)
    (frame : StackBoundary.Frame) : Option StackBoundary.Frame :=
  if frame.nextHop.length = 4 then view.recheck4 clock begun frame else view.recheck6 clock begun frame

/-- The owed messages after the check of each. The rest of a datagram that has begun to leave stands in front (`Whole.EachOwed`). -/
def recheckAll (check : Bool → StackBoundary.Frame → Option StackBoundary.Frame) (owed : List StackBoundary.Frame) : List
    StackBoundary.Frame :=
  (owed.takeWhile Whole.laterFragment).filterMap (check true) ++ (owed.dropWhile Whole.laterFragment).filterMap (check false)

end IpLayerTop
