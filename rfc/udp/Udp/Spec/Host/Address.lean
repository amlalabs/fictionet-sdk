import Udp.Spec.ProtoSpec

namespace Udp.Host

/-! ## Addresses (RFC 1122 3.2.1.3, RFC 8200 8.1, RFC 4291) -/

/-- An IP address at the IP/transport interface: 32 bits for IPv4 (RFC 768
pseudo-header), 128 bits for IPv6 (RFC 8200 8.1). -/
inductive Address where
  | v4 (octets : Bytes) (four : octets.length = 4)
  | v6 (octets : Bytes) (sixteen : octets.length = 16)
  deriving DecidableEq

def Address.octets : Address → Bytes
  | .v4 o _ => o
  | .v6 o _ => o

def Address.isV4 : Address → Bool
  | .v4 _ _ => true
  | .v6 _ _ => false

/-- Both addresses are of one IP version. -/
def Address.sameFamily (a b : Address) : Bool := a.isV4 == b.isV4

/-- The source and destination of one IP header (RFC 768, IP Interface), as
the wire rules take them; none when the families differ. -/
def ipAddrs : Address → Address → Option IpAddrs
  | .v4 s hs, .v4 d hd => some (.v4 s d hs hd)
  | .v6 s hs, .v6 d hd => some (.v6 s d hs hd)
  | _, _ => none

def srcOf : IpAddrs → Address
  | .v4 s _ hs _ => .v4 s hs
  | .v6 s _ hs _ => .v6 s hs

def dstOf : IpAddrs → Address
  | .v4 _ d _ hd => .v4 d hd
  | .v6 _ d _ hd => .v6 d hd

/-- RFC 1122 3.2.1.3: "Class D addresses are used for IP multicasting".
Class D is first octet 224 to 239. RFC 4291 2.7: "binary 11111111 at the
start of the address identifies the address as being a multicast address". -/
def Address.multicast : Address → Bool
  | .v4 o _ =>
      match o.head? with
      | some first => 224 ≤ first.toNat && first.toNat ≤ 239
      | none => false
  | .v6 o _ =>
      match o.head? with
      | some first => first.toNat == 255
      | none => false

/-- RFC 1122 3.2.1.3 (c): "{ -1, -1 } Limited broadcast. It MUST NOT be used
as a source address." IPv6 has no broadcast. -/
def Address.limitedBroadcast : Address → Bool
  | .v4 o _ => o.all (fun x => x.toNat == 255)
  | .v6 _ _ => false

/-- A multicast or limited-broadcast address: the group addresses UDP can
recognize from the address alone. -/
def Address.groupAddress (a : Address) : Bool := a.multicast || a.limitedBroadcast

/-- "{ 127, <any> } Internal host loopback address. Addresses of this form
MUST NOT appear outside a host." (RFC 1122 3.2.1.3 (g)). RFC 4291 2.5.3:
the loopback address is 0:0:0:0:0:0:0:1. -/
def Address.loopback : Address → Bool
  | .v4 o _ => o.head? == some 127
  | .v6 o _ => o == List.replicate 15 0 ++ [1]

/-- The all-zero address: { 0, 0 } "This host on this network" (RFC 1122
3.2.1.3 (a)); RFC 4291 2.5.2, the IPv6 unspecified address. -/
def Address.zero (a : Address) : Bool := a.octets.all (fun x => x.toNat == 0)

/-- RFC 1122 3.2.1.3: "Class E addresses are reserved for experimental use".
Class E is first octet 240 to 255. -/
def Address.classE : Address → Bool
  | .v4 o _ =>
      match o.head? with
      | some first => 240 ≤ first.toNat
      | none => false
  | .v6 _ _ => false

/-! ## Invalid source addresses (RFC 1122 4.1.3.6) -/

/-- What only IP can tell about a source address, because it needs the
address masks or the arrival interface (RFC 1122 3.2.1.3).
* `directedBroadcast`: the IPv4 source is a directed broadcast, forms (d)
  { <Network-number>, -1 }, (e) { <Network-number>, <Subnet-number>, -1 }
  and (f) { <Network-number>, -1, -1 }: "It MUST NOT be used as a source
  address." Telling these apart needs "an address mask of the form:
  {-1, -1, 0} associated with each of the host's local IP addresses".
* `fromOutside`: the datagram arrived on a network interface, not from inside
  the host (RFC 1122 3.2.1.3 (g); RFC 4291 2.5.3).
* `anycast`: the IPv6 source is "an address known by the ICMP message
  originator to be an IPv6 anycast address" (RFC 4443 2.4 (e.6)). -/
structure SourceFacts where
  directedBroadcast : Bool := false
  fromOutside : Bool := true
  anycast : Bool := false

/-- The invalid sources UDP can recognize from the address alone: broadcast
and multicast.

RFC 1122 4.1.3.6: "A UDP datagram received with an invalid IP source address
(e.g., a broadcast or multicast address) must be discarded by UDP or by the
IP layer (see Section 3.2.1.3)."

RFC 1122 3.2.1.3: "When a host sends any datagram, the IP source address MUST
be one of its own IP addresses (but not a broadcast or multicast address)."

RFC 4291 2.7: "Multicast addresses must not be used as source addresses in
IPv6 packets or appear in any Routing header." -/
def addressInvalidAsSource (a : Address) : Bool := a.groupAddress

/-- Every source address invalid by RFC 1122 3.2.1.3 and RFC 4291: the
broadcast and multicast forms, a directed broadcast (which IP's masks
decide), and a loopback address from outside the host.

RFC 1122 3.2.1.3: "A host MUST silently discard an incoming datagram
containing an IP source address that is invalid by the rules of this
section. This validation could be done in either the IP layer or by each
protocol in the transport layer."

RFC 4291 2.5.3: "The loopback address must not be used as the source address
in IPv6 packets that are sent outside of a single node."

The zero forms (a) and (b) are not invalid sources: "MUST NOT be sent,
except as a source address as part of an initialization procedure by which
the host learns its own IP address." -/
def InvalidSource (f : SourceFacts) (a : Address) : Bool :=
  addressInvalidAsSource a || (a.isV4 && f.directedBroadcast) || (f.fromOutside && a.loopback)

end Udp.Host
