import IpExtWireSpec

/-!
# IPv4, IPv6, ICMP and ICMPv6: what a host or router does

The rules on a node's behavior around the wire format of `IpWireSpec`: which
datagrams a host accepts and delivers and which it may send (addresses, TTL
and Hop Limit), option processing at the source, at routers and at the
destination (source routes, Record Route, Timestamp), fragmentation and
reassembly, forwarding, the ICMP and ICMPv6 errors and replies a node
originates and what it does with those it receives, the IPv6 rules on UDP
checksums and on TCP over jumbograms, and ECN at tunnels.

These rules relate octets to a node's state, configuration, clock or choices,
so no codec decides them: the IP layer does (`layers/ip`, its top theorem
`IpLayerTop.ip_meets_rfc`), with the host state of `IpHostRules.lean` and
`IpHostPaths.lean`. The MUST and MUST NOT index of the whole IP spec, these
rules included, is at the top of `IpWireSpec`.
-/

namespace FictionetSpec.Ip

/- RFC text (verbatim):
RFC 1122 3.2.2.5:
  A host SHOULD generate Parameter Problem messages.  An
  incoming Parameter Problem message MUST be passed to the
  transport layer, and it MAY be reported to the user.
-/
/-- A receiver that rejects with error `e` may send `e.report` or nothing
(Parameter Problem is a SHOULD, RFC 1122 3.2.2.5), subject to the rules on when
ICMP errors must not be sent (`Icmp4ErrorForbidden`). -/
def Ipv4Error.AllowedReport (e : Ipv4Error) (r : ErrorReport) : Prop :=
  r = .silent ∨ r = e.report

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1122 3.2.1.3:
  (3)  the address for a multicast group of which the host is
       a member on the incoming physical interface.
-/
/-- What a host knows about its own addressing. -/
structure Ipv4HostConfig where
  ownAddress : BitVec 32 → Prop
  /-- Directed broadcast addresses valid for the connected networks, cases (d),
  (e), (f) of RFC 1122 3.2.1.3. -/
  directedBroadcast : BitVec 32 → Prop
  /-- Multicast groups joined on the arrival interface. -/
  memberOf : BitVec 32 → Prop

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram containing
  an IP source address that is invalid by the rules of this
  section.  This validation could be done in either the IP
  layer or by each protocol in the transport layer.

RFC 1812 4.2.2.11:
  (e) { 127, <any> }

  Internal host loopback address.  Addresses of this form MUST
  NOT appear outside a host.

RFC 1812 4.2.2.11:
  When a router originates any datagram, the IP source address MUST be
  one of its own IP addresses (but not a broadcast or multicast
  address).  The only exception is during initialization.
-/
/-- Source addresses a host must discard: "A host MUST silently discard an
incoming datagram containing an IP source address that is invalid by the rules
of this section": limited broadcast (c), directed broadcast (d)-(f), loopback from
outside the host (g: "MUST NOT appear outside a host"), multicast ("not a
broadcast or multicast address"), and Class E. A source "MUST be one of its
own IP addresses" (3.2.1.3) and Class E addresses are "reserved", so no host
has one; RFC 1122 3.2.2 names "a Class E address" among the sources that do "not define
a single host" (RFC 1122 3.2.2); and RFC 1812 5.3.7 states the rule outright: "An IP source
address is invalid if it is a special IP address ... or is not a unicast
address." -/
def Ipv4SourceInvalid (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (src : BitVec 32) : Prop :=
  v4IsLimitedBroadcast src ∨ cfg.directedBroadcast src ∨ v4IsMulticast src ∨
  (arrivedFromNetwork ∧ v4IsLoopback src) ∨ v4IsClassE src

/- RFC text (verbatim):
RFC 1122 3.2.1.7:
  A host MUST NOT send a datagram with a Time-to-Live (TTL)
  value of zero.

RFC 1122 3.2.1.3:
  When a host sends any datagram, the IP source address MUST
  be one of its own IP addresses (but not a broadcast or
  multicast address).

RFC 1122 3.2.1.3:
  (a)  { 0, 0 }

  This host on this network.  MUST NOT be sent, except as
  a source address as part of an initialization procedure
  by which the host learns its own IP address.

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.

RFC 1122 3.3.6:
  When a host sends a datagram to a link-layer broadcast address,
  the IP destination address MUST be a legal IP broadcast or IP
  multicast address.

RFC 1122 3.2.1.8:
  (b)  Stream Identifier Option

  This option is obsolete; it SHOULD NOT be sent, and it
  MUST be silently ignored if received.

RFC 2131 4.1:
  DHCP messages broadcast by a client prior to that client obtaining
  its IP address must have the source address field in the IP header
  set to 0.
-/
/-- Host send rules beyond the format (RFC 1122), for datagram `d` handed to an
interface (`toNetwork = true`) or looped back inside the host (`false`).

* "A host MUST NOT send a datagram with a Time-to-Live (TTL) value of zero"
  (3.2.1.7).
* Source: "the IP source address MUST be one of its own IP addresses (but not a
  broadcast or multicast address)" (3.2.1.3). The one exception: {0, 0} and
  {0, Host-number} "MUST NOT be sent, except as a source address as part of an
  initialization procedure by which the host learns its own IP address" (3.2.1.3
  (a), (b)). This host's one such procedure is DHCP's acquisition, which
  broadcasts from {0, 0} over UDP (RFC 2131 4.1), so a this-network source is
  allowed only for an `initializing` UDP datagram from 0.0.0.0 exactly to the
  limited broadcast address. Strengthened: before, any this-network source was
  allowed while `initializing`, to any destination and over any protocol. The
  rule names no port.
* Destination: {0, 0} and {0, Host-number} are never a destination (the same
  (a), (b): only as a source).
* "{ 127, <any> } ... Addresses of this form MUST NOT appear outside a host"
  (3.2.1.3 (g)): neither address field is a loopback address on a datagram sent
  to the network.
* "When a host sends a datagram to a link-layer broadcast address, the IP
  destination address MUST be a legal IP broadcast or IP multicast address"
  (3.3.6): with `toLinkBroadcast`, the destination is the limited broadcast, a
  directed broadcast of a connected network, or multicast.
* The Stream Identifier option "SHOULD NOT be sent" (3.2.1.8(b)), a SHOULD, so
  not part of this predicate. -/
def Ipv4HostMaySend (cfg : Ipv4HostConfig) (initializing toNetwork toLinkBroadcast : Bool)
    (d : Ipv4Datagram) : Prop :=
  let src := d.header.src
  let dst := d.header.dst
  d.header.ttl.toNat ≠ 0 ∧
  ((cfg.ownAddress src ∧ ¬ v4IsThisNetwork src ∧
     ¬ v4IsLimitedBroadcast src ∧ ¬ cfg.directedBroadcast src ∧
     ¬ v4IsMulticast src) ∨
   (initializing = true ∧ src.toNat = 0 ∧ v4IsLimitedBroadcast dst ∧
     d.header.protocol.toNat = 17)) ∧
  ¬ v4IsThisNetwork dst ∧
  (toNetwork = true → ¬ v4IsLoopback src ∧ ¬ v4IsLoopback dst) ∧
  (toLinkBroadcast = true →
    v4IsLimitedBroadcast dst ∨ cfg.directedBroadcast dst ∨ v4IsMulticast dst)

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

  Internal host loopback address.  Addresses of this form
  MUST NOT appear outside a host.

RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1812 4.2.3.1:
  (2) SHOULD silently discard on receipt (i.e., do not even deliver to
       applications in the router) any packet addressed to 0.0.0.0 or {
       <Network-prefix>, 0 }.  If these packets are not silently
       discarded, they MUST be treated as IP broadcasts (see Section
       [5.3.5]).  There MAY be a configuration option to allow receipt
       of these packets.  This option SHOULD default to discarding
       them.
-/
/-- "An incoming datagram is destined for the host if the datagram's destination
address field is: (1) (one of) the host's IP address(es); or (2) an IP broadcast
address valid for the connected network; or (3) the address for a multicast group
of which the host is a member on the incoming physical interface." A loopback
destination on a datagram that arrived from the network is never destined for the
host: "{ 127, <any> } ... Addresses of this form MUST NOT appear outside a host"
(3.2.1.3 (g)), which covers every address field, so such a datagram falls under
"A host MUST silently discard an incoming datagram that is not destined for the
host". The all-zeros address is a broadcast address a host accepts: "there is
a class of hosts that use non-standard broadcast address forms, substituting 0
for -1. All hosts SHOULD recognize and accept any of these non-standard
broadcast addresses as the destination address of an incoming datagram" (RFC
1122 3.3.6). The network forms with zeros are among `directedBroadcast`. RFC
1812 4.2.3.1 lets a router discard such a packet instead, and says that one
not discarded "MUST be treated as IP broadcasts"; this is a host. -/
def Ipv4DestinedForHost (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (dst : BitVec 32) : Prop :=
  ¬ (arrivedFromNetwork = true ∧ v4IsLoopback dst) ∧
  (cfg.ownAddress dst ∨ v4IsLimitedBroadcast dst ∨ v4IsZeroBroadcast dst ∨
   cfg.directedBroadcast dst ∨ (v4IsMulticast dst ∧ cfg.memberOf dst))

/- RFC text (verbatim):
RFC 1122 3.2.1.7:
  A host MUST NOT discard a datagram just because it was
  received with TTL less than 2.
-/
/-- The datagram may be delivered locally: it is destined for the host, its
source is valid, and it carries no incomplete source route (such a datagram is
not at its final destination; `Ipv4IncompleteRouteAction` says what the host
does with it). "A host MUST NOT discard a datagram just because it was received
with TTL less than 2" (RFC 1122 3.2.1.7): TTL plays no part. -/
def Ipv4HostAccepts (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) (d : Ipv4Datagram) : Prop :=
  Ipv4DestinedForHost cfg arrivedFromNetwork d.header.dst ∧
  ¬ Ipv4SourceInvalid cfg arrivedFromNetwork d.header.src ∧
  ¬ Ipv4IncompleteSourceRoute d

/- RFC text (verbatim):
RFC 2131 4.1:
  If the broadcast bit is not set and 'giaddr' is zero and
  'ciaddr' is zero, then the server unicasts DHCPOFFER and DHCPACK
  messages to the client's hardware address and 'yiaddr' address.

RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.
-/
/-- A datagram not destined for the host (`Ipv4HostAccepts` does not hold)
that a host acquiring its IPv4 address takes for the acquisition alone: a
binding of its own acquires the host's address on a link that addresses its
frames (`acquiring`), the frame came to this interface's own link address
(`linkUnicast`), and the datagram is UDP, whole (no fragment), to a unicast
destination (not this network, loopback, multicast, broadcast or Class E),
from a valid source. RFC 2131 4.1 has the server send exactly that while the
client holds no address. The host hands it to the acquiring binding alone,
answers it with no ICMP error, and does not take the destination as one of
its addresses (`Ipv4HostAccepts` is unchanged). -/
def Ipv4AcquiringTakes (cfg : Ipv4HostConfig) (acquiring linkUnicast : Bool)
    (d : Ipv4Datagram) : Prop :=
  acquiring = true ∧ linkUnicast = true ∧ d.header.protocol.toNat = 17 ∧
  d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
  ¬ Ipv4DestinedForHost cfg true d.header.dst ∧
  ¬ v4IsThisNetwork d.header.dst ∧ ¬ v4IsLoopback d.header.dst ∧
  ¬ v4IsMulticast d.header.dst ∧ ¬ v4IsLimitedBroadcast d.header.dst ∧
  ¬ v4IsClassE d.header.dst ∧
  ¬ Ipv4SourceInvalid cfg true d.header.src

/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  A host MUST silently discard an incoming datagram that is
  not destined for the host.  An incoming datagram is destined
  for the host if the datagram's destination address field is:

RFC 1122 3.3.6:
  A host SHOULD silently discard a datagram that is received via
  a link-layer broadcast (see Section 2.4) but does not specify
  an IP multicast or broadcast destination address.
-/
/-- The host's delivery decision for a decoded datagram (`deliver = true`:
local delivery; `false`: silent discard). Delivery is allowed only when
`Ipv4HostAccepts` holds. Discarding is required when it does not hold ("A host
MUST silently discard an incoming datagram that is not destined for the host",
and the source rule, RFC 1122 3.2.1.3). Discarding an accepted datagram is
allowed in one case: "A host SHOULD silently discard a datagram that is received
via a link-layer broadcast (see Section 2.4) but does not specify an IP multicast
or broadcast destination address" (RFC 1122 3.3.6), a SHOULD, so the host may
follow it or deliver. `viaLinkBroadcast` says the frame arrived on a link-layer
broadcast. -/
def Ipv4HostDelivery (cfg : Ipv4HostConfig) (arrivedFromNetwork viaLinkBroadcast : Bool)
    (d : Ipv4Datagram) (deliver : Bool) : Prop :=
  if deliver then Ipv4HostAccepts cfg arrivedFromNetwork d
  else
    ¬ Ipv4HostAccepts cfg arrivedFromNetwork d ∨
    (viaLinkBroadcast = true ∧
      ¬ (v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
         cfg.directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst))

/- RFC text (verbatim):
RFC 2113 2.2:
  Hosts shall ignore this option.  Routers that do not recognize this
  option shall ignore it.  Routers that recognize this option shall
  examine packets carrying it more closely (check the IP Protocol
  field, for example) to determine whether or not further processing is
  necessary.  Unrecognized value fields shall be silently ignored.
-/
/-- RFC 2113 section 2.2: hosts ignore Router Alert; supporting transit
routers inspect value zero. Unknown values are silently ignored. The copied
bit is part of type 148, so the existing fragment-copy rule includes it. -/
def Ipv4RouterAlertAction (isHost recognizesOption : Bool) (value : BitVec 16)
    (inspect : Bool) : Prop :=
  inspect = (isHost = false && recognizesOption && value.toNat == 0)

/-! ## IPv4 forwarding: TTL (RFC 791 3.1 and 3.2 Time to Live) -/

/- RFC text (verbatim):
RFC 791 3.1:
  Time to Live:  8 bits

  This field indicates the maximum time the datagram is allowed to
  remain in the internet system.  If this field contains the value
  zero, then the datagram must be destroyed.  This field is modified
  in internet header processing.  The time is measured in units of
  seconds, but since every module that processes a datagram must
  decrease the TTL by at least one even if it process the datagram in
  less than a second, the TTL must be thought of only as an upper
  bound on the time a datagram may exist.  The intention is to cause
  undeliverable datagrams to be discarded, and to bound the maximum
  datagram lifetime.

RFC 791 3.2:
  Checksum

  The internet header checksum is recomputed if the internet header is
  changed.  For example, a reduction of the time to live, additions or
  changes to internet options, or due to fragmentation.  This checksum
  at the internet level is intended to protect the internet header
  fields from transmission errors.
-/
/-- A gateway forwarding datagram `d` as `d'`: "If this field contains the value
zero, then the datagram must be destroyed"; "every module that processes a
datagram must decrease the TTL by at least one". The decrement also reflects the
known time spent processing, in whole seconds. `none` represents RFC 791 section
3.2's case where no local timing information is available and the required
decrement is one. A datagram that would leave with TTL zero is destroyed.
"The internet header checksum is recomputed if the internet header is changed"
(RFC 791 3.2 Checksum): `d'` must then be encoded with `Ipv4Encodes`. -/
def Ipv4TtlForward (residenceSeconds : Option Nat) (d d' : Ipv4Datagram) : Prop :=
  d'.header.ttl.toNat ≥ 1 ∧
  d'.header.ttl.toNat + 1 ≤ d.header.ttl.toNat ∧
  d.header.ttl.toNat ≤ d'.header.ttl.toNat + max 1 (residenceSeconds.getD 0)

/- RFC text (verbatim):
RFC 791 3.1:
  Time to Live:  8 bits

  This field indicates the maximum time the datagram is allowed to
  remain in the internet system.  If this field contains the value
  zero, then the datagram must be destroyed.  This field is modified
  in internet header processing.  The time is measured in units of
  seconds, but since every module that processes a datagram must
  decrease the TTL by at least one even if it process the datagram in
  less than a second, the TTL must be thought of only as an upper
  bound on the time a datagram may exist.  The intention is to cause
  undeliverable datagrams to be discarded, and to bound the maximum
  datagram lifetime.

RFC 791 3.2:
  This field must be decreased at each point that the internet header
  is processed to reflect the time spent processing the datagram.
  Even if no local information is available on the time actually
  spent, the field must be decremented by 1.  The time is measured in
  units of seconds (i.e. the value 1 means one second).  Thus, the
  maximum time to live is 255 seconds or 4.25 minutes.  Since every
  module that processes a datagram must decrease the TTL by at least
  one even if it process the datagram in less than a second, the TTL
  must be thought of only as an upper bound on the time a datagram may
  exist.  The intention is to cause undeliverable datagrams to be
  discarded, and to bound the maximum datagram lifetime.
-/
/-- The datagram must be destroyed at a gateway: no TTL above zero remains after
accounting for the known elapsed time and decreasing by at least one. A Time
Exceeded code 0 may then be sent (RFC 792;
`Icmp4Cause.ttlExpired`). -/
def Ipv4TtlExpires (residenceSeconds : Option Nat) (d : Ipv4Datagram) : Prop :=
  d.header.ttl.toNat ≤ max 1 (residenceSeconds.getD 0)

/-! ## IPv4 option processing at a node (RFC 791 3.1) -/

/- RFC text (verbatim):
RFC 791 3.1:
  The recorded route address is the internet module's own internet
  address as known in the environment into which this datagram is
  being forwarded.

RFC 791 3.1:
  If the address in destination address field has been reached and
  the pointer is not greater than the length, the next address in
  the source route replaces the address in the destination address
  field, and the recorded route address replaces the source
  address just used, and pointer is increased by four.

RFC 791 3.1:
  A route data is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the source route is empty (and the
  recorded route full) and the routing is to be based on the
  destination address field.
-/
/-- Source route step for Loose or Strict Source and Record Route, at a node whose
address is in the destination field (`me = d.dst`), recording `out`, "the
internet module's own internet address as known in the environment into which
this datagram is being forwarded": "If the address in destination address field
has been reached and the pointer is not greater than the length, the next address
in the source route replaces the address in the destination address field, and
the recorded route address replaces the source address just used, and pointer is
increased by four." With the pointer greater than the length, "the routing is to
be based on the destination address field" and nothing changes. -/
def SourceRouteStep (dst : BitVec 32) (ptr : Nat) (route : List (BitVec 32)) (out : BitVec 32)
    (dst' : BitVec 32) (ptr' : Nat) (route' : List (BitVec 32)) : Prop :=
  4 ≤ ptr ∧ ptr < 256 ∧ routeLen route ≤ 40 ∧
  if ptr ≤ routeLen route then
    let k := (ptr - 4) / 4
    ptr % 4 = 0 ∧ ptr + 3 ≤ routeLen route ∧
    route[k]? = some dst' ∧ route' = route.set k out ∧ ptr' = ptr + 4
  else dst' = dst ∧ ptr' = ptr ∧ route' = route

/- RFC text (verbatim):
RFC 791 3.1:
  This option is a strict source route because the gateway or host
  IP must send the datagram directly to the next address in the
  source route through only the directly connected network
  indicated in the next address to reach the next gateway or host
  specified in the route.
-/
/-- Strict source routing (RFC 791 3.1, Strict Source and Record Route): "the
gateway or host IP must send the datagram directly to the next address in the
source route through only the directly connected network indicated in the next
address to reach the next gateway or host specified in the route". `onLink a`
says that address `a` is on a network this node is directly connected to (so it
can be the link-layer destination of the datagram). The next hop is reachable
only when it is on such a network. -/
def StrictNextHopReachable (onLink : BitVec 32 → Prop) (next : BitVec 32) : Prop :=
  onLink next

/- RFC text (verbatim):
RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.

RFC 791 3.1:
  This option is a loose source route because the gateway or host
  IP is allowed to use any route of any number of other
  intermediate gateways to reach the next address in the route.

RFC 791 3.1:
  This option is a strict source route because the gateway or host
  IP must send the datagram directly to the next address in the
  source route through only the directly connected network
  indicated in the next address to reach the next gateway or host
  specified in the route.
-/
/-- "If a host receives a datagram with an incomplete source route but does not
forward it for some reason, the host SHOULD return an ICMP Destination
Unreachable (code 5, Source Route Failed) message, unless the datagram was itself
an ICMP error message" (RFC 1122 3.3.5). A SHOULD: the code 5 is allowed, not
required, and never allowed for an ICMP error datagram (`isIcmpError`). Local
delivery is never allowed (`Ipv4HostAccepts`). The forwarded datagram follows
the RFC 791 3.1 source route step: the next address replaces the destination,
this host's address `out` toward the next hop replaces it in the route, and the
pointer grows by four. Record Route and Timestamp options are updated under
RFC 1122 section 3.3.5. Only the destination, these options, the TTL
(`Ipv4TtlForward`) and the checksum change; `o` is then encoded with
`Ipv4Encodes` (and fragmented for the outgoing link as for any datagram).

The next hop. A loose source route lets the datagram reach the next address
through any gateways ("the gateway or host IP is allowed to use any route of any
number of other intermediate gateways to reach the next address in the route",
RFC 791 3.1 Loose Source and Record Route), so `nextHop` is free. A strict
source route requires the next address to be on a directly connected network
(`StrictNextHopReachable onLink`) and the datagram to be sent "directly to the
next address", so `nextHop` is that address. When the next address of a strict
route is not on a directly connected network, forwarding is not allowed, so the
only allowed action is `drop` (with code 5 allowed as above). -/
structure Ipv4SourceRouteContext where
  /-- This node's address on the outgoing interface, recorded in route options. -/
  outgoingAddress : BitVec 32
  /-- The time this node stamps into a Timestamp option, in milliseconds since
  midnight UT; absent when no standard value is available (`TimestampValue`). -/
  timestampTime : Option Nat
  /-- The operator-set clock when the datagram is stamped, in milliseconds
  since midnight UT. `Ipv4ForwardedOptions` requires `timestampTime` to be a
  standard value of it (`StandardTime`, RFC 1122 3.2.1.8(e), 3.2.2.8). -/
  clockMs : Nat
  /-- Known residence time in whole seconds; absent when local timing
  information is unavailable (RFC 791 section 3.2). -/
  residenceSeconds : Option Nat
  /-- Physical interfaces on which the datagram arrived and will leave. -/
  arrivalInterface : Nat
  outgoingInterface : Nat
  /-- RFC 1122 section 3.3.5 requires a configurable switch for non-local
  source routing, initially disabled. -/
  nonLocalForwardingEnabled : Bool := false

/- RFC text (verbatim):
RFC 791 3.1:
  If the route data area is already full (the pointer exceeds the
  length) the datagram is forwarded without inserting the address
  into the recorded route.  If there is some room but not enough
  room for a full address to be inserted, the original datagram is
  considered to be in error and is discarded.  In either case an
  ICMP parameter problem message may be sent to the source
  host [3].

RFC 791 3.1:
  When an internet module routes a datagram it checks to see if
  the record route option is present.  If it is, it inserts its
  own internet address as known in the environment into which this
  datagram is being forwarded into the recorded route begining at
  the octet indicated by the pointer, and increments the pointer
  by four.
-/
/-- Record Route at a forwarding node: "If the route data area is already full
(the pointer exceeds the length) the datagram is forwarded without inserting the
address"; otherwise it "inserts its own internet address ... beginning at the octet
indicated by the pointer, and increments the pointer by four". The step checks
the option's bounds, pointer alignment and room for a complete address. -/
def RecordRouteStep (ptr : Nat) (route : List (BitVec 32)) (out : BitVec 32)
    (ptr' : Nat) (route' : List (BitVec 32)) : Prop :=
  4 ≤ ptr ∧ ptr < 256 ∧ routeLen route ≤ 40 ∧
  if ptr ≤ routeLen route then
    ptr % 4 = 0 ∧ ptr + 3 ≤ routeLen route ∧
    route' = route.set ((ptr - 4) / 4) out ∧ ptr' = ptr + 4
  else route' = route ∧ ptr' = ptr

/- RFC text (verbatim):
RFC 791 3.1:
  The Timestamp is a right-justified, 32-bit timestamp in
  milliseconds since midnight UT.  If the time is not available in
  milliseconds or cannot be provided with respect to midnight UT
  then any time may be inserted as a timestamp provided the high
  order bit of the timestamp field is set to one to indicate the
  use of a non-standard value.
-/
/-- A timestamp value: "a right-justified, 32-bit timestamp in milliseconds since
midnight UT. If the time is not available in milliseconds or cannot be provided
with respect to midnight UT then any time may be inserted as a timestamp provided
the high order bit of the timestamp field is set to one". The same rule holds for
ICMP Timestamp (RFC 792) and RFC 1122 3.2.1.8(e) applies it to the option. -/
def TimestampValue (msSinceMidnightUT : Option Nat) (v : BitVec 32) : Prop :=
  match msSinceMidnightUT with
  | some ms => v.toNat = ms ∧ ms < 86400000
  | none => v.toNat ≥ 2 ^ 31

/- RFC text (verbatim):
RFC 1122 3.2.2.8:
  The preferred form for a timestamp value (the "standard
  value") is in units of milliseconds since midnight Universal
  Time.  However, it may be difficult to provide this value
  with millisecond resolution.  For example, many systems use
  clocks that update only at line frequency, 50 or 60 times
  per second.  Therefore, some latitude is allowed in a
  "standard value":
-/
/-- RFC 1122 3.2.2.8, the rules for a "standard value" (milliseconds since
midnight UT), which 3.2.1.8(e) applies to the Timestamp option: “(a) A
"standard value" MUST be updated at least 15 times per second (i.e., at most
the six low-order bits of the value may be undefined). (b) The accuracy of a
"standard value" MUST approximate that of operator-set CPU clocks”. `clockMs`
is the host's operator-set clock, read as milliseconds since midnight UT when
the value is taken; the value agrees with it in every bit above the six
low-order bits. -/
def StandardTimestamp (clockMs value : Nat) : Prop :=
  clockMs < 86400000 ∧ value < 86400000 ∧ value / 64 = clockMs / 64

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    A timestamp value MUST follow the rules given in
       Section 3.2.2.8 for the ICMP Timestamp message.
-/
/-- A stamped time, with `clockMs` the operator-set clock reading when it is
taken: a standard value present follows the rules above. RFC 1122 3.2.1.8(e):
"A timestamp value MUST follow the rules given in Section 3.2.2.8 for the ICMP
Timestamp message". `Ipv4ForwardedOptions` requires it of
`Ipv4SourceRouteContext.timestampTime`, and `TimestampReplyFor` of its
`receivedAt` and `transmittedAt`. -/
def StandardTime (clockMs : Nat) (time : Option Nat) : Prop :=
  ∀ ms, time = some ms → StandardTimestamp clockMs ms

/- RFC text (verbatim):
RFC 791 3.1:
  3 -- the internet address fields are prespecified.  An IP
       module only registers its timestamp if it matches its own
       address with the next specified internet address.

RFC 791 3.1:
  If the timestamp data area is already full (the pointer exceeds
  the length) the datagram is forwarded without inserting the
  timestamp, but the overflow count is incremented by one.

RFC 791 3.1:
  If there is some room but not enough room for a full timestamp
  to be inserted, or the overflow count itself overflows, the
  original datagram is considered to be in error and is discarded.
  In either case an ICMP parameter problem message may be sent to
  the source host [3].
-/
/-- Timestamp option at a node with address `me` stamping `ts`. Flag 0: a
timestamp at the pointer, pointer + 4. Flag 1: address then timestamp, pointer +
8. Flag 3: "An IP module only registers its timestamp if it matches its own
address with the next specified internet address". Full area: "forwarded without
inserting the timestamp, but the overflow count is incremented by one"; "or the
overflow count itself overflows, the original datagram is considered to be in
error and is discarded" (the step is then undefined: `False`). The pointer is
counted from the option start; the area starts at option octet 4 (offset 5 in
pointer terms), so area index = pointer - 5. -/
def TimestampStep (ptr : Nat) (oflw : BitVec 4) (flag : Nat) (area : Bytes) (me : BitVec 32)
    (ts : BitVec 32) (ptr' : Nat) (oflw' : BitVec 4) (area' : Bytes) : Prop :=
  let len := area.length + 4
  5 ≤ ptr ∧ ptr < 256 ∧ len ≤ 40 ∧ (flag = 0 ∨ flag = 1 ∨ flag = 3) ∧
  if ptr > len then
    oflw.toNat < 15 ∧ oflw'.toNat = oflw.toNat + 1 ∧ ptr' = ptr ∧ area' = area
  else
    let entry := if flag = 0 then 4 else 8
    (ptr - 5) % entry = 0 ∧ ptr + entry - 1 ≤ len ∧ oflw' = oflw ∧
    (if flag = 0 then
       area' = overwrite area (ptr - 5) (natBytes 4 ts.toNat) ∧ ptr' = ptr + 4
     else if flag = 1 then
       area' = overwrite area (ptr - 5) (natBytes 4 me.toNat ++ natBytes 4 ts.toNat) ∧
       ptr' = ptr + 8
     else
       if be32 area (ptr - 5) = me.toNat then
         area' = overwrite area (ptr - 1) (natBytes 4 ts.toNat) ∧ ptr' = ptr + 8
       else area' = area ∧ ptr' = ptr)

/- RFC text (verbatim):
RFC 1122 3.3.5:
  A host that is forwarding a source-routed datagram
  containing a Record Route option MUST update that option,
  if it has room.

RFC 1122 3.3.5:
  A host that is forwarding a source-routed datagram
  containing a Timestamp Option MUST add the current
  timestamp to that option, according to the rules for this
  option.
-/
/-- Options after source-route forwarding. RFC 1122 section 3.3.5 requires
Record Route and Timestamp processing as well as the source-route step.
A stamped time is a standard value of the node's clock (`StandardTime`,
RFC 1122 3.2.1.8(e)). Other options retain their contents and their order. -/
def Ipv4ForwardedOptions (ctx : Ipv4SourceRouteContext) (sourceRoute : Ipv4Option)
    (before after : List Ipv4Option) : Prop :=
  before.length = after.length ∧
  ∀ (i : Nat) (op op' : Ipv4Option), before[i]? = some op → after[i]? = some op' →
    if op.isSourceRoute then op' = sourceRoute
    else match op with
    | .recordRoute ptr route =>
      ∃ ptr' route', op' = .recordRoute ptr' route' ∧
        RecordRouteStep ptr route ctx.outgoingAddress ptr' route'
    | .timestamp ptr oflw flag area =>
      ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
        StandardTime ctx.clockMs ctx.timestampTime ∧ TimestampValue ctx.timestampTime ts ∧
        TimestampStep ptr oflw flag area ctx.outgoingAddress ts ptr' oflw' area'
    | _ => op' = op

/- RFC text (verbatim):
RFC 1122 3.3.5:
  To define the rules restricting host forwarding of source-
  routed datagrams, we use the term "local source-routing" if the
  next hop will be through the same physical interface through
  which the datagram arrived; otherwise, it is "non-local
  source-routing".

RFC 1122 3.3.5:
  o    A host is permitted to perform local source-routing
       without restriction.

RFC 1122 3.3.5:
  o    A host that supports non-local source-routing MUST have a
       configurable switch to disable forwarding, and this switch
       MUST default to disabled.
-/
/-- An incomplete source route is forwarded only on the arrival interface
or when the non-local forwarding switch is enabled. Route and timestamp
options undergo their required forwarding steps before transmission. -/
def Ipv4IncompleteRouteAllowed (isIcmpError : Bool) (onLink : BitVec 32 → Prop)
    (ctx : Ipv4SourceRouteContext) (d : Ipv4Datagram)
    (act : Ipv4IncompleteRouteAction) : Prop :=
  isIcmpError = decide (d.header.protocol.toNat = 1 ∧ d.payload ≠ [] ∧
    byteAt d.payload 0 ∈ [3, 4, 5, 11, 12]) ∧
  Ipv4IncompleteSourceRoute d ∧
  match act with
  | .drop u => u = true → isIcmpError = false
  | .forward o nextHop =>
    (ctx.arrivalInterface = ctx.outgoingInterface ∨ ctx.nonLocalForwardingEnabled = true) ∧
    ∃ dst' ptr' route',
      (match d.header.options.find? Ipv4Option.isSourceRoute with
       | some (.looseSourceRoute ptr route) =>
         SourceRouteStep d.header.dst ptr route ctx.outgoingAddress dst' ptr' route' ∧
         Ipv4ForwardedOptions ctx (.looseSourceRoute ptr' route') d.header.options o.header.options
       | some (.strictSourceRoute ptr route) =>
         SourceRouteStep d.header.dst ptr route ctx.outgoingAddress dst' ptr' route' ∧
         Ipv4ForwardedOptions ctx (.strictSourceRoute ptr' route') d.header.options o.header.options ∧
         StrictNextHopReachable onLink dst' ∧ nextHop = dst'
       | _ => False) ∧
      Ipv4TtlForward ctx.residenceSeconds d o ∧ o.payload = d.payload ∧
      o.header = { d.header with dst := dst', ttl := o.header.ttl,
                                 options := o.header.options, checksum := o.header.checksum }

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).

RFC 1122 3.2.1.8:
  (B):  {S, >>G2, G3, ... Gn, D}  <---- WRONG

  (where >> represents the pointer).  If (A) is
  sent, the datagram received at D will contain the
  option: {G1, G2, ... Gn >>}, with S and D as the
  IP source and destination addresses.  If (B) were
  sent, the datagram received at D would again
  contain S and D as the same IP source and
  destination addresses, but the option would be:
  {S, G1, ...Gn >>}; i.e., the originating host
  would be the first hop in the route.
-/
/-- Originating a source route (RFC 1122 3.2.1.8(c), case (A), "CORRECT"): to
reach `final` via gateways `g1 :: gs`, the datagram goes to `g1` with route data
`gs ++ [final]` and pointer 4. -/
def OriginatedSourceRoute (hops : List (BitVec 32)) (final : BitVec 32)
    (dst : BitVec 32) (ptr : Nat) (route : List (BitVec 32)) : Prop :=
  ∃ g1 gs, hops = g1 :: gs ∧ dst = g1 ∧ route = gs ++ [final] ∧ ptr = 4

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).
-/
/-- The return route built from a completed source route received from `src`
with recorded route `recorded` (RFC 1122 3.2.1.8(c): "This recorded route will be
reversed and used to form a return source route"; at D the option reads
{G1, ... Gn >>} with source S, so the reply goes to Gn with route
Gn-1, ..., G1, S). "When a return source route is built, it MUST be correctly
formed even if the recorded route included the source host (see case (B))": with
the wrong form (B), {S, >>G2, ... Gn, D} as sent, the option at D reads
{S, G1, ... Gn >>}, so a leading S is removed before reversing and the return
route is again Gn-1, ..., G1, S. With no recorded gateway the return destination
is S and the reversed option has no route addresses. -/
def ReturnSourceRoute (src : BitVec 32) (recorded : List (BitVec 32))
    (dst : BitVec 32) (route : List (BitVec 32)) : Prop :=
  let gateways := match recorded with
    | s :: rest => if s = src then rest else recorded
    | [] => []
  match gateways.reverse with
  | [] => dst = src ∧ route = []
  | gn :: rest => dst = gn ∧ route = rest ++ [src]

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  If host receives a datagram containing a completed
  source route (i.e., the pointer points beyond the last
  field), the datagram has reached its final destination;
  the option as received (the recorded route) MUST be
  passed up to the transport layer (or to ICMP message
  processing).  This recorded route will be reversed and
  used to form a return source route for reply datagrams
  (see discussion of IP Options in Section 4).  When a
  return source route is built, it MUST be correctly
  formed even if the recorded route included the source
  host (see case (B) in the discussion below).

RFC 1122 3.3.5:
  If a host receives a datagram with an incomplete source route
  but does not forward it for some reason, the host SHOULD return
  an ICMP Destination Unreachable (code 5, Source Route Failed)
  message, unless the datagram was itself an ICMP error message.
-/
/-- The return route rule for a reply `out` to request `req` (RFC 1122 3.2.2.6 for
Echo, 3.2.2.8 for Timestamp: if a Source Route option is received in an ICMP
Echo or Timestamp Request, the return route MUST be reversed and used as a Source
Route option for the Echo or Timestamp Reply message). A return route is built
only from a "completed source route (i.e., the pointer points beyond the last
field)" (3.2.1.8(c)): the reply goes to the first hop of the return route, which
the reply carries with pointer 4. A request whose source route is not completed
was not delivered to this host as final destination ("a host ... with an
incomplete source route", 3.3.5, is an intermediate hop), so no reply is allowed
for it. Without a source route the reply goes to the request's source. -/
def ReturnRouteRule (req out : Ipv4Datagram) : Prop :=
  match req.header.options.find? Ipv4Option.isSourceRoute with
  | some (.looseSourceRoute ptr route) =>
    ptr > routeLen route ∧
    ∃ dst' route', ReturnSourceRoute req.header.src route dst' route' ∧
      out.header.dst = dst' ∧
      (route' = [] ∨ Ipv4Option.looseSourceRoute 4 route' ∈ out.header.options)
  | some (.strictSourceRoute ptr route) =>
    ptr > routeLen route ∧
    ∃ dst' route', ReturnSourceRoute req.header.src route dst' route' ∧
      out.header.dst = dst' ∧
      (route' = [] ∨ Ipv4Option.strictSourceRoute 4 route' ∈ out.header.options)
  | _ => out.header.dst = req.header.src

/- RFC text (verbatim):
RFC 791 3.1:
  A recorded route is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the recorded route data area is full.
  The originating host must compose this option with a large
  enough route data area to hold all the address expected.  The
  size of the option does not change due to adding addresses.  The
  intitial contents of the route data area must be zero.

RFC 791 3.1:
  The originating host must compose this option with a large
  enough timestamp data area to hold all the timestamp information
  expected.  The size of the option does not change due to adding
  timestamps.  The intitial contents of the timestamp data area
  must be zero or internet address/zero pairs.
-/
/-- "The originating host must compose this option with a large enough route data
area to hold all the address expected ... The intitial contents of the route data
area must be zero." (Record Route) and, for Timestamp, "The intitial contents of
the timestamp data area must be zero or internet address/zero pairs." This is
the option as composed. When Timestamp is implemented, the originating host
then records its own timestamp in it (`Ipv4OriginatedOptions`, RFC 1122
3.2.1.8(e)). -/
def OriginatedRecordRoute (ptr : Nat) (route : List (BitVec 32)) : Prop :=
  ptr = 4 ∧ ∀ a ∈ route, a.toNat = 0

/- RFC text (verbatim):
RFC 791 3.1:
  A recorded route is composed of a series of internet addresses.
  Each internet address is 32 bits or 4 octets.  If the pointer is
  greater than the length, the recorded route data area is full.
  The originating host must compose this option with a large
  enough route data area to hold all the address expected.  The
  size of the option does not change due to adding addresses.  The
  intitial contents of the route data area must be zero.
-/
def OriginatedTimestamp (ptr : Nat) (oflw : BitVec 4) (flag : Nat) (area : Bytes) : Prop :=
  ptr = 5 ∧ oflw.toNat = 0 ∧
  (if flag = 3 then ∀ k, 8 * k + 8 ≤ area.length → be32 area (8 * k + 4) = 0
   else ∀ k, k < area.length → byteAt area k = 0)

/- RFC text (verbatim):
RFC 791 3.1:
  The originating host must compose this option with a large
  enough timestamp data area to hold all the timestamp information
  expected.  The size of the option does not change due to adding
  timestamps.  The intitial contents of the timestamp data area
  must be zero or internet address/zero pairs.

RFC 791 3.1:
  Internet Timestamp

  +--------+--------+--------+--------+
  |01000100| length | pointer|oflw|flg|
  +--------+--------+--------+--------+
  |         internet address          |
  +--------+--------+--------+--------+
  |             timestamp             |
  +--------+--------+--------+--------+
  |                 .                 |
                    .
                    .
  Type = 68
-/
/-- One Timestamp option `op` stamped as `op'` by a node whose address is `me`,
at time `time` (`TimestampValue`, `TimestampStep`). Every other option has no
stamped form. -/
def TimestampStamped (me : BitVec 32) (time : Option Nat) (op op' : Ipv4Option) : Prop :=
  match op with
  | .timestamp ptr oflw flag area =>
    ∃ ptr' oflw' area' ts, op' = .timestamp ptr' oflw' flag area' ∧
      TimestampValue time ts ∧ TimestampStep ptr oflw flag area me ts ptr' oflw' area'
  | _ => False

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    The originating host MUST record a timestamp in a
       Timestamp option whose Internet address fields are
       not pre-specified or whose first pre-specified
       address is the host's interface address.
  o    The destination host MUST (if possible) add the
       current timestamp to a Timestamp option before
       passing the option to the transport layer or to
       ICMP for processing.

RFC 1122 3.2.1.8:
  o    A timestamp value MUST follow the rules given in
       Section 3.2.2.8 for the ICMP Timestamp message.
-/
/-- The options an originating host that implements Timestamp sends, from the
options `supplied` by the transport. RFC 1122 3.2.1.8(e): "The originating host
MUST record a timestamp in a Timestamp option whose Internet address fields are
not pre-specified or whose first pre-specified address is the host's interface
address." A Timestamp option in which nothing is recorded yet (pointer 5, as
composed: `OriginatedTimestamp`) gets one `TimestampStep` by the host at its
interface address `me`. With flag 0 or 1 the addresses are not pre-specified
and the step always records. With flag 3 the step records exactly when the
address at pointer 5, the first pre-specified one, is `me`. Every other option
is sent as supplied. The time is a standard value of the operator-set clock
`clockMs` (`StandardTime`; 3.2.1.8(e): "A timestamp value MUST follow the rules
given in Section 3.2.2.8"). -/
def Ipv4OriginatedOptions (me : BitVec 32) (clockMs : Nat) (time : Option Nat)
    (supplied sent : List Ipv4Option) : Prop :=
  StandardTime clockMs time ∧ supplied.length = sent.length ∧
  ∀ (i : Nat) (op op' : Ipv4Option), supplied[i]? = some op → sent[i]? = some op' →
    match op with
    | .timestamp 5 _ _ _ => TimestampStamped me time op op'
    | _ => op' = op

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  o    The originating host MUST record a timestamp in a
       Timestamp option whose Internet address fields are
       not pre-specified or whose first pre-specified
       address is the host's interface address.
  o    The destination host MUST (if possible) add the
       current timestamp to a Timestamp option before
       passing the option to the transport layer or to
       ICMP for processing.
-/
/-- The options a destination host that implements Timestamp passes to the
transport, or to ICMP for an ICMP message, for datagram `d` received on the
interface with address `me`. RFC 1122 3.2.1.8(e): "The destination host MUST
(if possible) add the current timestamp to a Timestamp option before passing
the option to the transport layer or to ICMP for processing." Each Timestamp
option gets one `TimestampStep` when one exists. When none does (the overflow
count would overflow, which RFC 791 3.1 makes an error, or the option is
malformed) the stamp is not possible and the option is passed as received.
Every other option is unchanged. Then, as in `ipv4OptionsPassedUp` (RFC 1122
3.2.1.8), every option but No Operation and End of Option List is passed, in
order. The time is a standard value of the operator-set clock `clockMs`
(`StandardTime`, 3.2.1.8(e)). -/
def Ipv4DestinationOptions (me : BitVec 32) (clockMs : Nat) (time : Option Nat)
    (d : Ipv4Datagram) (passed : List Ipv4Option) : Prop :=
  StandardTime clockMs time ∧
  ∃ stamped : List Ipv4Option, stamped.length = d.header.options.length ∧
    (∀ (i : Nat) (op op' : Ipv4Option), d.header.options[i]? = some op → stamped[i]? = some op' →
      match op with
      | .timestamp .. =>
        TimestampStamped me time op op' ∨
          ((¬ ∃ o, TimestampStamped me time op o) ∧ op' = op)
      | _ => op' = op) ∧
    passed = stamped.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

/-! ## IPv4 fragmentation (RFC 791 3.2, RFC 1122 3.3.3) -/

/- RFC text (verbatim):
RFC 791 3.1:
  May be copied, introduced, or deleted on fragmentation, or for
  any other reason.
-/
/-- Options a non-first fragment carries: the copied ones, in order. No Operation
and End of Option List "May be copied, introduced, or deleted on fragmentation",
so they are ignored in the comparison. -/
def substantive (os : List Ipv4Option) : List Ipv4Option :=
  os.filter (fun o => o.type ≠ 0 ∧ o.type ≠ 1)

/- RFC text (verbatim):
RFC 791 3.2:
  If the Don't Fragment flag (DF) bit is set, then internet
  fragmentation of this datagram is NOT permitted, although it may be
  discarded.  This can be used to prohibit fragmentation in cases
  where the receiving host does not have sufficient resources to
  reassemble internet fragments.

RFC 791 3.2:
  The More Fragments flag bit (MF) is set if the datagram is not the
  last fragment.  The Fragment Offset field identifies the fragment
  location, relative to the beginning of the original unfragmented
  datagram.  Fragments are counted in units of 8 octets.  The
  fragmentation strategy is designed so than an unfragmented datagram
  has all zero fragmentation information (MF = 0, fragment offset =
  0).  If an internet datagram is fragmented, its data portion must be
  broken on 8 octet boundaries.

RFC 791 3.2:
  Procedure:

  IF TL =< MTU THEN Submit this datagram to the next step
       in datagram processing ELSE IF DF = 1 THEN discard the
  datagram ELSE
  To produce the first fragment:
  (1)  Copy the original internet header;
  (2)  OIHL <- IHL; OTL <- TL; OFO <- FO; OMF <- MF;
  (3)  NFB <- (MTU-IHL*4)/8;
  (4)  Attach the first NFB*8 data octets;
  (5)  Correct the header:
       MF <- 1;  TL <- (IHL*4)+(NFB*8);
       Recompute Checksum;
  (6)  Submit this fragment to the next step in
       datagram processing;
  To produce the second fragment:
  (7)  Selectively copy the internet header (some options
       are not copied, see option definitions);
  (8)  Append the remaining data;
  (9)  Correct the header:
       IHL <- (((OIHL*4)-(length of options not copied))+3)/4;

RFC 791 3.2:
  In the above procedure each fragment (except the last) was made
  the maximum allowable size.  An alternative might produce less
  than the maximum size datagrams.  For example, one could implement
  a fragmentation procedure that repeatly divided large datagrams in
  half until the resulting fragments were less than the maximum
  transmission unit size.
-/
/-- `frags` (as datagrams, in data order) is a correct fragmentation of `orig` for
a network of maximum transmission unit `mtu`. RFC 791 3.2: "If the Don't Fragment
flag (DF) bit is set, then internet fragmentation of this datagram is NOT
permitted"; the data "must be broken on 8 octet boundaries"; the first fragment
keeps the original header and options; the others "Selectively copy the internet
header (some options are not copied, see option definitions)"; each fragment's
offset is the original offset plus its position in 8-octet units; MF is set on
every fragment but the last, which keeps the original MF; each fits the MTU. Any
split satisfying these is allowed ("An alternative might produce less than the
maximum size datagrams"). Every fragment's octets must then satisfy
`Ipv4Encodes`. -/
def Ipv4Fragmentation (mtu : Nat) (orig : Ipv4Datagram) (frags : List Ipv4Datagram) : Prop :=
  orig.header.df = false ∧ frags ≠ [] ∧ 68 ≤ mtu ∧
  (∃ b, Ipv4Encodes orig b) ∧
  -- the data is the concatenation of the fragments' data, in order
  (frags.map Ipv4Datagram.payload).foldr (· ++ ·) [] = orig.payload ∧
  (∀ (i : Nat) (f : Ipv4Datagram), frags[i]? = some f →
    (∃ b, Ipv4Encodes f b) ∧
    (frags.length > 1 → f.payload ≠ []) ∧
    let before := ((frags.take i).map (fun g => g.payload.length)).foldl (· + ·) 0
    before % 8 = 0 ∧
    f.header.fragmentOffset.toNat * 8 = orig.header.fragmentOffset.toNat * 8 + before ∧
    (i + 1 < frags.length → f.header.mf = true ∧ f.payload.length % 8 = 0) ∧
    (i + 1 = frags.length → f.header.mf = orig.header.mf) ∧
    f.header.totalLength.toNat ≤ mtu ∧
    f.header.totalLength.toNat = f.header.ihl.toNat * 4 + f.payload.length ∧
    f.header.tos = orig.header.tos ∧ f.header.identification = orig.header.identification ∧
    f.header.df = orig.header.df ∧ f.header.reservedFlag = false ∧
    f.header.ttl = orig.header.ttl ∧ f.header.protocol = orig.header.protocol ∧
    f.header.src = orig.header.src ∧ f.header.dst = orig.header.dst ∧
    (i = 0 → substantive f.header.options = substantive orig.header.options) ∧
    (i ≠ 0 → substantive f.header.options =
      (substantive orig.header.options).filter (fun o => ipv4OptionCopied o.type)))

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Another case is when a datagram must be fragmented to be forwarded
  by a gateway yet the Don't Fragment flag is on.  In this case the
  gateway must discard the datagram and may return a destination
  unreachable message.
-/
/-- When a datagram larger than the MTU has DF set, "the gateway must discard the
datagram and may return a destination unreachable message" with code 4
(RFC 792), carrying the next-hop MTU; RFC 1191 section 4 makes the message
required (`Ipv4DfDiscardReport`). -/
def Ipv4MustNotFragment (mtu : Nat) (d : Ipv4Datagram) : Prop :=
  d.header.df = true ∧ d.header.totalLength.toNat > mtu

/- RFC text (verbatim):
RFC 791 3.2:
  If this is the first fragment (that is the fragment offset is
  zero)  this header is placed in the header buffer.  If this is the
  last fragment ( that is the more fragments field is zero) the
  total data length is computed.  If this fragment completes the
  datagram (tested by checking the bits set in the fragment block
  table), then the datagram is sent to the next step in datagram
  processing; otherwise the timer is set to the maximum of the
  current timer value and the value of the time to live field from
  this fragment; and the reassembly routine gives up control.
-/
/-- A set of fragments of one datagram is complete and consistent with total data
length `tdl`: all share the key, some fragment has offset 0, every last fragment
(MF = 0) ends at `tdl` ("If this is the last fragment ... the total data length
is computed"), no fragment extends past `tdl`, and every octet below `tdl` is
covered. Such a set must be reassembled (within the size a host must accept). -/
def Ipv4FragmentsComplete (fs : List Ipv4Datagram) (tdl : Nat) : Prop :=
  (∀ f ∈ fs, ¬ Ipv4Whole f) ∧
  (∀ a ∈ fs, ∀ c ∈ fs, SameIpv4Datagram a c) ∧
  (∃ f ∈ fs, fragStart f = 0) ∧
  (∃ f ∈ fs, f.header.mf = false) ∧
  (∀ f ∈ fs, f.header.mf = false → fragEnd f = tdl) ∧
  (∀ f ∈ fs, fragEnd f ≤ tdl) ∧
  (∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f)

/- RFC text (verbatim):
RFC 3168 5.3:
  ECN-capable packets MAY have the DF (Don't Fragment) bit set.
  Reassembly of a fragmented packet MUST NOT lose indications of
  congestion.  In other words, if any fragment of an IP packet to be
  reassembled has the CE codepoint set, then one of two actions MUST be
  taken:

RFC 3168 5.3:
  If both actions are applicable, either MAY be chosen.  Reassembly of
  a fragmented packet MUST NOT change the ECN codepoint when all of the
  fragments carry the same codepoint.
-/
/-- ECN on reassembly (RFC 3168 section 5.3). A received CE mark must survive
reassembly, and CE mixed with Not-ECT forbids reassembly. Identical codepoints
remain unchanged. The RFC leaves other mixed combinations unspecified. -/
def EcnReassembly (codes : List Nat) (result : Nat) : Prop :=
  result < 4 ∧
  (3 ∈ codes → 0 ∉ codes ∧ result = 3) ∧
  ∀ code ∈ codes, (∀ c ∈ codes, c = code) → result = code

/- RFC text (verbatim):
RFC 6040 4.1:
  Two modes of encapsulation are defined here; a REQUIRED 'normal mode'
  and a 'compatibility mode', which is for backward compatibility with
  tunnel decapsulators that do not understand ECN.  Note that these are
  modes of the ingress tunnel endpoint only, not the whole tunnel.
  Section 4.3 explains why two modes are necessary and specifies the
  circumstances in which it is sufficient to solely implement normal
  mode.
-/
/-- RFC 6040 4.1: "Two modes of encapsulation are defined here; a REQUIRED
'normal mode' and a 'compatibility mode', which is for backward compatibility
with tunnel decapsulators that do not understand ECN." -/
inductive TunnelIngressMode where
  | normal
  | compatibility
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 6040 4.1:
  In normal mode, an encapsulator compliant with this specification
  MUST construct the outer encapsulating IP header by copying the
  two-bit ECN field of the incoming IP header.  In compatibility mode,
  it clears the ECN field in the outer header to the Not-ECT codepoint
  (the IPv4 header checksum also changes whenever the ECN field is
  changed).  These rules are tabulated for convenience in Figure 3.
-/
/-- RFC 6040 4.1, Figure 3, the departing outer header's ECN field: "In normal
mode, an encapsulator compliant with this specification MUST construct the
outer encapsulating IP header by copying the two-bit ECN field of the incoming
IP header. In compatibility mode, it clears the ECN field in the outer header
to the Not-ECT codepoint". -/
def tunnelIngressEcn (mode : TunnelIngressMode) (incoming : Nat) : Nat :=
  match mode with
  | .normal => incoming
  | .compatibility => 0

/- RFC text (verbatim):
RFC 6040 4.1:
  Whatever the mode, an encapsulator forwards the inner header without
  changing the ECN field.

RFC 6040 4.3:
  To comply with this specification, a tunnel ingress MUST at least
  implement normal mode.  Unless it will never be used with legacy
  tunnel egress nodes (RFC 2003, RFC 2401, or RFC 2481 or the limited
  functionality mode of RFC 3168), an ingress MUST also implement
  compatibility mode for backward compatibility with tunnel egresses
  that do not propagate explicit congestion notifications [RFC4774].

RFC 6040 4.3:
  For instance, IPsec tunnel endpoints compatible with RFC 4301
  invariably use Internet Key Exchange Protocol version 2 (IKEv2)
  [RFC5996] for key exchange, the original specification of which
  was introduced alongside RFC 4301.  Therefore, both endpoints of
  an RFC 4301 tunnel can be sure that the other end is compatible
  with RFC 4301, because the tunnel is only formed after IKEv2 key
  management has completed, at which point both ends will be
  compliant with RFC 4301 by definition.  Therefore an IPsec tunnel
  ingress does not need compatibility mode, as it will never
  interact with legacy ECN tunnels.  To comply with the present
  specification, it only needs to implement the required normal
  mode, which is identical to the pre-existing RFC 4301 behaviour.
-/
/-- RFC 6040 4.1 at an ingress: `inner` is the packet that goes into the
tunnel and `outer` the header built around it. "Whatever the mode, an
encapsulator forwards the inner header without changing the ECN field", and
the outer field is `tunnelIngressEcn`'s. Section 4.3: "a tunnel ingress MUST
at least implement normal mode", and an IPsec tunnel ingress "only needs to
implement the required normal mode". -/
def TunnelIngress (mode : TunnelIngressMode) (innerV6 outerV6 : Bool)
    (incoming inner outer : Bytes) : Prop :=
  ecnField innerV6 inner = ecnField innerV6 incoming ∧
  ecnField outerV6 outer = tunnelIngressEcn mode (ecnField innerV6 incoming)

/- RFC text (verbatim):
RFC 791 3.2:
  Procedure:

  (1)  BUFID <- source|destination|protocol|identification;
  (2)  IF FO = 0 AND MF = 0
  (3)     THEN IF buffer with BUFID is allocated
  (4)             THEN flush all reassembly for this BUFID;
  (5)          Submit datagram to next step; DONE.
  (6)     ELSE IF no buffer with BUFID is allocated
  (7)             THEN allocate reassembly resources
                       with BUFID;
                       TIMER <- TLB; TDL <- 0;
  (8)          put data from fragment into data buffer with
               BUFID from octet FO*8 to
                                   octet (TL-(IHL*4))+FO*8;
  (9)          set RCVBT bits from FO
                                  to FO+((TL-(IHL*4)+7)/8);
  (10)         IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)
  (11)         IF FO = 0 THEN put header in header buffer
  (12)         IF TDL # 0
  (13)          AND all RCVBT bits from 0
                                       to (TDL+7)/8 are set
  (14)            THEN TL <- TDL+(IHL*4)
  (15)                 Submit datagram to next step;
  (16)                 free all reassembly resources
                       for this BUFID; DONE.
  (17)         TIMER <- MAX(TIMER,TTL);
  (18)         give up until next fragment or timer expires;
  (19) timer expires: flush all reassembly with this BUFID; DONE.

RFC 791 3.2:
  In the case that two or more fragments contain the same data
  either identically or through a partial overlap, this procedure
  will use the more recently arrived copy in the data buffer and
  datagram delivered.

RFC 1122 3.3.2:
  Logically, reassembly is performed by simply copying each
  fragment into the packet buffer at the proper offset.
  Note that fragments may overlap if successive
  retransmissions use different packetizing but the same
  reassembly Id.
-/
/-- `r` is an allowed reassembly of `fs`. RFC 791's procedure: all share the key;
the total data length comes from a last fragment ("IF MF = 0 THEN TDL <-
TL-(IHL*4)+(FO*8)"); every octet below it has arrived ("all RCVBT bits from 0 to
(TDL+7)/8 are set"); the header is that of a fragment with offset 0 ("IF FO = 0
THEN put header in header buffer") with MF and offset zero and "TL <-
TDL+(IHL*4)" (its checksum is recomputed, so it is not compared). Each data octet
comes from a fragment covering it: where overlapping fragments disagree, RFC
791 3.2's example takes "the more recently arrived copy" (RFC 791 3.2) and RFC 1122 3.3.2 notes that
"fragments may overlap", so any covering fragment's octet is allowed. The
procedure is an example, so a reassembler may also refuse inconsistent sets
(those that are not `Ipv4FragmentsComplete`). RFC 3168 section 5.3 determines
the reassembled ECN bits; the rest of the first header's TOS octet is retained. -/
def Ipv4Reassembly (fs : List Ipv4Datagram) (r : Ipv4Datagram) : Prop :=
  (∀ f ∈ fs, ¬ Ipv4Whole f ∧
    ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) ∧
  ∃ tdl first last,
    (∀ a ∈ fs, ∀ c ∈ fs, SameIpv4Datagram a c) ∧
    first ∈ fs ∧ fragStart first = 0 ∧ last ∈ fs ∧ last.header.mf = false ∧
    fragEnd last = tdl ∧
    (∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f) ∧
    first.header.ihl.toNat * 4 + tdl ≤ 65535 ∧
    EcnReassembly (fs.map (fun f => f.header.tos.toNat % 4)) (r.header.tos.toNat % 4) ∧
    r.header.tos.toNat / 4 = first.header.tos.toNat / 4 ∧
    r.header = { first.header with
      mf := false, fragmentOffset := 0, tos := r.header.tos,
      totalLength := BitVec.ofNat 16 (first.header.ihl.toNat * 4 + tdl),
      checksum := r.header.checksum } ∧
    r.payload.length = tdl ∧
    ∀ k, k < tdl → ∃ f ∈ fs, fragStart f ≤ k ∧ k < fragEnd f ∧
      r.payload[k]? = f.payload[k - fragStart f]?

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- The reassembly timeout (RFC 1122 3.3.2): "There MUST be a reassembly timeout.
The reassembly timeout value SHOULD be a fixed value, not set from the remaining
TTL. It is recommended that the value lie between 60 seconds and 120 seconds. If
this timeout expires, the partially-reassembled datagram MUST be discarded". The
timer starts when the first fragment of the datagram to arrive allocates the
buffer (RFC 791 3.2 procedure: "TIMER <- TLB", RFC 791 3.2), and RFC 1122 replaces the
RFC 791 3.2 procedure's extension from the TTL ("TIMER <- MAX(TIMER,TTL)",
RFC 791 3.2) with a recommended
fixed value. The following predicate describes that fixed-timeout profile;
`Ipv4TimedReassemblyContract` also permits dynamic finite deadlines. A datagram can be reassembled
only from fragments that all arrived before the timeout, counted from the
earliest of them, expired. `fs` lists (arrival time in seconds, fragment);
`timeout` is the implementation's timeout in seconds. In this profile it is a
fixed positive number; the recommended range is
`Ipv4ReassemblyTimeoutRecommended`. -/
def Ipv4WithinTimeout (timeout : Nat) (fs : List (Nat × Ipv4Datagram)) : Prop :=
  ∀ a ∈ fs, ∀ c ∈ fs, c.1 < a.1 + timeout

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 1122 3.3.2:
  DISCUSSION:
       The IP specification says that the reassembly timeout
       should be the remaining TTL from the IP header, but this
       does not work well because gateways generally treat TTL as
       a simple hop count rather than an elapsed time.  If the
       reassembly timeout is too small, datagrams will be
       discarded unnecessarily, and communication may fail.  The
       timeout needs to be at least as large as the typical
       maximum delay across the Internet.  A realistic minimum
       reassembly timeout would be 60 seconds.

RFC 1122 3.3.2:
  If the reassembly timeout is set too high, buffer
  resources in the receiving host will be tied up too long,
  and the MSL (Maximum Segment Lifetime) [TCP:1] will be
  larger than necessary.  The MSL controls the maximum rate
  at which fragmented datagrams can be sent using distinct
  values of the 16-bit Ident field; a larger MSL lowers the
  maximum rate.  The TCP specification [TCP:1] arbitrarily
  assumes a value of 2 minutes for MSL.  This sets an upper
  limit on a reasonable reassembly timeout value.
-/
/-- RFC 1122 3.3.2: "The reassembly timeout value SHOULD be a fixed value, not
set from the remaining TTL. It is recommended that the value lie between 60
seconds and 120 seconds." `timeout` is the fixed value in seconds. The
DISCUSSION gives both ends: "A realistic minimum reassembly timeout would be
60 seconds", and the 2-minute MSL "sets an upper limit on a reasonable
reassembly timeout value". A SHOULD, so `Ipv4ReassemblyContract` holds for
any positive timeout; a host that follows the recommendation meets this
too. -/
def Ipv4ReassemblyTimeoutRecommended (timeout : Nat) : Prop :=
  60 ≤ timeout ∧ timeout ≤ 120

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- A reassembler `reasm` with reassembly timeout `timeout` meets the contract.
Its input is the fragments of one key that it holds, in arrival order, with
arrival times in seconds. There is a timeout (`timeout_pos`). What it delivers is
a correct reassembly of fragments that all arrived within the timeout, so a
datagram whose fragments are spread over more than `timeout` seconds is never
delivered: its earlier fragments "MUST be discarded" when the timeout expires.
Every complete set that arrives within the timeout and whose reassembled size is
at most 576 octets is delivered unless CE and Not-ECT occur together: RFC 3168
section 5.3 forbids reassembly of that mixture. The set's fragments with More
Fragments set carry a multiple of 8 octets, as RFC 791 3.2 requires of the
sender; a misaligned one breaks the may-reject rule `fragmentMisaligned`, so
a receiver may refuse it and owes no delivery of a set that holds one. CE alone does not supply an
independent reason to drop a packet. -/
structure Ipv4ReassemblyContract (timeout : Nat)
    (reasm : List (Nat × Ipv4Datagram) → Option Ipv4Datagram) : Prop where
  timeout_pos : 0 < timeout
  sound : ∀ fs r, reasm fs = some r →
    Ipv4WithinTimeout timeout fs ∧ Ipv4Reassembly (fs.map Prod.snd) r
  delivers_576 : ∀ fs tdl first, Ipv4FragmentsComplete (fs.map Prod.snd) tdl →
    (∀ f ∈ fs.map Prod.snd, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) →
    (∀ f ∈ fs.map Prod.snd, f.header.mf = true → f.payload.length % 8 = 0) →
    ¬ ((∃ f ∈ fs, f.2.header.tos.toNat % 4 = 0) ∧
       (∃ f ∈ fs, f.2.header.tos.toNat % 4 = 3)) →
    Ipv4WithinTimeout timeout fs → first ∈ fs.map Prod.snd →
    fragStart first = 0 → first.header.ihl.toNat * 4 + tdl ≤ ipv4MinReassembly →
    ∃ r, reasm fs = some r

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- A finite reassembly deadline after every received prefix (RFC 1122 3.3.2).
Fixed timeouts are recommended, not mandatory. A dynamic policy may extend a
timer only while its old deadline has not expired; it cannot resurrect expired
fragments using information from a later arrival. Deadlines and arrivals use
the same time coordinate, and the input is in arrival order. -/
def Ipv4DeadlineTrace (deadline : List (Nat × Ipv4Datagram) → Nat)
    (fs : List (Nat × Ipv4Datagram)) : Prop :=
  ∀ (i : Nat) t f, fs[i]? = some (t, f) →
    t < deadline (fs.take (i + 1)) ∧
    (i > 0 → t < deadline (fs.take i)) ∧
    (∀ (j : Nat) u g, j < i → fs[j]? = some (u, g) → u ≤ t)

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).
-/
/-- General reassembly timing, including dynamically chosen timeouts (RFC 1122
3.3.2). `now` is observation time and `fs` the fragments retained since this
buffer was allocated. When the current finite deadline expires there can be no
delivery and no retained fragments. A fixed policy is obtained by returning the
first arrival plus a constant; `Ipv4ReassemblyContract` is that special case.
Completed minimum-size packets cannot be arbitrarily rejected. -/
structure Ipv4TimedReassemblyContract
    (deadline : List (Nat × Ipv4Datagram) → Nat)
    (reasm : Nat → List (Nat × Ipv4Datagram) → Option Ipv4Datagram)
    (retained : Nat → List (Nat × Ipv4Datagram) → List (Nat × Ipv4Datagram)) : Prop where
  deadline_positive : ∀ t f, t < deadline [(t, f)]
  deadline_update : ∀ fs t f, fs ≠ [] → Ipv4DeadlineTrace deadline fs →
    (∀ a ∈ fs, a.1 ≤ t) → t < deadline fs → t < deadline (fs ++ [(t, f)])
  sound : ∀ now fs r, reasm now fs = some r →
    Ipv4DeadlineTrace deadline fs ∧ (∀ a ∈ fs, a.1 ≤ now) ∧ now < deadline fs ∧
    Ipv4Reassembly (fs.map Prod.snd) r
  expires : ∀ now fs, deadline fs ≤ now → reasm now fs = none ∧ retained now fs = []
  retains_received : ∀ now fs f, f ∈ retained now fs → f ∈ fs
  delivered : ∀ now fs r, reasm now fs = some r → retained now fs = []
  delivers_576 : ∀ now fs tdl first,
    Ipv4DeadlineTrace deadline fs → (∀ a ∈ fs, a.1 ≤ now) → now < deadline fs →
    Ipv4FragmentsComplete (fs.map Prod.snd) tdl →
    (∀ f ∈ fs.map Prod.snd, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) →
    (∀ f ∈ fs.map Prod.snd, f.header.mf = true → f.payload.length % 8 = 0) →
    ¬ (0 ∈ fs.map (fun f => f.2.header.tos.toNat % 4) ∧
       3 ∈ fs.map (fun f => f.2.header.tos.toNat % 4)) →
    first ∈ fs.map Prod.snd → fragStart first = 0 →
    first.header.ihl.toNat * 4 + tdl ≤ ipv4MinReassembly → ∃ r, reasm now fs = some r

/- RFC text (verbatim):
RFC 791 3.2:
  An Example Reassembly Procedure

  For each datagram the buffer identifier is computed as the
  concatenation of the source, destination, protocol, and
  identification fields.  If this is a whole datagram (that is both
  the fragment offset and the more fragments  fields are zero), then
  any reassembly resources associated with this buffer identifier
  are released and the datagram is forwarded to the next step in
  datagram processing.

RFC 791 3.2:
  Procedure:

  (1)  BUFID <- source|destination|protocol|identification;
  (2)  IF FO = 0 AND MF = 0
  (3)     THEN IF buffer with BUFID is allocated
  (4)             THEN flush all reassembly for this BUFID;
  (5)          Submit datagram to next step; DONE.
  (6)     ELSE IF no buffer with BUFID is allocated
  (7)             THEN allocate reassembly resources
                       with BUFID;
                       TIMER <- TLB; TDL <- 0;
  (8)          put data from fragment into data buffer with
               BUFID from octet FO*8 to
                                   octet (TL-(IHL*4))+FO*8;
  (9)          set RCVBT bits from FO
                                  to FO+((TL-(IHL*4)+7)/8);
  (10)         IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)
  (11)         IF FO = 0 THEN put header in header buffer
  (12)         IF TDL # 0
  (13)          AND all RCVBT bits from 0
                                       to (TDL+7)/8 are set
  (14)            THEN TL <- TDL+(IHL*4)
  (15)                 Submit datagram to next step;
  (16)                 free all reassembly resources
                       for this BUFID; DONE.
  (17)         TIMER <- MAX(TIMER,TTL);
  (18)         give up until next fragment or timer expires;
  (19) timer expires: flush all reassembly with this BUFID; DONE.

RFC 6864 4.1:
  >> All devices that examine IPv4 headers MUST ignore the IPv4 ID
     field of atomic datagrams.
-/
/-- A whole datagram bypasses reassembly (RFC 791 3.2). Atomic datagrams must
not affect another datagram's reassembly state through their Identification
field (RFC 6864 4.1). For a non-atomic whole datagram, RFC 791's example permits
freeing matching buffers; preserving them is also allowed by the example's
non-normative status. -/
def Ipv4WholeProcessing (held : List Ipv4Datagram) (incoming delivered : Ipv4Datagram)
    (remaining : List Ipv4Datagram) : Prop :=
  Ipv4Whole incoming ∧ delivered = incoming ∧
  (remaining = held ∨ (¬ Ipv4Atomic incoming ∧ remaining = held.filter (fun f =>
     f.header.src ≠ incoming.header.src ∨ f.header.dst ≠ incoming.header.dst ∨
     f.header.protocol ≠ incoming.header.protocol ∨
     f.header.identification ≠ incoming.header.identification)))

/- RFC text (verbatim):
RFC 791 3.2:
  Identification

  The choice of the Identifier for a datagram is based on the need to
  provide a way to uniquely identify the fragments of a particular
  datagram.  The protocol module assembling fragments judges fragments
  to belong to the same datagram if they have the same source,
  destination, protocol, and Identifier.  Thus, the sender must choose
  the Identifier to be unique for this source, destination pair and
  protocol for the time the datagram (or any fragment of it) could be
  alive in the internet.

RFC 6864 4.3:
  >> Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
     values within one MDL for a given source address/destination
     address/protocol tuple.
-/
def Ipv4IdentificationUnique (lifetime : Nat) (sent : List (Nat × Ipv4Datagram)) : Prop :=
  lifetime > 0 ∧
  ∀ (i j t1 t2 : Nat) (d1 d2 : Ipv4Datagram), i ≠ j →
    sent[i]? = some (t1, d1) → sent[j]? = some (t2, d2) →
    ¬ Ipv4Atomic d1 → ¬ Ipv4Atomic d2 → t1 ≤ t2 → t2 < t1 + lifetime →
    ¬ SameIpv4Datagram d1 d2

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:
-/
/-- How the offending datagram arrived. Every rule about it is read from the
received octets themselves, so that it applies also to datagrams whose options
fail to decode (the ones the IPv4 receive rules answer with Parameter Problem). -/
structure Ipv4Arrival where
  /-- The offending datagram's octets as received, up to Total Length (all of
  them when Total Length is larger than what arrived). -/
  octets : Bytes
  /-- How the frame was addressed, as the link hands it up with the datagram
  (`StackBoundary.IpInput.ipv4`): "The classification of the packet's
  destination physical address as a Link Layer unicast, broadcast, or
  multicast" (RFC 1812 3.2), so an IPv4 unicast datagram in a link multicast
  frame is told apart from one in a unicast frame. -/
  link : StackBoundary.LinkCast
  /-- Whether the destination field is an IP broadcast address for the arrival
  network. -/
  dstIsBroadcast : Bool

/- RFC text (verbatim):
  None: this definition states no RFC rule (reads the link classification).
-/
/-- The frame was a link-layer broadcast. -/
def Ipv4Arrival.linkLayerBroadcast (a : Ipv4Arrival) : Bool := a.link == .broadcast

/- RFC text (verbatim):
  None: this definition states no RFC rule (reads the link classification).
-/
/-- The frame was a link-layer multicast. -/
def Ipv4Arrival.linkLayerMulticast (a : Ipv4Arrival) : Bool := a.link == .multicast

/- RFC text (verbatim):
RFC 792 Introduction:
  The ICMP messages typically report errors in the processing of
  datagrams.  To avoid the infinite regress of messages about messages
  etc., no ICMP messages are sent about ICMP messages.  Also ICMP
  messages are only sent about errors in handling fragment zero of
  fragemented datagrams.  (Fragment zero has the fragment offeset equal
  zero).

RFC 1122 3.2.2:
  NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
  ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/- RFC text (verbatim):
RFC 1812 4.2.3.1:
  (2) SHOULD silently discard on receipt (i.e., do not even deliver to
       applications in the router) any packet addressed to 0.0.0.0 or {
       <Network-prefix>, 0 }.  If these packets are not silently
       discarded, they MUST be treated as IP broadcasts (see Section
       [5.3.5]).
-/
/-- "An ICMP error message MUST NOT be sent as the result of receiving:" an ICMP
error message, or a datagram destined to an IP broadcast or IP multicast address,
or a datagram sent as a link-layer broadcast, or a non-initial fragment, or a
datagram whose source address does not define a single host -- e.g., a zero
address, a loopback address, a broadcast address, a multicast address, or a Class
E address (RFC 1122 3.2.2; RFC 792: "ICMP messages are only sent about errors in
handling fragment zero"; RFC 1122 3.3.6 / RFC 1812 4.2.3.1: 0.0.0.0 is an IP
broadcast). "THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE".
The fields are read from the received octets: the Protocol field (offset 9), the
first data octet (at IHL*4, the ICMP type), the Fragment Offset, and the source
and destination addresses. -/
def Icmp4ErrorForbidden (srcIsBroadcast : BitVec 32 → Prop) (a : Ipv4Arrival) : Prop :=
  let b := a.octets
  let src := BitVec.ofNat 32 (v4Src b)
  let dst := BitVec.ofNat 32 (v4Dst b)
  (v4Protocol b = 1 ∧ b.length > v4HeaderLen b ∧
    icmp4IsErrorType (byteAt b (v4HeaderLen b)) = true) ∨
  a.dstIsBroadcast = true ∨ v4IsMulticast dst ∨ v4IsLimitedBroadcast dst ∨
  v4IsThisNetwork dst ∨
  a.linkLayerBroadcast = true ∨
  v4FragmentOffset b ≠ 0 ∨
  v4IsThisNetwork src ∨ v4IsLoopback src ∨ srcIsBroadcast src ∨
  v4IsLimitedBroadcast src ∨ v4IsMulticast src ∨ v4IsClassE src

/- RFC text (verbatim):
RFC 1122 3.2.2:
  Every ICMP error message includes the Internet header and at
  least the first 8 data octets of the datagram that triggered
  the error; more than 8 octets MAY be sent; this header and data
  MUST be unchanged from the received datagram.
-/
/-- The quoted part of an error message: "Every ICMP error message includes the
Internet header and at least the first 8 data octets of the datagram that
triggered the error; more than 8 octets MAY be sent; this header and data MUST be
unchanged from the received datagram" (RFC 1122 3.2.2). `orig` is the offending
datagram's octets as received (up to Total Length). -/
def Icmp4Quote (orig : Bytes) (quote : Bytes) : Prop :=
  quote <+: orig ∧ quote.length ≥ min orig.length (v4HeaderLen orig + 8)

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1812 4.3.2.7:
  o A packet sent as a Link Layer broadcast or multicast, or
-/
/-- When the node must not send an ICMP error about arrival `a`. A host
applies the RFC 1122 3.2.2 list (`Icmp4ErrorForbidden`). A router's list
(RFC 1812 4.3.2.7: "An ICMP error message MUST NOT be sent as the result of
receiving: ... A packet sent as a Link Layer broadcast or multicast")
adds link-layer multicast; its other items are already in the host list. -/
def Icmp4ErrorSuppressed (isRouter : Bool) (srcIsBroadcast : BitVec 32 → Prop)
    (a : Ipv4Arrival) : Prop :=
  Icmp4ErrorForbidden srcIsBroadcast a ∨ (isRouter = true ∧ a.linkLayerMulticast = true)

/- RFC text (verbatim):
RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

RFC 1122 3.2.2:
  Every ICMP error message includes the Internet header and at
  least the first 8 data octets of the datagram that triggered
  the error; more than 8 octets MAY be sent; this header and data
  MUST be unchanged from the received datagram.
-/
/-- What the node that originates an ICMP error knows beyond the offending
datagram's octets. -/
structure Icmp4ErrorContext where
  /-- Router header-validation requirements apply when acting as a router
  (RFC 1812 5.2.2), rather than as a destination host, and so does the
  router's link-multicast suppression (RFC 1812 4.3.2.7,
  `Icmp4ErrorSuppressed`). -/
  isRouter : Bool := false
  /-- Broadcast addresses of any network, for the "source address does not define
  a single host" rule (RFC 1122 3.2.2). -/
  srcIsBroadcast : BitVec 32 → Prop
  /-- This node's addressing, for the rules that apply "in the destination host"
  (RFC 792, Destination Unreachable codes 2 and 3) and for the Redirect rule on
  source routes. -/
  host : Ipv4HostConfig
  /-- Transport protocols this host supports (RFC 1122 3.2.2.1, code 2: "when
  the designated transport protocol is not supported"). -/
  supportsProtocol : Nat → Bool
  /-- Addresses on the network the offending datagram arrived from (RFC 792
  Redirect: "If G2 and the host identified by the internet source address of the
  datagram are on the same network"). -/
  arrivalNetwork : BitVec 32 → Prop
  /-- This node's local rules require an option that the datagram lacks (RFC
  1122 3.2.2.5: "Code 1 = required option is missing"; "in use in the military
  community for a missing security option"). Which options are required is local
  policy, so the node states it. -/
  requiredOptionAbsent : Bytes → Prop

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Description

  If, according to the information in the gateway's routing tables,
  the network specified in the internet destination field of a
  datagram is unreachable, e.g., the distance to the network is
  infinity, the gateway may send a destination unreachable message
  to the internet source host of the datagram.  In addition, in some
  networks, the gateway may be able to determine if the internet
  destination host is unreachable.  Gateways in these networks may
  send destination unreachable messages to the source host when the
  destination host is unreachable.

RFC 792 Destination Unreachable Message:
  If, in the destination host, the IP module cannot deliver the
  datagram  because the indicated protocol module or process port is
  not active, the destination host may send a destination
  unreachable message to the source host.

RFC 792 Destination Unreachable Message:
  Codes 0, 1, 4, and 5 may be received from a gateway.  Codes 2 and
  3 may be received from a host.

RFC 792 Destination Unreachable Message:
  Another case is when a datagram must be fragmented to be forwarded
  by a gateway yet the Don't Fragment flag is on.  In this case the
  gateway must discard the datagram and may return a destination
  unreachable message.

RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".  To support the Path MTU Discovery
  technique specified in this memo, the router MUST include the MTU of
  that next-hop network in the low-order 16 bits of the ICMP header
  field that is labelled "unused" in the ICMP specification [7].  The
  high-order 16 bits remain unused, and MUST be set to zero.  Thus, the
  message has the following format:

RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 792 Parameter Problem Message:
  The pointer identifies the octet of the original datagram's header
  where the error was detected (it may be in the middle of an
  option).  For example, 1 indicates something is wrong with the
  Type of Service, and (if there are options present) 20 indicates
  something is wrong with the type code of the first option.

RFC 792 Parameter Problem Message:
  Description

  If the gateway or host processing a datagram finds a problem with
  the header parameters such that it cannot complete processing the
  datagram it must discard the datagram.  One potential source of
  such a problem is with incorrect arguments in an option.  The
  gateway or host may also notify the source host via the parameter
  problem message.  This message is only sent if the error caused
  the datagram to be discarded.
-/
/-- The message an ICMP error for `cause` about the offending octets `orig` must
be, and the conditions the octets must meet for that cause (the quote is checked
by `Icmp4ErrorResponse`):

* Codes 2 and 3 are sent by "the destination host" (RFC 792: "If, in the
  destination host, ... Codes 2 and 3 may be received from a host"): the datagram
  is destined for this host (`Ipv4DestinedForHost`). Code 2 needs its protocol to
  be unsupported; code 3 needs it to be supported (the transport is the one that
  cannot demultiplex). The invoking header is from an offset-zero packet,
  which may have More Fragments set: RFC 792 permits errors about fragment
  zero, and RFC 1122 3.2.2 requires the quoted header to remain unchanged.
  Reassembly does not turn that received fragment header into a whole-packet
  header. Completion before transport delivery is a separate reassembly duty.
* Code 4 needs DF set and a datagram larger than the next-hop MTU (RFC 792: "must
  be fragmented to be forwarded ... yet the Don't Fragment flag is on"), and
  carries that MTU in the Next-Hop MTU field (RFC 1191 4: "the router MUST include
  the MTU of that next-hop network in the low-order 16 bits"; "The high-order 16
  bits remain unused, and MUST be set to zero", which `Icmp4Encodes` checks). A
  link MTU is at least 68 (`ipv4MinMtu`) and fits the 16-bit field.
* Code 5 needs an incomplete Loose or Strict Source Route in the datagram.
* Time Exceeded code 0 needs the TTL to reach zero when decreased by this module
  (by at least one); code 1 needs the datagram to be fragment zero of a
  fragmented datagram (Fragment Offset 0, MF set; RFC 1122 3.3.2: "if fragment
  zero has been received").
* Parameter Problem code 0 carries the pointer that "identifies the octet of the
  original datagram's header where the error was detected" (RFC 792): for a header
  error, the pointer that error reports (`Ipv4Error.report`); an error with no
  Parameter Problem report (bad checksum and the like, which are silently
  discarded) cannot be the cause. For a timestamp overflow, the option's
  overflow/flag octet (option offset + 3), with the area full (pointer greater
  than length) and the overflow count already 15. Parameter Problem is "only sent
  if the error caused the datagram to be discarded" (RFC 792), which every one of
  these causes does.
* Parameter Problem code 1 has no pointer meaning (RFC 792 defines the pointer
  "If code = 0"), so its pointer octet is free.
* Redirect: the advised gateway and the datagram's source are both on the network
  the datagram arrived from (RFC 792), and "For datagrams with the IP source route
  options and the gateway address in the destination address field, a redirect
  message is not sent".
* The other Destination Unreachable codes are routing and policy facts of the
  node, with no condition on the octets.

No cause gives Source Quench: "A host MUST NOT send ICMP Source Quench messages"
(RFC 6633 3). -/
def Icmp4ErrorFor (ctx : Icmp4ErrorContext) (orig : Bytes) (cause : Icmp4Cause)
    (x : Icmp4Message) : Prop :=
  let dst := BitVec.ofNat 32 (v4Dst orig)
  let src := BitVec.ofNat 32 (v4Src orig)
  match cause with
  | .protocolUnreachable =>
    (∃ d, ipv4Meaning orig = some d ∧ Ipv4HostAccepts ctx.host true d ∧
      d.header.fragmentOffset = 0) ∧
    v4Protocol orig ≠ 1 ∧ ctx.supportsProtocol (v4Protocol orig) = false ∧
    ∃ q, x = .destinationUnreachable 2 none q
  | .portUnreachable =>
    (∃ d, ipv4Meaning orig = some d ∧ Ipv4HostAccepts ctx.host true d ∧
      d.header.fragmentOffset = 0) ∧
    ctx.supportsProtocol (v4Protocol orig) = true ∧
    ∃ q, x = .destinationUnreachable 3 none q
  | .fragNeeded mtu =>
    v4DF orig = true ∧ v4TotalLength orig > mtu ∧ ipv4MinMtu ≤ mtu ∧ mtu < 65536 ∧
    ∃ q, x = .destinationUnreachable 4 (some (BitVec.ofNat 16 mtu)) q
  | .sourceRouteFailed =>
    (∃ d, ipv4Meaning orig = some d ∧ Ipv4IncompleteSourceRoute d) ∧
    ∃ q, x = .destinationUnreachable 5 none q
  | .ttlExpired decrease =>
    1 ≤ decrease ∧ v4Ttl orig ≤ decrease ∧ ∃ q, x = .timeExceeded 0 q
  | .reassemblyTimeout =>
    v4FragmentOffset orig = 0 ∧ v4MF orig = true ∧ ∃ q, x = .timeExceeded 1 q
  | .headerError e =>
    Ipv4HasError orig e ∧
    match e.report with
    | .parameterProblem c p => ∃ q, x = .parameterProblem (BitVec.ofNat 8 c) (BitVec.ofNat 8 p) q
    | .silent => False
  | .timestampOverflow =>
    ∃ p len d, (p, RawOption.tlv 68 len d) ∈
        (frameIpv4Options 20 (slice orig 20 (v4HeaderLen orig - 20))).items ∧
      len ≥ 4 ∧ byteAt d 0 > len ∧ byteAt d 1 / 16 = 15 ∧
      ∃ q, x = .parameterProblem 0 (BitVec.ofNat 8 (p + 3)) q
  | .requiredOptionMissing =>
    ctx.requiredOptionAbsent orig ∧ ∃ p q, x = .parameterProblem 1 p q
  | .redirect c g =>
    c ≤ 3 ∧ ctx.arrivalNetwork g ∧ ctx.arrivalNetwork src ∧
    (∀ d, ipv4Meaning orig = some d →
      ¬ ((d.header.options.find? Ipv4Option.isSourceRoute).isSome ∧ ctx.host.ownAddress dst)) ∧
    ∃ q, x = .redirect (BitVec.ofNat 8 c) g q
  | c =>
    match c.unreachableCode with
    | some k => ∃ q, x = .destinationUnreachable (BitVec.ofNat 8 k) none q
    | none => False

/- RFC text (verbatim):
RFC 792 Destination Unreachable Message:
  Destination Address

  The source network and address from the original datagram's data.
-/
/-- An ICMP error datagram `out` about arrival `a`, for `cause`, carrying message
`x`: the offending header can be trusted (version 4, IHL at least 5, all of it
present, checksum verifies: a datagram failing these is silently discarded, RFC
1122 3.2.1.1, 3.2.1.2); it is not forbidden (`Icmp4ErrorSuppressed`, the host
list of `Icmp4ErrorForbidden` plus a router's link-multicast rule, which takes
precedence over every requirement to send); it goes to the offending datagram's
source as received ("The source network and address from the original datagram's
data"); the message is the one for the cause (`Icmp4ErrorFor`); and its quote is
correct. The restrictions, the destination, the cause's conditions and the quote
are all read from the received octets `a.octets`. -/
def Icmp4ErrorResponse (ctx : Icmp4ErrorContext) (a : Ipv4Arrival) (cause : Icmp4Cause)
    (out : Ipv4Datagram) (x : Icmp4Message) : Prop :=
  let orig := a.octets
  (V4HeaderTrusted orig ∨ (cause = .headerError .badIhl ∧ V4BadIhlReportable orig)) ∧
  (ctx.isRouter = true → v4TotalLength orig < v4HeaderLen orig →
    v4TotalLength orig ≥ 16 ∧ cause = .headerError .badTotalLength) ∧
  ¬ Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast a ∧
  ¬ ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst orig)) ∧
  ctx.host.ownAddress out.header.src ∧
  Ipv4HostMaySend ctx.host false true false out ∧
  Ipv4Whole out ∧
  (∃ b, Ipv4Encodes out b) ∧
  out.header.protocol.toNat = 1 ∧ out.header.dst = BitVec.ofNat 32 (v4Src orig) ∧
  Icmp4Encodes x out.payload ∧
  Icmp4ErrorFor ctx orig cause x ∧
  match x with
  | .destinationUnreachable _ _ q | .redirect _ _ q | .timeExceeded _ q
  | .parameterProblem _ _ q => Icmp4Quote orig q
  | _ => False

/- RFC text (verbatim):
RFC 1191 4:
  When a router is unable to forward a datagram because it exceeds the
  MTU of the next-hop network and its Don't Fragment bit is set, the
  router is required to return an ICMP Destination Unreachable message
  to the source of the datagram, with the Code indicating
  "fragmentation needed and DF set".  To support the Path MTU Discovery
  technique specified in this memo, the router MUST include the MTU of
  that next-hop network in the low-order 16 bits of the ICMP header
  field that is labelled "unused" in the ICMP specification [7].  The
  high-order 16 bits remain unused, and MUST be set to zero.  Thus, the
  message has the following format:

RFC 1122 3.2.2:
  An ICMP error message MUST NOT be sent as the result of
  receiving:

  *    an ICMP error message, or

  *    a datagram destined to an IP broadcast or IP multicast
       address, or

  *    a datagram sent as a link-layer broadcast, or

  *    a non-initial fragment, or

  *    a datagram whose source address does not define a single
       host -- e.g., a zero address, a loopback address, a
       broadcast address, a multicast address, or a Class E
       address.

  NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
  ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/-- A router that discards a datagram because it has DF set and is larger than the
next-hop MTU (`Ipv4MustNotFragment`): "the router is required to return an ICMP
Destination Unreachable message to the source of the datagram, with the Code
indicating "fragmentation needed and DF set"" (RFC 1191 4, which makes RFC 792's
"may return" a requirement for routers that support Path MTU Discovery, the
technique RFC 1191 specifies). `report` is the error datagram and message sent,
or `none`. It must be sent unless the RFC 1122 3.2.2 restrictions forbid it
(including a destination that is a directed broadcast on `ctx.host`), which
"TAKE PRECEDENCE OVER ANY REQUIREMENT ELSEWHERE"; then it must not be. -/
def Ipv4DfDiscardReport (ctx : Icmp4ErrorContext) (a : Ipv4Arrival) (mtu : Nat)
    (report : Option (Ipv4Datagram × Icmp4Message)) : Prop :=
  match report with
  | some (out, x) => Icmp4ErrorResponse ctx a (.fragNeeded mtu) out x
  | none => ¬ V4HeaderTrusted a.octets ∨
      Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast a ∨
      ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst a.octets))

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a reassembly timeout.  The reassembly timeout
  value SHOULD be a fixed value, not set from the remaining TTL.
  It is recommended that the value lie between 60 seconds and 120
  seconds.  If this timeout expires, the partially-reassembled
  datagram MUST be discarded and an ICMP Time Exceeded message
  sent to the source host (if fragment zero has been received).

RFC 1122 3.2.2:
  NOTE: THESE RESTRICTIONS TAKE PRECEDENCE OVER ANY REQUIREMENT
  ELSEWHERE IN THIS DOCUMENT FOR SENDING ICMP ERROR MESSAGES.
-/
/-- When the reassembly timeout expires (RFC 1122 3.3.2): "the
partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded
message sent to the source host (if fragment zero has been received)". `fs` are
the discarded fragments as they arrived; `report` is the fragment the Time
Exceeded code 1 is about, with the datagram and message sent, or `none`.

The RFC 1122 3.2.2 restrictions "TAKE PRECEDENCE OVER ANY REQUIREMENT
ELSEWHERE": a Time Exceeded about a fragment zero that carries an ICMP error, that
was sent to a broadcast (including a directed broadcast on `ctx.host`) or
multicast address or as a link-layer broadcast, or whose source does not define
a single host, or, at a router, that was sent as a link-layer multicast
(RFC 1812 4.3.2.7), must not be sent (`Icmp4ErrorResponse` includes
`¬ Icmp4ErrorSuppressed` and `¬ ctx.host.directedBroadcast`). So a report is
sent about a received fragment zero, and one must be sent exactly when some
received fragment zero is not forbidden. -/
def Ipv4ReassemblyTimeoutReport (ctx : Icmp4ErrorContext) (fs : List Ipv4Arrival)
    (report : Option (Ipv4Arrival × Ipv4Datagram × Icmp4Message)) : Prop :=
  match report with
  | some (f, out, x) => f ∈ fs ∧ Icmp4ErrorResponse ctx f .reassemblyTimeout out x
  | none =>
    ∀ f ∈ fs, V4HeaderTrusted f.octets → v4FragmentOffset f.octets = 0 → v4MF f.octets = true →
      Icmp4ErrorSuppressed ctx.isRouter ctx.srcIsBroadcast f ∨
      ctx.host.directedBroadcast (BitVec.ofNat 32 (v4Dst f.octets))

/-! ## ICMP receive actions (RFC 792, RFC 1122 3.2.2.x) -/

/- RFC text (verbatim):
RFC 1122 3.2.2:
  If an ICMP message of unknown type is received, it MUST be
  silently discarded.

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.  A transport protocol
  that has its own mechanism for notifying the sender that a
  port is unreachable (e.g., TCP, which sends RST segments)
  MUST nevertheless accept an ICMP Port Unreachable for the
  same purpose.
-/
/-- What a host does with a received, accepted ICMP message. -/
inductive Icmp4Action where
  | discard
  /-- Pass to the transport protocol named in the quoted header ("the IP protocol
  number MUST be extracted from the original header and used to select the
  appropriate transport protocol entity", RFC 1122 3.2.2). -/
  | toTransport (protocol : Nat) (x : Icmp4Message)
  /-- Pass to the ICMP user interface (Echo Reply, RFC 1122 3.2.2.6). -/
  | toIcmpUser (x : Icmp4Message)
  /-- Internal handling of a reply to an Echo originated by the IP layer,
  exempt from user-interface delivery (RFC 1122 3.2.2.6). -/
  | toIpEcho (x : Icmp4Message)
  /-- Send this reply. -/
  | reply (out : Ipv4Datagram)
  /-- Update routing (Redirect, RFC 1122 3.2.2.2). -/
  | updateRoute (dst gateway : BitVec 32) (hostRedirect : Bool)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 792 Echo or Echo Reply Message:
  Addresses

  The address of the source in an echo message will be the
  destination of the echo reply message.  To form an echo reply
  message, the source and destination addresses are simply reversed,
  the type code changed to 0, and the checksum recomputed.

RFC 792 Echo or Echo Reply Message:
  Description

  The data received in the echo message must be returned in the echo
  reply message.

RFC 792 Echo or Echo Reply Message:
  The identifier and sequence number may be used by the echo sender
  to aid in matching the replies with the echo requests.  For
  example, the identifier might be used like a port in TCP or UDP to
  identify a session, and the sequence number might be incremented
  on each echo request sent.  The echoer returns these same values
  in the echo reply.

RFC 1122 3.2.2.6:
  The IP source address in an ICMP Echo Reply MUST be the same
  as the specific-destination address (defined in Section
  3.2.1.3) of the corresponding ICMP Echo Request message.

RFC 1122 3.2.2.6:
  If a Source Route option is received in an ICMP Echo
  Request, the return route MUST be reversed and used as a
  Source Route option for the Echo Reply message.

RFC 1122 3.2.2.6:
  Data received in an ICMP Echo Request MUST be entirely
  included in the resulting Echo Reply.  However, if sending
  the Echo Reply requires intentional fragmentation that is
  not implemented, the datagram MUST be truncated to maximum
  transmission size (see Section 3.3.3) and sent.
-/
/- RFC text (verbatim):
RFC 1122 3.2.1.3:
  (a)  { 0, 0 }

       This host on this network.  MUST NOT be sent, except as
       a source address as part of an initialization procedure
       by which the host learns its own IP address.

       See also Section 3.3.6 for a non-standard use of {0,0}.

  (b)  { 0, <Host-number> }

       Specified host on this network.  It MUST NOT be sent,
       except as a source address as part of an initialization
       procedure by which the host learns its full IP address.

RFC 1122 3.2.1.3:
  (g)  { 127, <any> }

       Internal host loopback address.  Addresses of this form
       MUST NOT appear outside a host.
-/
/-- The first-hop destination of an IPv4 reply under `ReturnRouteRule`: the
first hop of the reversed completed source route when one is present, else the
request's source address. -/
def v4ReplyTarget (req : Ipv4Datagram) : BitVec 32 :=
  match req.header.options.find? Ipv4Option.isSourceRoute with
  | some (.looseSourceRoute _ route) | some (.strictSourceRoute _ route) =>
    match route.reverse with
    | hop :: _ => hop
    | [] => req.header.src
  | _ => req.header.src

/-- A reply target that RFC 1122 3.2.1.3 forbids sending an IPv4 reply to:
this-network (`0/8`), loopback (`127/8`), broadcast, multicast, or Class E. -/
def v4ReplyTargetForbidden (host : Ipv4HostConfig) (dst : BitVec 32) : Prop :=
  v4IsThisNetwork dst ∨ v4IsLoopback dst ∨ v4IsLimitedBroadcast dst ∨
  host.directedBroadcast dst ∨ v4IsMulticast dst ∨ v4IsClassE dst

/-- The Echo Reply to an Echo: "the source and destination addresses are simply
reversed, the type code changed to 0, and the checksum recomputed"; "The data
received in the echo message must be returned in the echo reply message"; "The
echoer returns these same values" of identifier and sequence. RFC 1122 3.2.2.6:
the reply's source "MUST be the same as the specific-destination address"
(`specific`); "If a Source Route option is received in an ICMP Echo Request, the
return route MUST be reversed and used as a Source Route option for the Echo
Reply message" (the reply then goes to the first hop of the return route, with
pointer 4). "Data received in an ICMP Echo Request MUST be entirely included in
the resulting Echo Reply. However, if sending the Echo Reply requires intentional
fragmentation that is not implemented, the datagram MUST be truncated to maximum
transmission size (see Section 3.3.3) and sent": `emtuS` is `some n` when this host
does not fragment and may send at most `n` octets, `none` when it fragments. -/
def EchoReplyFor (specific : BitVec 32) (emtuS : Option Nat) (req : Ipv4Datagram)
    (out : Ipv4Datagram) : Prop :=
  (∃ b, Ipv4Encodes out b) ∧
  Ipv4Whole out ∧
  out.header.ttl.toNat > 0 ∧
  ¬ v4IsThisNetwork req.header.src ∧ ¬ v4IsThisNetwork out.header.dst ∧
  ¬ v4IsLoopback out.header.dst ∧ ¬ v4IsLimitedBroadcast out.header.dst ∧
  ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst ∧
  ∃ c id sq data data', icmp4Meaning req.payload = some (.echo c id sq data) ∧
    out.header.src = specific ∧ out.header.protocol.toNat = 1 ∧
    Icmp4Encodes (.echoReply 0 id sq data') out.payload ∧
    (match emtuS with
     | none => data' = data
     | some n =>
       if out.header.ihl.toNat * 4 + 8 + data.length ≤ n then data' = data
       else data' <+: data ∧ out.header.totalLength.toNat = n) ∧
    ReturnRouteRule req out

/- RFC text (verbatim):
RFC 792 Timestamp or Timestamp Reply Message:
  Description

  The data received (a timestamp) in the message is returned in the
  reply together with an additional timestamp.  The timestamp is 32
  bits of milliseconds since midnight UT.  One use of these
  timestamps is described by Mills [5].

RFC 1122 3.2.2.8:
  o    The IP source address in an ICMP Timestamp Reply MUST
       be the same as the specific-destination address of the
       corresponding Timestamp Request message.
-/
/-- The Timestamp Reply: addresses reversed, type 14, "The data received (a
timestamp) in the message is returned in the reply together with an additional
timestamp": originate copied, receive and transmit stamped by this host (each a
`TimestampValue`), identifier and sequence returned. Each stamped time is a
standard value of the operator-set clock when it is taken (`receivedClock`,
`transmittedClock`; `StandardTime`, RFC 1122 3.2.2.8(a), (b)). RFC 1122
3.2.2.8: "The IP source address in an ICMP Timestamp Reply MUST be the same as
the specific-destination address of the corresponding Timestamp Request
message"; if a Source-route option is received in an ICMP Timestamp Request,
"the return route MUST be reversed and used as a Source Route option for the
Timestamp Reply message" (`ReturnRouteRule`). -/
def TimestampReplyFor (specific : BitVec 32) (receivedAt transmittedAt : Option Nat)
    (receivedClock transmittedClock : Nat) (req : Ipv4Datagram)
    (out : Ipv4Datagram) : Prop :=
  (∃ b, Ipv4Encodes out b) ∧
  Ipv4Whole out ∧
  out.header.ttl.toNat > 0 ∧
  ¬ v4IsThisNetwork req.header.src ∧ ¬ v4IsThisNetwork out.header.dst ∧
  ¬ v4IsLoopback out.header.dst ∧ ¬ v4IsLimitedBroadcast out.header.dst ∧
  ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst ∧
  StandardTime receivedClock receivedAt ∧ StandardTime transmittedClock transmittedAt ∧
  ∃ c id sq o r t, icmp4Meaning req.payload = some (.timestamp c id sq o r t) ∧
    ∃ r' t', TimestampValue receivedAt r' ∧ TimestampValue transmittedAt t' ∧
      out.header.src = specific ∧ ReturnRouteRule req out ∧
      out.header.protocol.toNat = 1 ∧
      Icmp4Encodes (.timestampReply 0 id sq o r' t') out.payload

/- RFC text (verbatim):
RFC 792 Information Request or Information Reply Message:
  Description

  This message may be sent with the source network in the IP header
  source and destination address fields zero (which means "this"
  network).  The replying IP module should send the reply with the
  addresses fully specified.  This message is a way for a host to
  find out the number of the network it is on.
-/
/-- Fill a zero network number using this interface's classful network number
for the historical Information Reply (RFC 792, Information Request/Reply;
RFC 791 3.2, Addressing). Already specified addresses remain unchanged. -/
def informationReplyDestination (iface source : BitVec 32) : BitVec 32 :=
  let hostRange := if iface.toNat < 2 ^ 31 then 2 ^ 24
                   else if iface.toNat < 3 * 2 ^ 30 then 2 ^ 16 else 2 ^ 8
  if source.toNat < hostRange then
    BitVec.ofNat 32 (iface.toNat / hostRange * hostRange + source.toNat)
  else source

/- RFC text (verbatim):
RFC 1122 3.2.2.6:
  Every host MUST implement an ICMP Echo server function that
  receives Echo Requests and sends corresponding Echo Replies.
  A host SHOULD also implement an application-layer interface
  for sending an Echo Request and receiving an Echo Reply, for
  diagnostic purposes.

RFC 1122 3.2.2.6:
  An ICMP Echo Request destined to an IP broadcast or IP
  multicast address MAY be silently discarded.

RFC 1122 3.2.2.6:
  Echo Reply messages MUST be passed to the ICMP user
  interface, unless the corresponding Echo Request originated
  in the IP layer.

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.  A transport protocol
  that has its own mechanism for notifying the sender that a
  port is unreachable (e.g., TCP, which sends RST segments)
  MUST nevertheless accept an ICMP Port Unreachable for the
  same purpose.

RFC 6633 3:
  If a Source Quench message is received, the IP layer MAY silently
  discard it.

RFC 6633 3:
  TCP MUST silently discard any received ICMP Source Quench
  messages.

RFC 6633 6:
  If a Source Quench message is received by any other transport-
  protocol instance, it MUST be silently ignored.

RFC 1122 3.2.2.2:
  A host receiving a Redirect message MUST update its routing
  information accordingly.  Every host MUST be prepared to
  accept both Host and Network Redirects and to process them
  as described in Section 3.3.1.2 below.

RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).

RFC 1122 3.2.2.8:
  A host MAY implement Timestamp and Timestamp Reply.  If they
  are implemented, the following rules MUST be followed.
  o    The ICMP Timestamp server function returns a Timestamp
       Reply to every Timestamp message that is received.  If
       this function is implemented, it SHOULD be designed for
       minimum variability in delay (e.g., implemented in the
       kernel to avoid delay in scheduling a user process).

RFC 1122 3.2.2.7:
  A host SHOULD NOT implement these messages.

RFC 1122 3.2.1.1:
  A datagram whose version number is not 4 MUST be silently
  discarded.
-/
/-- The allowed actions for a received ICMP message `x` in datagram `d`, at a host
whose specific-destination address for `d` is `specific`.

* Echo: "Every host MUST implement an ICMP Echo server function"; "An ICMP Echo
  Request destined to an IP broadcast or IP multicast address MAY be silently
  discarded".
* Echo Reply: "MUST be passed to the ICMP user interface".
* Destination Unreachable, Time Exceeded, Parameter Problem: "MUST be reported
  to the transport layer" (RFC 1122 3.2.2.1, 3.2.2.4, 3.2.2.5), when the quoted header
  names the protocol.
* Source Quench: RFC 6633 3 replaces the RFC 1122 3.2.2.3 report rule: "If a
  Source Quench message is received, the IP layer MAY silently discard it." (RFC 6633 3) So
  discard, or pass it to the transport named in the quote. A transport that gets
  it "MUST silently discard" it (TCP, RFC 6633 3; UDP, DCCP, SCTP, section 5; any
  other transport "MUST be silently ignored", RFC 6633 section 6): it changes no
  transport state.
* Redirect (RFC 1122 3.2.2.2): "MUST update its routing information"; it "SHOULD be silently
  discarded if the new gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived ... or if the source of the
  Redirect is not the current first-hop gateway" (the arrival network and
  current routing table determine this). Codes 0
  and 2 are network redirects, 1 and 3 host redirects; "Every host MUST be
  prepared to accept both Host and Network Redirects".
* Timestamp: "A host MAY implement Timestamp and Timestamp Reply. If they are
  implemented ... returns a Timestamp Reply to every Timestamp message".
  Implementation support is a fixed node setting, not a per-request choice.
* Timestamp Reply: to the ICMP user.
* Information Request / Reply: "A host SHOULD NOT implement these messages":
  discard, or reply with the addresses filled in.
* Unknown type: "MUST be silently discarded".
* A message that breaks a may-reject rule may instead be rejected by the decoder
  (`Icmp4ReceiverContract`). -/
def Icmp4AllowedAction (host : Ipv4HostConfig) (onArrivalNetwork : BitVec 32 → Prop)
    (isCurrentGateway : BitVec 32 → BitVec 32 → Prop) (specific : BitVec 32) (emtuS : Option Nat)
    (receivedAt transmittedAt : Option Nat) (receivedClock transmittedClock : Nat)
    (timestampImplemented : Bool)
    (ipEchoRequests : List (BitVec 16 × BitVec 16 × BitVec 32))
    (d : Ipv4Datagram) (x : Icmp4Message) (act : Icmp4Action) : Prop :=
  let dstIsBroadcastOrMulticast := v4IsLimitedBroadcast d.header.dst ∨
    v4IsZeroBroadcast d.header.dst ∨
    host.directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
  ((∃ a, host.ownAddress a) → host.ownAddress specific) ∧
  (¬ dstIsBroadcastOrMulticast ∧ ¬ v4IsThisNetwork d.header.dst → specific = d.header.dst) ∧
  icmp4Meaning d.payload = some x ∧
  match x with
  | .echo .. =>
    (∃ out, act = .reply out ∧ Ipv4HostMaySend host false true false out ∧
      ¬ host.directedBroadcast out.header.dst ∧ EchoReplyFor specific emtuS d out) ∨
    (act = .discard ∧ (dstIsBroadcastOrMulticast ∨ v4IsThisNetwork d.header.src ∨
      v4ReplyTargetForbidden host (v4ReplyTarget d)))
  | .echoReply _ id sq _ => act = .toIcmpUser x ∨
    ((id, sq, d.header.src) ∈ ipEchoRequests ∧ act = .toIpEcho x)
  | .destinationUnreachable _ _ q | .timeExceeded _ q
  | .parameterProblem _ _ q =>
    match deliveredQuotedProtocol4 q with
    | some p => act = .toTransport p x
    | none => act = .discard
  | .sourceQuench _ q =>
    act = .discard ∨ (∃ p, quotedProtocol q = some p ∧ act = .toTransport p x)
  | .redirect c g q =>
    (c.toNat ≤ 3 ∧ quotedProtocol q ≠ none ∧
      act = .updateRoute (BitVec.ofNat 32 (v4Dst q)) g (c.toNat = 1 ∨ c.toNat = 3)) ∨
    ((¬ onArrivalNetwork g ∨
      ¬ isCurrentGateway (BitVec.ofNat 32 (v4Dst q)) d.header.src) ∧ act = .discard) ∨
    ((quotedProtocol q = none ∨ c.toNat > 3) ∧ act = .discard)
  | .timestamp .. =>
    (timestampImplemented = true ∧ ∃ out, act = .reply out ∧
      Ipv4HostMaySend host false true false out ∧ ¬ host.directedBroadcast out.header.dst ∧
      TimestampReplyFor specific receivedAt transmittedAt receivedClock transmittedClock d out) ∨
    (act = .discard ∧ (timestampImplemented = false ∨ dstIsBroadcastOrMulticast ∨
      v4IsThisNetwork d.header.src ∨ v4ReplyTargetForbidden host (v4ReplyTarget d)))
  | .timestampReply .. => act = .toIcmpUser x
  | .informationRequest _ id sq =>
    act = .discard ∨
    (host.ownAddress specific ∧ ∃ out, act = .reply out ∧ out.header.src = specific ∧
      out.header.dst = informationReplyDestination specific d.header.src ∧
      out.header.protocol.toNat = 1 ∧ out.header.ttl.toNat > 0 ∧
      Ipv4Whole out ∧
      (∃ b, Ipv4Encodes out b) ∧
      Icmp4Encodes (.informationReply 0 id sq) out.payload)
  | .informationReply .. => act = .discard ∨ act = .toIcmpUser x
  | .unknown .. => act = .discard

/- RFC text (verbatim):
RFC 8200 4.2:
  01 - discard the packet.

  10 - discard the packet and, regardless of whether or not the
       packet's Destination Address was a multicast address, send an
       ICMP Parameter Problem, Code 2, message to the packet's
       Source Address, pointing to the unrecognized Option Type.

RFC 8200 4.2:
  11 - discard the packet and, only if the packet's Destination
       Address was not a multicast address, send an ICMP Parameter
       Problem, Code 2, message to the packet's Source Address,
       pointing to the unrecognized Option Type.

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 4443 2.4:
  NOTE: THE RESTRICTIONS UNDER (e) AND (f) ABOVE TAKE PRECEDENCE OVER
  ANY REQUIREMENT ELSEWHERE IN THIS DOCUMENT FOR ORIGINATING ICMP ERROR
  MESSAGES.
-/
/-- Allowed reports. The option action bits make the ICMPv6 message part of the
required action: 10 "regardless of whether or not the packet's Destination
Address was a multicast address, send an ICMP Parameter Problem, Code 2", 11
"only if the packet's Destination Address was not a multicast address" (RFC 8200
4.2); action 01 sends nothing. Unrecognized Routing Type with Segments Left
non-zero: "must discard the packet and send" (RFC 8200 4.4). Every other report
is a SHOULD (RFC 8200 4, 4.5; RFC 4443 3.4) and may be omitted. All are subject to
the rate limit and the restrictions of RFC 4443 2.4 (e), (f), which "TAKE
PRECEDENCE" (`Icmp6ErrorForbidden`, `Icmp6RateLimited`). -/
def Ipv6Error.AllowedReport (dstMulticast : Bool) (e : Ipv6Error) (r : ErrorReport) : Prop :=
  match e with
  | .optionUnrecognized _ 2 => r = e.report
  | .optionUnrecognized _ 3 => if dstMulticast then r = .silent else r = e.report
  | .optionUnrecognized _ _ => r = .silent
  | .routingUnrecognized _ => if dstMulticast then r = .silent else r = e.report
  | .jumboMalformed _ => if dstMulticast then r = .silent else r = e.report
  | _ => r = .silent ∨ r = e.report

/-! ## IPv6 options (RFC 8200 4.2) -/

/-!
| Requirement | Definition | Source |
| --- | --- | --- |
| Router Alert lengths, copied flag, alignment | `decodeIpv4Option`, `walkOptions` | RFC 2113 section 2.1; RFC 2711 section 2.1 |
| At most one IPv6 Router Alert per Hop-by-Hop header | `Ipv6Encodes` | RFC 2711 section 2.1 |
| Hosts/final recipients and unknown values ignore Router Alert | `Ipv4RouterAlertAction`, `Ipv6RouterAlertAction` | RFC 2113 section 2.2; RFC 2711 section 2.2 |
| Jumbo type, length, alignment, zero base length | `walkOptions` | RFC 2675 sections 2-3 |
| Zero base length requires Jumbo in Hop-by-Hop | `ipv6Walk` | RFC 2675 section 3 |
| Jumbo payload length governs actual packet bounds | `v6PacketPayloadLength` | RFC 2675 section 3 |
| Jumbo and Fragment cannot coexist | `walkChain`, `Ipv6Split` | RFC 2675 section 3 |
| Jumbo errors report exact pointers, except multicast | `Ipv6Error.AllowedReport` | RFC 2675 section 3 |
| UDP zero length and actual checksum length | `ipv6ReceivedPseudoHeader`, `Ipv6UdpDefaultSendChecksum` | RFC 2675 section 4 |
| TCP MSS and urgent-pointer adaptations | `JumboTcpMssSent`, `JumboTcpMssReceived`, `JumboTcpUrgentSend`, `jumboTcpUrgentReceived` | RFC 2675 section 5 |
-/

/- RFC text (verbatim):
RFC 2711 2.2:
  The option indicates that the contents of the datagram may be
  interesting to the router.  The router's interest and the actions
  taken by employing Router Alert MUST be specified in the RFC of the
  protocol that mandates or allows the use of Router Alert.

RFC 2711 2.2:
  Routers that recognize the option will examine datagrams carrying it
  more closely to determine whether or not further processing is
  necessary.  The router only needs to parse the packet in sufficient
  detail to decide whether the packet contains something of interest.
  The value field can be used by an implementation to speed processing
  of the datagram within the transit router.
-/
/-- RFC 2711 section 2.2: the final recipient ignores Router Alert, as does a
transit router that does not recognize its value. The interested protocol owns
the subsequent inspection; its definition mandates Router Alert origination
(section 3). Section 4.0 lets a transit router limit the option's use "by rate
or other means" (a MAY); that limit is not stated here. -/
def Ipv6RouterAlertAction (finalDestination recognizesValue : Bool) (inspect : Bool) : Prop :=
  inspect = (!finalDestination && recognizesValue)

/- RFC text (verbatim):
RFC 4443 2.2:
  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.

RFC 4443 2.2:
  - a multicast group address,
  - an anycast address implemented by the node, or
  - a unicast address that does not belong to the node

RFC 4291 2.8:
  o Multicast addresses of all other groups to which the node
    belongs.
-/
/-- The node's own addresses. RFC 4443 2.2 tells "one of the node's unicast
addresses" apart from "an anycast address implemented by the node", although
anycast addresses are taken from the unicast space (RFC 4291 2.6); so the node
says which of its addresses are anycast. -/
structure Ipv6NodeAddresses where
  /-- Unicast-space addresses assigned to the node, on any interface (anycast
  ones included; the loopback address is not listed here). -/
  ownUnicast : BitVec 128 → Prop
  /-- Those addresses on the interface the packet arrived on. -/
  ownUnicastOnIface : BitVec 128 → Prop
  /-- The anycast addresses the node implements. -/
  ownAnycast : BitVec 128 → Prop
  /-- Multicast groups the node has joined on the interface the packet arrived on
  ("Multicast addresses of all other groups to which the node belongs", 2.8). -/
  memberOf : BitVec 128 → Prop

/- RFC text (verbatim):
RFC 4291 2.8:
  A host is required to recognize the following addresses as
  identifying itself:

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.

RFC 4291 2.5.2:
  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
  source address of unspecified must never be forwarded by an IPv6
  router.

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.
-/
/-- The packet is for this node: its destination is one of the addresses "A host
is required to recognize ... as identifying itself" (RFC 4291 2.8): its unicast and
anycast addresses, the loopback address, the All-Nodes multicast addresses, the
Solicited-Node multicast address of each of its unicast and anycast addresses on
the arrival interface, and the multicast groups it belongs to. Excluded:

* "A packet received on an interface with a destination address of loopback must
  be dropped" (2.5.3): with `arrivedFromNetwork`, a loopback destination is not
  this node.
* "The unspecified address must not be used as the destination address of IPv6
  packets" (2.5.2), and it "must never be assigned to any node".
* "Nodes must not originate a packet to a multicast address whose scop field
  contains the reserved value 0; if such a packet is received, it must be
  silently dropped" (2.7). -/
def Ipv6DestinedForNode (n : Ipv6NodeAddresses) (arrivedFromNetwork : Bool) (dst : BitVec 128) : Prop :=
  let a := dst.toNat
  a ≠ v6Unspecified ∧
  ¬ (arrivedFromNetwork = true ∧ a = v6Loopback) ∧
  ¬ (v6IsMulticast a = true ∧ v6MulticastScope a = 0) ∧
  (n.ownUnicast dst ∨ a = v6Loopback ∨
   (v6IsMulticast a = true ∧
     (n.memberOf dst ∨ v6IsAllNodes a ∨
      ∃ u, n.ownUnicastOnIface u ∧ a = v6SolicitedNode u.toNat)))

/- RFC text (verbatim):
RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.
-/
/-- The source address breaks a rule on senders, so a receiver may discard the
packet: "Multicast addresses must not be used as source addresses in IPv6
packets" (2.7), and "The loopback address must not be used as the source address
in IPv6 packets that are sent outside of a single node" (2.5.3), so a loopback
source on a packet that arrived from a network. These are rules on the sender
with no discard rule for the receiver, so they are may-discard (as with the
may-reject rules of the receive contracts). The unspecified source is allowed: it
is used "in the Source Address field of any IPv6 packets sent by an initializing
host before it has learned its own address" (2.5.2). -/
def Ipv6SourceInvalid (arrivedFromNetwork : Bool) (src : BitVec 128) : Prop :=
  v6IsMulticast src.toNat = true ∨ (arrivedFromNetwork = true ∧ src.toNat = v6Loopback)

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
/-- The node's delivery decision for a decoded packet (`deliver = true`: the
packet is processed as addressed to this node, its extension headers and upper
layer; `false`: discarded). Only a packet for this node is delivered (RFC 8200 4:
extension headers "are not processed, inserted, or deleted by any node along a packet's delivery path,
until the packet reaches the node (or each of the set of nodes, in the case of
multicast) identified in the Destination Address field" (RFC 8200 4; RFC 4291 2.5.3 and 2.7
for the dropped destinations). A packet for this node may be discarded only when
its source breaks a sender rule (`Ipv6SourceInvalid`). Hop Limit plays no part
(RFC 8200 3: the destination "should process the packet normally"). -/
def Ipv6HostDelivery (n : Ipv6NodeAddresses) (arrivedFromNetwork : Bool) (h : Ipv6Header)
    (deliver : Bool) : Prop :=
  if deliver then Ipv6DestinedForNode n arrivedFromNetwork h.dst
  else ¬ Ipv6DestinedForNode n arrivedFromNetwork h.dst ∨ Ipv6SourceInvalid arrivedFromNetwork h.src

/- RFC text (verbatim):
RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.

RFC 4291 2.5.3:
  The unicast address 0:0:0:0:0:0:0:1 is called the loopback address.
  It may be used by a node to send an IPv6 packet to itself.  It must
  not be assigned to any physical interface.  It is treated as having
  Link-Local scope, and may be thought of as the Link-Local unicast
  address of a virtual interface (typically called the "loopback
  interface") to an imaginary link that goes nowhere.

RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.5.2:
  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
  source address of unspecified must never be forwarded by an IPv6
  router.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.
-/
/-- Address rules for a packet this node originates, handed to an interface
(`toNetwork = true`) or looped back inside the node (`false`):

* The source is "the originator of the packet" (RFC 8200 3): one of this node's
  addresses; or the unspecified address, used by "an initializing host before it
  has learned its own address" (RFC 4291 2.5.2); or, inside the node, the loopback address
  ("It may be used by a node to send an IPv6 packet to itself", RFC 4291 2.5.3).
* "Multicast addresses must not be used as source addresses" (RFC 4291 2.7).
* "The unspecified address must not be used as the destination address" (RFC 4291 2.5.2).
* "Nodes must not originate a packet to a multicast address whose scop field
  contains the reserved value 0" (RFC 4291 2.7).
* "The loopback address must not be used as the source address in IPv6 packets
  that are sent outside of a single node. An IPv6 packet with a destination
  address of loopback must never be sent outside of a single node" (RFC 4291 2.5.3).
* "Nodes should not originate a packet to a multicast address whose scop field
  contains the reserved value F" (RFC 4291 2.7) is a "should", so not part of this predicate. -/
def Ipv6NodeMaySend (n : Ipv6NodeAddresses) (toNetwork : Bool) (h : Ipv6Header) : Prop :=
  let s := h.src.toNat
  let d := h.dst.toNat
  (n.ownUnicast h.src ∨ s = v6Unspecified ∨ (toNetwork = false ∧ s = v6Loopback)) ∧
  v6IsMulticast s = false ∧
  d ≠ v6Unspecified ∧
  ¬ (v6IsMulticast d = true ∧ v6MulticastScope d = 0) ∧
  (toNetwork = true → s ≠ v6Loopback ∧ d ≠ v6Loopback)

/- RFC text (verbatim):
RFC 8200 4.2:
  The Pad1 option is used to insert 1 octet of padding into the
  Options area of a header.  If more than one octet of padding is
  required, the PadN option, described next, should be used, rather
  than multiple Pad1 options.
-/
/-- RFC 8200 4.2: "The Pad1 option is used to insert 1 octet of padding into
the Options area of a header. If more than one octet of padding is required,
the PadN option, described next, should be used, rather than multiple Pad1
options." So in an options area a sender writes, no Pad1 follows a Pad1. A
SHOULD on the sender: a receiver accepts any run of Pad1 (`walkOptions`). -/
def Ipv6PaddingPreferred (options : List Ipv6Option) : Prop :=
  ∀ i : Nat, options[i]? = some .pad1 → options[i + 1]? ≠ some .pad1

/- RFC text (verbatim):
RFC 8200 4.2:
  The Pad1 option is used to insert 1 octet of padding into the
  Options area of a header.  If more than one octet of padding is
  required, the PadN option, described next, should be used, rather
  than multiple Pad1 options.
-/
/-- `Ipv6PaddingPreferred` in every options header of a packet. -/
def Ipv6PacketPaddingPreferred (p : Ipv6Packet) : Prop :=
  ∀ e ∈ p.exts, match e.ext with
    | .hopByHop opts | .destination opts => Ipv6PaddingPreferred opts
    | _ => True

/- RFC text (verbatim):
RFC 8200 4.1:
  Each extension header should occur at most once, except for the
  Destination Options header, which should occur at most twice (once
  before a Routing header and once before the upper-layer header).

RFC 8200 4.1:
  IPv6 nodes must accept and attempt to process extension headers in
  any order and occurring any number of times in the same packet,
  except for the Hop-by-Hop Options header, which is restricted to
  appear immediately after an IPv6 header only.  Nonetheless, it is
  strongly advised that sources of IPv6 packets adhere to the above
  recommended order until and unless subsequent specifications revise
  that recommendation.
-/
/-- Recommended order (RFC 8200 4.1): Hop-by-Hop, Destination Options (before
Routing), Routing, Fragment, Authentication, ESP, Destination Options, upper
layer; "Each extension header should occur at most once, except for the
Destination Options header, which should occur at most twice". A SHOULD ("it is
strongly advised"), so a sender may break it and a receiver must accept any
order; stated here for senders that choose to follow it. -/
def extRank : Ipv6Ext → Nat
  | .hopByHop _ => 0
  | .destination _ => 1
  | .routing .. => 2
  | .fragment .. => 3

/- RFC text (verbatim):
RFC 8200 4.1:
  When more than one extension header is used in the same packet, it is
  recommended that those headers appear in the following order:
-/
def Ipv6RecommendedOrder (exts : List Ipv6ExtEntry) : Prop :=
  -- ranks never decrease, except that a Destination Options header may follow
  -- the Routing or Fragment header as the final one
  (∀ (i : Nat) (a c : Ipv6ExtEntry), exts[i]? = some a → exts[i + 1]? = some c →
    extRank a.ext ≤ extRank c.ext ∨ (∃ o, c.ext = .destination o ∧ exts.length = i + 2)) ∧
  (∀ k, k ≠ 1 → (exts.filter (fun e => extRank e.ext = k)).length ≤ 1) ∧
  (exts.filter (fun e => extRank e.ext = 1)).length ≤ 2 ∧
  (∀ (i : Nat) (a : Ipv6ExtEntry), exts[i]? = some a → extRank a.ext = 1 →
    i + 1 = exts.length ∨ ∃ j r, i < j ∧ exts[j]? = some r ∧ extRank r.ext = 2) ∧
  (∀ (i j : Nat) (a c : Ipv6ExtEntry), i < j →
    exts[i]? = some a → exts[j]? = some c → extRank a.ext = 1 → extRank c.ext = 1 →
    ∃ k r, i < k ∧ k < j ∧ exts[k]? = some r ∧ extRank r.ext = 2)

/- RFC text (verbatim):
RFC 8200 4.5:
  The Fragmentable Part consists of the rest of the packet after the
  upper-layer header or after any header (i.e., initial IPv6 header
  or extension header) that contains a Next Header value of No Next
  Header.

RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.

RFC 8200 4.5:
  (1)  The Per-Fragment headers of the original packet, with the
       Payload Length of the original IPv6 header changed to contain
       the length of this fragment packet only (excluding the length
       of the IPv6 header itself), and the Next Header field of the
       last header of the Per-Fragment headers changed to 44.
-/
/-- `parts` correctly splits original packet `orig` (as decoded by `cfg`):
the Per-Fragment part ends after the last Routing header if there is one, else
after the Hop-by-Hop header if there is one, else after the IPv6 header; the
Fragmentable Part starts after the upper-layer header (`upperLen` octets for the
packet's upper-layer protocol) or at the octet after a No Next Header. -/
def Ipv6Split (cfg : Ipv6Config) (upperLen : Nat) (orig : Bytes) (parts : Ipv6Parts) : Prop :=
  ∃ p, Ipv6Encodes cfg p orig ∧
    v6PacketPayloadLength orig ≤ 65535 ∧
    (∀ e ∈ p.exts, ∀ o m i, e.ext ≠ .fragment o m i) ∧
    (match p.tail with
     | .upper nh o => upperLen = upperHeaderSize cfg nh (orig.drop o) ∧ o + upperLen ≤ orig.length
     | .ipsec nh o => chainHeaderSize cfg nh (orig.drop o) = some upperLen ∧
         o + upperLen ≤ orig.length
     | .noNext _ => upperLen = 0
     | .fragmentData _ => False) ∧
    let perEnd :=
      match (p.exts.filter (fun e => extRank e.ext = 2)).getLast? with
      | some r => r.pos + 8 + 8 * byteAt orig (r.pos + 1)
      | none =>
        match p.exts.head? with
        | some h => if extRank h.ext = 0 then 8 + 8 * byteAt orig (h.pos + 1) + 40 else 40
        | none => 40
    let nhField :=
      match (p.exts.filter (fun e => e.pos + 1 ≤ perEnd ∧ e.pos ≥ 40)).getLast? with
      | some h => h.pos
      | none => 6
    let fragStartOff := match p.tail with
      | .upper _ o => o + upperLen
      | .ipsec _ o => o + upperLen
      | .noNext o => o
      | .fragmentData o => o
    parts.perFragment = orig.take perEnd ∧ parts.nhField = nhField ∧
    parts.extAndUpper = slice orig perEnd (fragStartOff - perEnd) ∧
    parts.fragmentable = slice orig fragStartOff (orig.length - fragStartOff)

/- RFC text (verbatim):
RFC 8200 4.5:
  The first fragment packet is composed of:

  (1)  The Per-Fragment headers of the original packet, with the
       Payload Length of the original IPv6 header changed to contain
       the length of this fragment packet only (excluding the length
       of the IPv6 header itself), and the Next Header field of the
       last header of the Per-Fragment headers changed to 44.

RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 8200 4.5:
  The Fragmentable Part of the original packet is divided into
  fragments.  The lengths of the fragments must be chosen such that the
  resulting fragment packets fit within the MTU of the path to the
  packet's destination(s).  Each complete fragment, except possibly the
  last ("rightmost") one, is an integer multiple of 8 octets long.

RFC 8200 4:
  Each extension header is an integer multiple of 8 octets long, in
  order to retain 8-octet alignment for subsequent headers.  Multi-
  octet fields within each extension header are aligned on their
  natural boundaries, i.e., fields of width n octets are placed at an
  integer multiple of n octets from the start of the header, for n = 1,
  2, 4, or 8.

RFC 8200 4.5:
  (3)  The fragment itself.

  Fragments must not be created that overlap with any other fragments
  created from the original packet.

RFC 8200 4.5:
  Fragment Offset     13-bit unsigned integer.  The offset, in
                      8-octet units, of the data following this
                      header, relative to the start of the
                      Fragmentable Part of the original packet.

RFC 8200 4.5:
  The Fragmentable Part of the reassembled packet is constructed
  from the fragments following the Fragment headers in each of
  the fragment packets.  The length of each fragment is computed
  by subtracting from the packet's Payload Length the length of
  the headers between the IPv6 header and fragment itself; its
  relative position in Fragmentable Part is computed from its
  Fragment Offset value.

RFC 8200 4.5:
  PL.orig = PL.first - FL.first - 8 + (8 * FO.last) + FL.last

RFC 8200 4.5:
  where
  PL.orig  =  Payload Length field of reassembled packet.
  PL.first =  Payload Length field of first fragment packet.
  FL.first =  length of fragment following Fragment header of
              first fragment packet.
  FO.last  =  Fragment Offset field of Fragment header of last
              fragment packet.
  FL.last  =  length of fragment following Fragment header of
              last fragment packet.

RFC 8200 4.5:
  The Fragmentable Part consists of the rest of the packet after the
  upper-layer header or after any header (i.e., initial IPv6 header
  or extension header) that contains a Next Header value of No Next
  Header.
-/
/-- `pkts` (in order) are the fragment packets of `orig` for path MTU `mtu` with
Identification `ident`. RFC 8200 4.5: each fragment packet is the Per-Fragment
headers with Payload Length set to "the length of this fragment packet only
(excluding the length of the IPv6 header itself)" and "the Next Header field of the
last header of the Per-Fragment headers changed to 44", then a Fragment header
(Next Header = the first header after the Per-Fragment headers, offset in 8-octet
units, M = 1 except on the last, the Identification), then for the first only the
Extension and Upper-Layer headers ("These headers must be in the first
fragment"), then the fragment. "Each complete fragment, except possibly the last
... is an integer multiple of 8 octets long"; "Fragments must not be created that
overlap"; each fits the MTU.

What Fragment Offset counts from. The creation text says the offset is
"relative to the start of the Fragmentable Part of the original packet", which
read alone would leave the Extension and Upper-Layer headers of the first
fragment out of the offset space. The reassembly text of the same section
rules that reading out: "The Fragmentable Part of the reassembled packet is
constructed from the fragments following the Fragment headers in each of the
fragment packets", "its relative position in Fragmentable Part is computed
from its Fragment Offset value", and "PL.orig = PL.first - FL.first - 8 + (8 *
FO.last) + FL.last" with FL.first the "length of fragment following Fragment
header of first fragment packet". In the first fragment packet
what follows the Fragment header is the Extension and Upper-Layer headers and
then the first fragment, so PL.first - FL.first - 8 is the Per-Fragment
extension headers alone, and the formula yields the original Payload Length
only when 8 * FO.last + FL.last counts the Extension and Upper-Layer headers
too. This spec therefore takes the one reading under which the section's
creation and reassembly rules produce the original packet (and the one stacks
interoperate on, as under RFC 2460): Fragment Offset counts octets of the data
after the Fragment header, which in the first fragment packet starts with the
Extension and Upper-Layer headers. So the data of fragment packet `i` is
`ext ++ piece` (with `ext` empty after the first), it starts at
`extAndUpper.length + before` for `i > 0`, every start is a multiple of 8, and
every data length except the last is a multiple of 8. `Ipv6Reassembly`, the
`fragmentTooLong` check in `walkChain` and this relation all use this
reading.

RFC Editor erratum 5945 on this section (Verified) settles it the same way.
Its corrected text divides the original packet into two parts, not three: the
Per-Fragment headers and the Fragmentable Part, which "consists of the rest of
the packet", so the Extension and Upper-Layer headers are the start of the
Fragmentable Part and Fragment Offset counts them. The erratum keeps the
PL.orig formula as it is. -/
def Ipv6Fragmentation (mtu : Nat) (ident : BitVec 32) (parts : Ipv6Parts) (pkts : List Bytes) : Prop :=
  let firstNh := byteAt parts.perFragment parts.nhField
  ∃ pieces : List Bytes,
    2 ≤ pieces.length ∧ pieces.length = pkts.length ∧
    1280 ≤ mtu ∧ 40 ≤ parts.perFragment.length ∧
    parts.nhField < parts.perFragment.length ∧
    parts.perFragment.length + parts.extAndUpper.length + parts.fragmentable.length ≤ 65575 ∧
    pieces.foldr (· ++ ·) [] = parts.fragmentable ∧
    ∀ (i : Nat) (piece pkt : Bytes), pieces[i]? = some piece → pkts[i]? = some pkt →
      let before := ((pieces.take i).map List.length).foldl (· + ·) 0
      let last := i + 1 = pieces.length
      let ext := if i = 0 then parts.extAndUpper else []
      let start := if i = 0 then 0 else parts.extAndUpper.length + before
      let fragHdr : Bytes :=
        [UInt8.ofNat firstNh, 0] ++ natBytes 2 ((start / 8) * 8 + (if last then 0 else 1)) ++
        natBytes 4 ident.toNat
      let per := overwrite (overwrite parts.perFragment parts.nhField [44]) 4
        (natBytes 2 (parts.perFragment.length - 40 + 8 + ext.length + piece.length))
      (ext ++ piece).length > 0 ∧
      (¬ last → (ext.length + piece.length) % 8 = 0) ∧ start % 8 = 0 ∧ start / 8 < 8192 ∧
      parts.perFragment.length - 40 + 8 + ext.length + piece.length ≤ 65535 ∧
      pkt = per ++ fragHdr ++ ext ++ piece ∧ pkt.length ≤ mtu

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 8200 4.5:
  (3)  Extension headers, if any, and the Upper-Layer header.  These
       headers must be in the first fragment.  Note: This restricts
       the size of the headers through the Upper-Layer header to the
       MTU of the path to the packet's destinations(s).

RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
  An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should
  not send packets larger than 1500 octets unless it has assurance that
  the destination is capable of reassembling packets of that larger
  size.
-/
/-- A fragmenter must use the actual packet's split, including its whole
upper-layer header, and return a fragmentation when that split fits the path
MTU (RFC 8200 4.5 and 5). An impossible split is an error, not permission to
emit malformed fragments. -/
def Ipv6FragmenterContract (cfg : Ipv6Config)
    (fragment : Nat → BitVec 32 → Bytes → Option (List Bytes)) : Prop :=
  ∀ mtu ident orig,
    let allowed := fun pkts => ∃ upperLen parts,
      Ipv6Split cfg upperLen orig parts ∧ Ipv6Fragmentation mtu ident parts pkts
    (∀ pkts, fragment mtu ident orig = some pkts → allowed pkts) ∧
    ((∃ pkts, allowed pkts) → ∃ pkts, fragment mtu ident orig = some pkts)

/- RFC text (verbatim):
RFC 8200 4.5:
  For every packet that is to be fragmented, the source node generates
  an Identification value.  The Identification must be different than
  that of any other fragmented packet sent recently* with the same
  Source Address and Destination Address.  If a Routing header is
  present, the Destination Address of concern is that of the final
  destination.
-/
/-- "The Identification must be different than that of any other fragmented packet
sent recently with the same Source Address and Destination Address. If a Routing
header is present, the Destination Address of concern is that of the final
destination." `sent` lists (time, source, final destination, Identification,
original packet). -/
def Ipv6IdentificationUnique (lifetime : Nat)
    (sent : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop :=
  lifetime > 0 ∧
  ∀ (a b : Nat) t1 s1 d1 i1 p1 t2 s2 d2 i2 p2, a ≠ b →
    sent[a]? = some (t1, s1, d1, i1, p1) → sent[b]? = some (t2, s2, d2, i2, p2) →
    t1 ≤ t2 → t2 < t1 + lifetime → s1 = s2 → d1 = d2 → i1 ≠ i2

/- RFC text (verbatim):
RFC 8200 4.5:
  If the fragment is a whole datagram (that is, both the Fragment
  Offset field and the M flag are zero), then it does not need
  any further reassembly and should be processed as a fully
  reassembled packet (i.e., updating Next Header, adjust Payload
  Length, removing the Fragment header, etc.).  Any other
  fragments that match this packet (i.e., the same IPv6 Source
  Address, IPv6 Destination Address, and Fragment Identification)
  should be processed independently.

RFC 6946 4:
  A host that receives an IPv6 packet that includes a Fragment
  Header with the "Fragment Offset" equal to 0 and the "M" flag
  equal to 0 MUST process that packet in isolation from any other
  packets/fragments, even if such packets/fragments contain the same
  set {IPv6 Source Address, IPv6 Destination Address, Fragment
  Identification}.  A received atomic fragment should be
  "reassembled" from the contents of that sole fragment.
-/
/-- Process one atomic Fragment header as a completed packet: remove the header,
restore its predecessor's Next Header, adjust Payload Length, and leave pending
fragment queues unchanged (RFC 8200 4.5, RFC 6946 section 3). The wire meaning
still describes the bytes as received; this relation describes processing. -/
def Ipv6AtomicProcessing (cfg : Ipv6Config) (b out : Bytes)
    (held remaining : List Ipv6Fragment) : Prop :=
  ∃ p e ident, ipv6Meaning cfg b = some p ∧ e ∈ p.exts ∧
    e.ext = .fragment 0 false ident ∧
    let predecessor := match (p.exts.filter (fun h => h.pos < e.pos)).getLast? with
      | some h => h.pos
      | none => 6
    out = overwrite (overwrite
      (b.take e.pos ++ slice b (e.pos + 8) (40 + v6PacketPayloadLength b - e.pos - 8))
      predecessor [UInt8.ofNat e.nextHeader]) 4 (natBytes 2 (v6PayloadLength b - 8)) ∧
    remaining = held

/- RFC text (verbatim):
RFC 8200 4.5:
  It should be noted that fragments may be duplicated in the
  network.  Instead of treating these exact duplicate fragments
  as overlapping fragments, an implementation may choose to
  detect this case and drop exact duplicate fragments while
  keeping the other fragments belonging to the same packet.

RFC 5722 Abstract:
  The fragmentation and reassembly algorithm specified in the base IPv6
  specification allows fragments to overlap.  This document
  demonstrates the security issues associated with allowing overlapping
  fragments and updates the IPv6 specification to explicitly forbid
  overlapping fragments.
-/
/- RFC text (verbatim):
RFC 8200 4.5:
  The Per-Fragment headers of the reassembled packet consists of all
  headers up to, but not including, the Fragment header of the first
  fragment packet (that is, the packet whose Fragment Offset is
  zero), with the following two changes:

RFC 8200 4.5:
  Only the value from the Offset zero fragment packet is used for
  reassembly.
-/
/-- Two fragments overlap: some octet of the Fragmentable Part lies in both,
or an empty non-atomic fragment falls strictly inside another fragment's span
or sets a conflicting final end. Exact duplicates may be dropped instead of
treated as overlapping ("an implementation may choose to detect this case and
drop exact duplicate fragments"); for offset-zero fragments, exact duplicates
must also agree on `nextHeader` and unfragmentable extension headers past the
40-octet base IPv6 header (excluding mutable Hop Limit and Traffic Class/ECN). -/
def Ipv6Overlap (dropDuplicates : Bool) (a c : Ipv6Fragment) : Prop :=
  ((a.start < a.stop ∧ c.start < c.stop ∧ a.start < c.stop ∧ c.start < a.stop) ∨
   (a.start = a.stop ∧ ((c.start < a.start ∧ a.start < c.stop) ∨ (a.more = false ∧ a.stop < c.stop))) ∨
   (c.start = c.stop ∧ ((a.start < c.start ∧ c.start < a.stop) ∨ (c.more = false ∧ c.stop < a.stop)))) ∧
  ¬ (dropDuplicates = true ∧ a.offset = c.offset ∧ a.data = c.data ∧ a.more = c.more ∧
    (a.offset = 0 → a.nextHeader = c.nextHeader ∧ a.perFragment.drop 40 = c.perFragment.drop 40))

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If the first fragment does not include all headers through an
     Upper-Layer header, then that fragment should be discarded and
     an ICMP Parameter Problem, Code 3, message should be sent to
     the source of the fragment, with the Pointer field set to zero.
  o  If any of the fragments being reassembled overlap with any
     other fragments being reassembled for the same packet,
     reassembly of that packet must be abandoned and all the
     fragments that have been received for that packet must be
     discarded, and no ICMP error messages should be sent.

RFC 8200 4.5:
  The Payload Length of the reassembled packet is computed from
  the length of the Per-Fragment headers and the length and
  offset of the last fragment.  For example, a formula for
  computing the Payload Length of the reassembled original packet
  is:

RFC 8200 4.5:
  The Fragment header is not present in the final, reassembled
  packet.

RFC 8200 4.5:
  PL.orig = PL.first - FL.first - 8 + (8 * FO.last) + FL.last
-/
/-- `r` (octets) is the packet reassembled from fragments `fs` (positions in `fs`
are distinct receptions). "If any of the fragments being reassembled overlap with
any other fragments being reassembled for the same packet, reassembly of that
packet must be abandoned"; "If insufficient fragments are received to complete
reassembly of a packet within 60 seconds of the reception of the first-arriving
fragment of that packet, reassembly of that packet must be abandoned". The
Per-Fragment headers come from the offset-zero fragment, with its last Next
Header taken from that fragment's Fragment header and the Payload Length
"computed from the length of the Per-Fragment headers and the length and offset
of the last fragment"; the Fragmentable Part is the fragments' data at their
offsets; "The Fragment header is not present in the final, reassembled
packet". Each fragment's `data` is every octet after its Fragment header (for
the offset-zero fragment, the Extension and Upper-Layer headers and then the
first fragment), placed at 8 * Fragment Offset: the reading `Ipv6Fragmentation`
explains, under which `plOrig` is the RFC's "PL.orig = PL.first - FL.first - 8 +
(8 * FO.last) + FL.last". ECN is combined under RFC 3168 section 5.3, which
RFC 8200 section 4.5 expressly requires; the other Traffic Class and Flow Label
bits remain those of the first fragment. -/
def Ipv6Reassembly (dropDuplicates : Bool) (fs : List Ipv6Fragment) (r : Bytes) : Prop :=
  ∃ first last : Ipv6Fragment,
    first ∈ fs ∧ first.offset = 0 ∧ last ∈ fs ∧ last.more = false ∧
    (∀ a ∈ fs, ∀ c ∈ fs, SameIpv6Packet a c) ∧
    (∀ (i j : Nat) (a c : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some c →
      ¬ Ipv6Overlap dropDuplicates a c) ∧
    (∀ f ∈ fs, f.stop ≤ last.stop) ∧
    (∀ f ∈ fs, f.more = false → f.stop = last.stop) ∧
    (∀ k, k < last.stop → ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop) ∧
    (∀ a ∈ fs, ∀ c ∈ fs, c.arrival ≤ a.arrival + 60) ∧
    EcnReassembly (fs.map (fun f => v6TrafficClass f.perFragment % 4)) (v6TrafficClass r % 4) ∧
    let plOrig := first.perFragment.length - 40 + last.stop
    plOrig ≤ 65535 ∧
    let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
      (natBytes 2 plOrig)
    let hdr := overwrite base 1
      [UInt8.ofNat (byteAt base 1 / 64 * 64 + (v6TrafficClass r % 4) * 16 + byteAt base 1 % 16)]
    r.take first.perFragment.length = hdr ∧
    r.length = first.perFragment.length + last.stop ∧
    ∀ f ∈ fs, slice r (first.perFragment.length + f.start) f.data.length = f.data

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/-- Why reassembly of one packet was abandoned. -/
inductive Ipv6ReassemblyAbandon where
  /-- Insufficient fragments within `ipv6ReassemblyTimeout` seconds of the first
  arrival. -/
  | timeout
  /-- Two of the fragments overlap ("reassembly of that packet must be abandoned
  and all the fragments that have been received for that packet must be
  discarded"). -/
  | overlap
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/- RFC text (verbatim):
RFC 5722 4:
  When reassembling an IPv6 datagram, if one or more its constituent
  fragments is determined to be an overlapping fragment, the entire
  datagram (and any constituent fragments, including those not yet
  received) MUST be silently discarded.
-/
/-- The ICMPv6 report allowed when reassembly of fragments `fs` is abandoned
(RFC 8200 4.5, RFC 5722 4). `report` is the fragment quoted as the invoking
packet of the ICMPv6 error sent (on a timeout, a Time Exceeded code 1), or
`none` when nothing is sent. On a timeout, "If the first fragment (i.e., the
one with a Fragment Offset of zero) has been received, an ICMP Time Exceeded --
Fragment Reassembly Time Exceeded message should be sent to the source of that
fragment": the report may only be about a received offset-zero fragment (a
"should", so sending nothing is also allowed). On an overlap, RFC 5722 4
mandates silent discard ("MUST be silently discarded"), so no report may be
sent. -/
def Ipv6ReassemblyReport (fs : List Ipv6Fragment) (why : Ipv6ReassemblyAbandon)
    (report : Option Ipv6Fragment) : Prop :=
  match why, report with
  | _, none => True
  | .timeout, some f => f ∈ fs ∧ f.offset = 0
  | .overlap, some _ => False

/- RFC text (verbatim):
RFC 8200 4.5:
  The following rules govern reassembly:

  An original packet is reassembled only from fragment packets that
  have the same Source Address, Destination Address, and Fragment
  Identification.

RFC 8200 5:
  A node must be able to accept a fragmented packet that, after
  reassembly, is as large as 1500 octets.  A node is permitted to
  accept fragmented packets that reassemble to more than 1500 octets.
  An upper-layer protocol or application that depends on IPv6
  fragmentation to send packets larger than the MTU of a path should
  not send packets larger than 1500 octets unless it has assurance that
  the destination is capable of reassembling packets of that larger
  size.

RFC 7112 5:
  A host that receives a First Fragment that does not satisfy the
  above-stated requirement SHOULD discard the packet and SHOULD send an
  ICMPv6 error message to the source address of the offending packet
  (subject to the rules for ICMPv6 errors specified in [RFC4443]).
  However, for backwards compatibility, implementations MAY include a
  configuration option that allows such fragments to be accepted.
-/
/-- Complete packets within the required receive size are delivered when their
ECN combination permits reassembly. RFC 3168 section 5.3 forbids reassembling CE
with Not-ECT; CE without Not-ECT retains the minimum-size delivery requirement.
The first fragment must include the complete header chain for a profile that
discards incomplete first fragments (RFC 7112 section 5, RFC 8200 section 4.5).
That receive-processing failure is may-reject, so merely passing the mandatory
fragment decoder checks does not remove the permitted rejection. -/
structure Ipv6ReassemblyContract (cfg : Ipv6Config) (dropDuplicates : Bool)
    (reasm : List Ipv6Fragment → Option Bytes) : Prop where
  sound : ∀ fs r, reasm fs = some r →
    (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) ∧ Ipv6Reassembly dropDuplicates fs r
  delivers_1500 : ∀ fs r, (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) →
    (∀ f ∈ fs, ¬ Ipv6HasError cfg f.wire .firstFragmentIncomplete) →
    ¬ ((∃ f ∈ fs, v6TrafficClass f.perFragment % 4 = 0) ∧
       (∃ f ∈ fs, v6TrafficClass f.perFragment % 4 = 3)) →
    Ipv6Reassembly dropDuplicates fs r → r.length ≤ ipv6MinReassembly →
    ∃ r', reasm fs = some r'

/-! ## IPv6 forwarding (RFC 8200 3, 4.4, 5; RFC 4443 3.2, 3.3; RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.7) -/

/- RFC text (verbatim):
RFC 4443 3.1:
  One specific case in which a Destination Unreachable message is sent
  with a code 3 is in response to a packet received by a router from a
  point-to-point link, destined to an address within a subnet assigned
  to that same link (other than one of the receiving router's own
  addresses).  In such a case, the packet MUST NOT be forwarded back
  onto the arrival link.

RFC 4291 2.7:
  0  reserved
  1  Interface-Local scope
  2  Link-Local scope
  3  reserved
  4  Admin-Local scope
  5  Site-Local scope
  6  (unassigned)
  7  (unassigned)
  8  Organization-Local scope
  9  (unassigned)
  A  (unassigned)
  B  (unassigned)
  C  (unassigned)
  D  (unassigned)
  E  Global scope
  F  reserved

RFC 4443 3.1:
  If the reason for the failure to deliver is that the destination is
  beyond the scope of the source address, the Code field is set to 2.
  This condition can occur only when the scope of the source address is
  smaller than the scope of the destination address (e.g., when a
  packet has a link-local source address and a global-scope destination
  address) and the packet cannot be delivered to the destination
  without leaving the scope of the source address.
-/
/-- The outgoing link a router has chosen for a packet. `leavesZone s` says that
the outgoing interface is outside the arrival interface's region of scope `s`
(the multicast scop values of RFC 4291 2.7: 1 interface-local, 2 link-local, 4
admin-local, 5 site-local, 8 organization-local, E global); `leavesZone 2` means
the packet would go to another link. Where those regions end is configuration
of the router, so it states them. -/
structure Ipv6OutLink where
  mtu : Nat
  leavesZone : Nat → Bool
  /-- Arrival/route facts needed for the point-to-point return prohibition
  (RFC 4443 3.1). -/
  arrivalPointToPoint : Bool := false
  sameAsArrival : Bool := false
  destinationOnArrivalSubnet : BitVec 128 → Bool := fun _ => false
  ownAddress : BitVec 128 → Bool := fun _ => false

/- RFC text (verbatim):
RFC 4443 3.1:
  One specific case in which a Destination Unreachable message is sent
  with a code 3 is in response to a packet received by a router from a
  point-to-point link, destined to an address within a subnet assigned
  to that same link (other than one of the receiving router's own
  addresses).  In such a case, the packet MUST NOT be forwarded back
  onto the arrival link.
-/
/-- A router must not return a packet onto the point-to-point arrival link
when its destination is another address on that link's subnet (RFC 4443 3.1).
Destination Unreachable code three is an allowed response. -/
def Ipv6PointToPointLoop (link : Ipv6OutLink) (b : Bytes) : Prop :=
  link.arrivalPointToPoint = true ∧ link.sameAsArrival = true ∧
  link.destinationOnArrivalSubnet (BitVec.ofNat 128 (v6Dst b)) = true ∧
  link.ownAddress (BitVec.ofNat 128 (v6Dst b)) = false

/- RFC text (verbatim):
RFC 4291 2.5.2:
  The unspecified address must not be used as the destination address
  of IPv6 packets or in IPv6 Routing headers.  An IPv6 packet with a
  source address of unspecified must never be forwarded by an IPv6
  router.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.  A packet
  received on an interface with a destination address of loopback must
  be dropped.

RFC 4291 2.5.6:
  Routers must not forward any packets with Link-Local source or
  destination addresses to other links.

RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.7:
  Routers must not forward any multicast packets beyond of the scope
  indicated by the scop field in the destination multicast address.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.  Nodes should not originate a packet to a
  multicast address whose scop field contains the reserved value F; if
  such a packet is sent or received, it must be treated the same as
  packets destined to a global (scop E) multicast address.
-/
/-- The address rules under which a router must not forward the packet `b` on
`link` (forwarding sends the packet out again, so every rule on sending applies):

* "An IPv6 packet with a source address of unspecified must never be forwarded by
  an IPv6 router" (2.5.2), and "The unspecified address must not be used as the
  destination address of IPv6 packets" (2.5.2).
* "An IPv6 packet with a destination address of loopback must never be sent
  outside of a single node and must never be forwarded by an IPv6 router", and
  "The loopback address must not be used as the source address in IPv6 packets
  that are sent outside of a single node" (2.5.3).
* "Routers must not forward any packets with Link-Local source or destination
  addresses to other links" (2.5.6).
* "Multicast addresses must not be used as source addresses" (2.7).
* "Routers must not forward any multicast packets beyond of the scope indicated by
  the scop field in the destination multicast address" (2.7), and a multicast
  destination with scop 0 "must be silently dropped" (2.7). -/
def Ipv6MustNotForward (link : Ipv6OutLink) (b : Bytes) : Prop :=
  let s := v6Src b
  let d := v6Dst b
  s = v6Unspecified ∨ d = v6Unspecified ∨ s = v6Loopback ∨ d = v6Loopback ∨
  ((v6IsLinkLocal s = true ∨ v6IsLinkLocal d = true) ∧ link.leavesZone 2 = true) ∨
  v6IsMulticast s = true ∨
  Ipv6PointToPointLoop link b ∨
  (v6IsMulticast d = true ∧ (v6MulticastScope d = 0 ∨ link.leavesZone (v6MulticastScope d) = true))

/- The allowed outcomes. When several reasons not to forward hold at once (the
Hop Limit runs out, the packet is too big, an address rule forbids it), the RFCs
give no order, so any of them is allowed, except that a multicast packet with scop
0 "must be silently dropped" (RFC 4291 2.7): only `discard`. -/
/- RFC text (verbatim):
RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.

RFC 8200 4:
  The Hop-by-Hop Options header is not inserted or deleted, but may be
  examined or processed by any node along a packet's delivery path,
  until the packet reaches the node (or each of the set of nodes, in
  the case of multicast) identified in the Destination Address field of
  the IPv6 header.  The Hop-by-Hop Options header, when present, must
  immediately follow the IPv6 header.  Its presence is indicated by the
  value zero in the Next Header field of the IPv6 header.
-/
/-- A transit router processes only the IPv6 header and, when configured, the
Hop-by-Hop header (RFC 8200 4). It must not inspect subsequent destination-only
headers. The same option ordering and actions apply as at a destination. -/
def ipv6TransitErrors (cfg : Ipv6Config) (inspectHopByHop : Bool) (b : Bytes) : List Ipv6Error :=
  if b.length < 40 then [.truncated]
  else if v6Version b ≠ 6 then [.badVersion]
  else if inspectHopByHop ∧ (v6EarlyHbhError cfg b).isSome then
    (v6EarlyHbhError cfg b).toList
  else if b.length < 40 + v6PacketPayloadLength b then [.truncated]
  else if inspectHopByHop ∧ v6NextHeader b = nhHopByHop then
    let l := if v6PayloadLength b = 0 ∧ v6ValidJumboField b = none then b.drop 40 else v6Payload b
    if v6PayloadLength b = 0 ∧ v6ValidJumboField b = none ∧ l.length < 8 then [.jumboMalformed 4]
    else if l.length < 2 then [.extOverrun 6]
    else if 8 + 8 * byteAt l 1 > l.length then [.extOverrun 41]
    else
      let w := walkOptions cfg true 40 (v6PayloadLength b) 42 (slice l 2 (6 + 8 * byteAt l 1))
      w.soft ++ w.stop.toList ++
        (if v6PayloadLength b = 0 ∧ v6ValidJumboField b = none ∧ w.stop = none then
          [.jumboMalformed 4] else [])
  else if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none then
    [.jumboMalformed 4]
  else []

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.

RFC 8200 4:
  Extension headers (except for the Hop-by-Hop Options header) are not
  processed, inserted, or deleted by any node along a packet's delivery
  path, until the packet reaches the node (or each of the set of nodes,
  in the case of multicast) identified in the Destination Address field
  of the IPv6 header.
-/
/-- Forwarding preserves exactly the IP packet, excluding link padding, and
performs configured Hop-by-Hop processing before forwarding (RFC 8200 3-4).
The outgoing IPv6 link MTU is at least 1280 (section 5). -/
def Ipv6Forward (cfg : Ipv6Config) (inspectHopByHop : Bool)
    (link : Ipv6OutLink) (b : Bytes) (o : Ipv6ForwardOutcome) : Prop :=
  let scop0 := v6IsMulticast (v6Dst b) = true ∧ v6MulticastScope (v6Dst b) = 0
  let errors := ipv6TransitErrors cfg inspectHopByHop b
  link.mtu ≥ 1280 ∧
  match o with
  | .headerError e => e ∈ errors ∧ ¬ scop0
  | .discard => Ipv6MustNotForward link b
  | o =>
    (∀ e ∈ errors, e.mandatory = false) ∧
    match o with
    | .timeExceeded => v6HopLimit b ≤ 1 ∧ ¬ scop0
    | .packetTooBig m => m = link.mtu ∧ 40 + v6PacketPayloadLength b > link.mtu ∧ ¬ scop0
    | .addressUnreachable => Ipv6PointToPointLoop link b ∧ ¬ scop0
    | .forward out =>
      v6HopLimit b ≥ 2 ∧ 40 + v6PacketPayloadLength b ≤ link.mtu ∧ ¬ Ipv6MustNotForward link b ∧
      out = overwrite (b.take (40 + v6PacketPayloadLength b)) 7 [UInt8.ofNat (v6HopLimit b - 1)]
    | _ => False

/- RFC text (verbatim):
RFC 8200 8.1:
  o  Unlike IPv4, the default behavior when UDP packets are
     originated by an IPv6 node is that the UDP checksum is not
     optional.  That is, whenever originating a UDP packet, an IPv6
     node must compute a UDP checksum over the packet and the
     pseudo-header, and, if that computation yields a result of
     zero, it must be changed to hex FFFF for placement in the UDP
     header.  IPv6 receivers must discard UDP packets containing a
     zero checksum and should log the error.

RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- Default IPv6 UDP receive rule (RFC 8200 8.1): a zero checksum is discarded,
and the nonzero checksum covers the UDP length, not trailing IP padding. The
tunnel-only zero-checksum exception is `Ipv6UdpReceiveChecksum`. -/
def Ipv6UdpDefaultChecksum (p : Ipv6Packet) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 6 ≠ 0 ∧ ChecksumVerifies
      (ph ++ p.body.take (if be16 p.body 4 = 0 then p.body.length else be16 p.body 4))

/- RFC text (verbatim):
RFC 8200 8.1:
  o  Unlike IPv4, the default behavior when UDP packets are
     originated by an IPv6 node is that the UDP checksum is not
     optional.  That is, whenever originating a UDP packet, an IPv6
     node must compute a UDP checksum over the packet and the
     pseudo-header, and, if that computation yields a result of
     zero, it must be changed to hex FFFF for placement in the UDP
     header.  IPv6 receivers must discard UDP packets containing a
     zero checksum and should log the error.
-/
/-- Default IPv6 UDP send checksum, including conversion of a computed zero to
hex FFFF (RFC 8200 8.1). -/
def Ipv6UdpDefaultSendChecksum (p : Ipv6Packet) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 4 = (if p.body.length > 65535 then 0 else p.body.length) ∧
    let sum := Wire.internetChecksum (toWire (ph ++ overwrite p.body 6 [0, 0]))
    be16 p.body 6 = (if sum = 0 then 65535 else sum)

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- RFC 8200 8.1: "As an exception to the default behavior, protocols that use
UDP as a tunnel encapsulation may enable zero-checksum mode for a specific
port (or set of ports) for sending and/or receiving." The two sets are the
UDP destination ports the mode is enabled for, one for each direction. "Any
node implementing zero-checksum mode must follow the requirements specified
in" (RFC 8200 8.1) RFC 6936, which is outside this file's list. -/
structure Ipv6UdpZeroChecksum where
  receive : Nat → Bool
  send : Nat → Bool

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- The default: the mode is enabled for no port. -/
def Ipv6UdpZeroChecksum.off : Ipv6UdpZeroChecksum :=
  { receive := fun _ => false, send := fun _ => false }

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].

RFC 768 Fields:
  Checksum is the 16-bit one's complement of the one's complement sum of a
  pseudo header of information from the IP header, the UDP header, and the
  data,  padded  with zero octets  at the end (if  necessary)  to  make  a
  multiple of two octets.
-/
/-- A well-formed UDP datagram whose checksum field is zero, to destination
port `port` (RFC 768: the Destination Port is the second 16-bit field). -/
def Ipv6UdpZeroChecksumTo (p : Ipv6Packet) (port : Nat) : Prop :=
  ∃ off ph, p.tail = .upper 17 off ∧ ipv6ReceivedPseudoHeader p = some ph ∧
    be16 p.body 6 = 0 ∧ be16 p.body 2 = port

/- RFC text (verbatim):
RFC 8200 8.1:
  o  Unlike IPv4, the default behavior when UDP packets are
     originated by an IPv6 node is that the UDP checksum is not
     optional.  That is, whenever originating a UDP packet, an IPv6
     node must compute a UDP checksum over the packet and the
     pseudo-header, and, if that computation yields a result of
     zero, it must be changed to hex FFFF for placement in the UDP
     header.  IPv6 receivers must discard UDP packets containing a
     zero checksum and should log the error.
-/
/-- The IPv6 UDP receive rule with the exception (RFC 8200 8.1): the default
rule, or a zero checksum on a port zero-checksum mode is enabled for
receiving on. "IPv6 receivers must discard UDP packets containing a zero
checksum" everywhere else. -/
def Ipv6UdpReceiveChecksum (mode : Ipv6UdpZeroChecksum) (p : Ipv6Packet) : Prop :=
  Ipv6UdpDefaultChecksum p ∨
    ∃ port, mode.receive port = true ∧ Ipv6UdpZeroChecksumTo p port

/- RFC text (verbatim):
RFC 8200 8.1:
  o  As an exception to the default behavior, protocols that use UDP
     as a tunnel encapsulation may enable zero-checksum mode for a
     specific port (or set of ports) for sending and/or receiving.
     Any node implementing zero-checksum mode must follow the
     requirements specified in "Applicability Statement for the Use
     of IPv6 UDP Datagrams with Zero Checksums" [RFC6936].
-/
/-- The IPv6 UDP send rule with the exception (RFC 8200 8.1): the default
checksum, or a zero checksum to a port zero-checksum mode is enabled for
sending on. -/
def Ipv6UdpSendChecksum (mode : Ipv6UdpZeroChecksum) (p : Ipv6Packet) : Prop :=
  Ipv6UdpDefaultSendChecksum p ∨
    ∃ port, mode.send port = true ∧ Ipv6UdpZeroChecksumTo p port ∧
      be16 p.body 4 = (if p.body.length > 65535 then 0 else p.body.length)

/-- With the mode off, the receive rule is the default rule. -/
theorem ipv6UdpReceiveChecksum_default (p : Ipv6Packet) :
    Ipv6UdpReceiveChecksum .off p ↔ Ipv6UdpDefaultChecksum p := by
  simp [Ipv6UdpReceiveChecksum, Ipv6UdpZeroChecksum.off]

/-- With the mode off, the send rule is the default rule. -/
theorem ipv6UdpSendChecksum_default (p : Ipv6Packet) :
    Ipv6UdpSendChecksum .off p ↔ Ipv6UdpDefaultSendChecksum p := by
  simp [Ipv6UdpSendChecksum, Ipv6UdpZeroChecksum.off]

/- RFC text (verbatim):
RFC 2675 5.1:
  When determining what MSS value to send, if the MTU of the directly
  attached interface minus 60 [IPv6, Section 8.3] is greater than or
  equal to 65,535, then set the MSS value to 65,535.
-/
/-- RFC 2675 section 5.1: advertise 65535 when the directly attached MTU
minus the ordinary IPv6/TCP headers reaches that value. -/
def JumboTcpMssSent (interfaceMtu mss : Nat) : Prop :=
  mss = min 65535 (interfaceMtu - 60)

/- RFC text (verbatim):
RFC 8200 8.3:
  When computing the maximum payload size available for upper-layer
  data, an upper-layer protocol must take into account the larger size
  of the IPv6 header relative to the IPv4 header.  For example, in
  IPv4, TCP's Maximum Segment Size (MSS) option is computed as the
  maximum packet size (a default value or a value learned through Path
  MTU Discovery) minus 40 octets (20 octets for the minimum-length IPv4
  header and 20 octets for the minimum-length TCP header).  When using
  TCP over IPv6, the MSS must be computed as the maximum packet size
  minus 60 octets, because the minimum-length IPv6 header (i.e., an
  IPv6 header with no extension headers) is 20 octets longer than a
  minimum-length IPv4 header.

RFC 2675 5.1:
  When an MSS value of 65,535 is received, it is to be treated as
  infinity.  The actual MSS is determined by subtracting 60 from the
  value learned by performing Path MTU Discovery [MTU-DISC] over the
  path to the TCP peer.
-/
/-- RFC 2675 section 5.1: received MSS 65535 is infinity; the effective data
limit then comes from PMTU minus the ordinary sixty header octets. Extensions
and TCP options consume additional space under RFC 8200 section 8.3. -/
def JumboTcpMssReceived (advertised pathMtu effective : Nat) : Prop :=
  effective = if advertised = 65535 then pathMtu - 60 else min advertised (pathMtu - 60)

/- RFC text (verbatim):
RFC 2675 5.2:
  When a TCP packet is to be sent with an Urgent Pointer (i.e., the URG
  bit set), first calculate the offset from the Sequence Number to the
  Urgent Pointer.  If the offset is less than 65,535, fill in the
  Urgent field and continue with the normal TCP processing.  If the
  offset is greater than 65,535, and the offset is greater than or
  equal to the length of the TCP data, fill in the Urgent Pointer with
  65,535 and continue with the normal TCP processing.  Otherwise, the
  TCP packet must be split into two pieces.  The first piece contains
  data up to, but not including the data pointed to by the Urgent
  Pointer, and the Urgent field is set to 65,535 to indicate that the
  Urgent Pointer is beyond the end of this packet.  The second piece
  can then be sent with the Urgent field set normally.

RFC 2675 2:
  Opt Data Len          8-bit value 4.

  Jumbo Payload Length  32-bit unsigned integer.  Length of the IPv6
                        packet in octets, excluding the IPv6 header
                        but including the Hop-by-Hop Options header
                        and any other extension headers present.
                        Must be greater than 65,535.
-/
/-- RFC 2675 section 5.2, in its three cases. An offset "less than 65,535" is
sent as it is. An offset at least 65,535 and "greater than or equal to the
length of the TCP data" (including `urgentOffset = 65535` when `dataLength ≤ 65535`,
such as a zero-payload ACK where the urgent byte lies beyond this segment) is
sent as the 65,535 sentinel without splitting. "Otherwise" (an offset of at
least 65,535 strictly inside the data) "the TCP packet must be split into two
pieces": the first piece, sent with the sentinel, holds data up to, but not
including, the octet the Urgent Pointer names, and "It can be shorter, just as
long as it ends within 65,534 bytes of the Urgent Pointer". `firstPiece = none`
means no split; `some first` is the first piece's length. The wire field here is
for the first piece; the second piece's ordinary urgent field is
`urgentOffset - first`. -/
def JumboTcpUrgentSend (urgentOffset dataLength wirePointer : Nat)
    (firstPiece : Option Nat) : Prop :=
  if urgentOffset < 65535 then firstPiece = none ∧ wirePointer = urgentOffset
  else if 65535 ≤ urgentOffset ∧ dataLength ≤ urgentOffset then
    firstPiece = none ∧ wirePointer = 65535
  else ∃ first, firstPiece = some first ∧ first ≤ urgentOffset ∧
    first ≤ dataLength ∧ urgentOffset - first ≤ 65534 ∧ wirePointer = 65535

/- RFC text (verbatim):
RFC 8200 8.3:
  When computing the maximum payload size available for upper-layer
  data, an upper-layer protocol must take into account the larger size
  of the IPv6 header relative to the IPv4 header.  For example, in
  IPv4, TCP's Maximum Segment Size (MSS) option is computed as the
  maximum packet size (a default value or a value learned through Path
  MTU Discovery) minus 40 octets (20 octets for the minimum-length IPv4
  header and 20 octets for the minimum-length TCP header).  When using
  TCP over IPv6, the MSS must be computed as the maximum packet size
  minus 60 octets, because the minimum-length IPv6 header (i.e., an
  IPv6 header with no extension headers) is 20 octets longer than a
  minimum-length IPv4 header.
-/
/-- Maximum upper-layer data for a chosen packet size accounts for the forty
octet IPv6 header and all extension and upper-layer headers (RFC 8200 8.3).
For TCP without options or extensions this subtracts sixty octets, not forty. -/
def Ipv6UpperPayloadFits (packetSize extensionLength upperHeaderLength dataLength : Nat) : Prop :=
  40 + extensionLength + upperHeaderLength + dataLength ≤ packetSize

/- RFC text (verbatim):
RFC 8200 8.4:
  When an upper-layer protocol sends one or more packets in response to
  a received packet that included a Routing header, the response
  packet(s) must not include a Routing header that was automatically
  derived by "reversing" the received Routing header UNLESS the
  integrity and authenticity of the received Source Address and Routing
  header have been verified (e.g., via the use of an Authentication
  header in the received packet).  In other words, only the following
  kinds of packets are permitted in response to a received packet
  bearing a Routing header:

RFC 8200 8.4:
  o  Response packets that carry Routing headers that were derived
     by reversing the Routing header of the received packet IF AND
     ONLY IF the integrity and authenticity of the Source Address
     and Routing header from the received packet have been verified
     by the responder.
-/
/-- Response Routing headers may be derived by reversing a received route only
after authenticating the received source and route (RFC 8200 8.4). Derivation
provenance and authentication are results of route construction and the security
protocol, not facts inferable from equal output bytes; callers must supply those
actual results. Locally configured routes remain permitted. -/
def Ipv6ResponseRouting (cfg : Ipv6Config) (out : Bytes)
    (reversedReceivedRoute sourceAndRouteAuthenticated : Bool) : Prop :=
  ∃ p, ipv6Meaning cfg out = some p ∧
    ((∃ e ∈ p.exts, ∃ t s d, e.ext = .routing t s d) →
      reversedReceivedRoute = true → sourceAndRouteAuthenticated = true)

/- RFC text (verbatim):
RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).
-/
/-- RFC 4443 2.4 (e): "An ICMPv6 error message MUST NOT be originated as a result
of receiving the following: (e.1) An ICMPv6 error message. (e.2) An ICMPv6
redirect message [IPv6-DISC]. (e.3) A packet destined to an IPv6 multicast address. (There
are two exceptions to this rule: (1) the Packet Too Big Message ... and (2) the
Parameter Problem Message, Code 2 ... reporting an unrecognized IPv6 option ...
that has the Option Type highest-order two bits set to 10). (e.4) A packet sent as
a link-layer multicast (the exceptions from e.3 apply to this case, too). (e.5) A
packet sent as a link-layer broadcast (the exceptions from e.3 apply to this case,
too). (e.6) A packet whose source address does not uniquely identify a single
node -- e.g., the IPv6 Unspecified Address, an IPv6 multicast address, or an
address known by the ICMP message originator to be an IPv6 anycast address."

`isMulticastException` says the error is Packet Too Big or a Parameter Problem
code 2 for an option with action bits 10. -/
/- RFC text (verbatim):
RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.
-/
def Icmp6ErrorForbidden (a : Ipv6Arrival) (isMulticastException : Bool) : Prop :=
  carriesIcmp6ErrorOrRedirect a ∨
  (v6IsMulticast (v6Dst a.packet) = true ∧ v6MulticastScope (v6Dst a.packet) = 0) ∨
  (isMulticastException = false ∧
    (v6IsMulticast (v6Dst a.packet) = true ∨ a.linkGroup = true)) ∨
  v6Src a.packet = 0 ∨ v6IsMulticast (v6Src a.packet) = true ∨ a.srcKnownAnycast = true ∨
  (a.onLoopback = false ∧ v6Src a.packet = v6Loopback)

/- RFC text (verbatim):
RFC 4443 2.4:
  (f) Finally, in order to limit the bandwidth and forwarding costs
      incurred by originating ICMPv6 error messages, an IPv6 node MUST
      limit the rate of ICMPv6 error messages it originates.  This
      situation may occur when a source sending a stream of erroneous
      packets fails to heed the resulting ICMPv6 error messages.
-/
/-- RFC 4443 2.4 (f): "an IPv6 node MUST limit the rate of ICMPv6 error messages
it originates". The limit is the node's choice (a token bucket of burst `burst`
and rate `perSecond` is recommended); `times` are origination times in seconds. In
every window of `w` seconds at most `burst + perSecond * w` errors leave. -/
def Icmp6RateLimited (burst perSecond : Nat) (times : List Nat) : Prop :=
  ∀ t w, (times.filter (fun x => t ≤ x ∧ x < t + w)).length ≤ burst + perSecond * w

/- RFC text (verbatim):
RFC 4443 2.4:
  (c) Every ICMPv6 error message (type < 128) MUST include as much of
      the IPv6 offending (invoking) packet (the packet that caused the
      error) as possible without making the error message packet exceed
      the minimum IPv6 MTU [IPv6].
-/
/-- RFC 4443 2.4 (c): "Every ICMPv6 error message (type < 128) MUST include as much
of the IPv6 offending (invoking) packet (the packet that caused the error) as
possible without making the error message packet exceed the minimum IPv6 MTU".
`extLen` is the length of extension headers on the error packet itself. -/
def Icmp6Quote (extLen : Nat) (invoking quote : Bytes) : Prop :=
  40 + extLen + 8 ≤ ipv6MinMtu ∧
  quote = invoking.take (ipv6MinMtu - 40 - extLen - 8)

/- RFC text (verbatim):
RFC 4443 2.2:
  - a multicast group address,
  - an anycast address implemented by the node, or
  - a unicast address that does not belong to the node

RFC 4443 2.4:
  (e.6) A packet whose source address does not uniquely identify a
        single node -- e.g., the IPv6 Unspecified Address, an IPv6
        multicast address, or an address known by the ICMP message
        originator to be an IPv6 anycast address.

RFC 4443 2.2:
  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.
-/
/-- The invoking packet was sent to one of the node's unicast addresses (not one
of its anycast addresses, not a multicast group). -/
def Ipv6NodeAddresses.unicastDst (n : Ipv6NodeAddresses) (dst : BitVec 128) : Prop :=
  (n.ownUnicast dst ∨ dst.toNat = v6Loopback) ∧
  ¬ n.ownAnycast dst ∧ dst.toNat ≠ 0 ∧ v6IsMulticast dst.toNat = false

/- RFC text (verbatim):
RFC 4443 2.2:
  (a) If the message is a response to a message sent to one of the
      node's unicast addresses, the Source Address of the reply MUST be
      that same address.

RFC 4443 2.2:
  the Source Address of the ICMPv6 packet MUST be a unicast address
  belonging to the node.  The address SHOULD be chosen according to
  the rules that would be used to select the source address for any
  other packet originated by the node, given the destination address
  of the packet.  However, it MAY be selected in an alternative way
  if this would lead to a more informative choice of address
  reachable from the destination of the ICMPv6 packet.

RFC 4443 2.2:
  - a multicast group address,
  - an anycast address implemented by the node, or
  - a unicast address that does not belong to the node
-/
/-- Source address of an originated ICMPv6 message (RFC 4443 2.2): "(a) If the
message is a response to a message sent to one of the node's unicast addresses,
the Source Address of the reply MUST be that same address. (b) If the message is
a response to a message sent to any other address, such as - a multicast group
address, - an anycast address implemented by the node, or - a unicast address
that does not belong to the node the Source Address of the ICMPv6 packet MUST be
a unicast address belonging to the node." In (b) the anycast addresses are listed
apart from the node's unicast addresses, so the source chosen in (b) is a unicast
address of the node that is not one of its anycast addresses. -/
def Icmp6SourceAddress (n : Ipv6NodeAddresses) (invokingDst src : BitVec 128) : Prop :=
  src.toNat ≠ 0 ∧ v6IsMulticast src.toNat = false ∧
  (n.unicastDst invokingDst → src = invokingDst) ∧
  (¬ n.unicastDst invokingDst → n.ownUnicast src ∧ ¬ n.ownAnycast src)

/- RFC text (verbatim):
RFC 4443 3.2:
  MTU            The Maximum Transmission Unit of the next-hop link.

RFC 8200 4.5:
  o  If insufficient fragments are received to complete reassembly
     of a packet within 60 seconds of the reception of the first-
     arriving fragment of that packet, reassembly of that packet
     must be abandoned and all the fragments that have been received
     for that packet must be discarded.  If the first fragment
     (i.e., the one with a Fragment Offset of zero) has been
     received, an ICMP Time Exceeded -- Fragment Reassembly Time
     Exceeded message should be sent to the source of that fragment.
-/
/-- The message an error for `cause` about invoking packet `inv` must be (RFC 4443
3.1-3.4): Destination Unreachable with the code of the cause; Packet Too Big
carrying "The Maximum Transmission Unit of the next-hop link" (RFC 4443 3.2), for a packet larger
than it; Time Exceeded code 0 for a packet whose Hop Limit is 0 or 1 (it reaches
zero when decremented), code 1 for a reassembly timeout, about the first fragment
(a fragment with offset 0 and M = 1; RFC 8200 4.5: sent "If the first fragment
(i.e., the one with a Fragment Offset of zero) has been received"); Parameter
Problem with the code and pointer of an error the invoking packet really has. The
quote is checked by `Icmp6ErrorResponse`. -/
def Icmp6ErrorFor (cfg : Ipv6Config) (inv : Bytes) (cause : Icmp6Cause) (x : Icmp6Message) : Prop :=
  match cause with
  | .tooBig mtu => 0 < mtu ∧ mtu < 2 ^ 32 ∧ 40 + v6PacketPayloadLength inv > mtu ∧
    ∃ q, x = .packetTooBig (BitVec.ofNat 32 mtu) q
  | .hopLimitExceeded => v6HopLimit inv ≤ 1 ∧ ∃ q, x = .timeExceeded 0 q
  | .reassemblyTimeout =>
    (∃ e ∈ (ipv6Walk cfg inv).exts, ∃ i, e.ext = .fragment 0 true i) ∧
    ∃ q, x = .timeExceeded 1 q
  | .headerError e =>
    Ipv6HasError cfg inv e ∧
    match e.report with
    | .parameterProblem c p => ∃ q, x = .parameterProblem (BitVec.ofNat 8 c) (BitVec.ofNat 32 p) q
    | .silent => False
  | c =>
    match c.unreachableCode with
    | some k => ∃ q, x = .destinationUnreachable (BitVec.ofNat 8 k) q
    | none => False

/- RFC text (verbatim):
RFC 4443 3.1:
  Destination Address

  Copied from the Source Address field of the invoking
  packet.
-/
/-- An originated ICMPv6 error packet `out` about arrival `a`, for `cause`: not
forbidden; its destination is "Copied from the Source Address field of the
invoking packet"; source per 2.2; extension headers are allowed and their actual
length is subtracted from the quote budget; the message encodes `x` and is the
message for the cause (`Icmp6ErrorFor`, so
only the codes RFC 4443 and RFC 7112 define: Destination Unreachable 0-6, Time
Exceeded 0-1, Parameter Problem 0-3, with the pointer of the reported error), and
quotes as much as fits. The Parameter Problem may report an option with action
bits 10 to a multicast destination (the e.3 exception) only for code 2 with the
pointer at that option's type. -/
def Icmp6ErrorResponse (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (cause : Icmp6Cause) (out : Bytes) (x : Icmp6Message) : Prop :=
  let src := BitVec.ofNat 128 (v6Src out)
  let dst := BitVec.ofNat 128 (v6Dst out)
  let exception := match x with
    | .packetTooBig .. => true
    | .parameterProblem c p _ =>
      decide (c.toNat = 2 ∧ optionAction (byteAt a.packet p.toNat) = 2)
    | _ => false
  a.packet.length ≥ 40 ∧ v6Version a.packet = 6 ∧
  ¬ Icmp6ErrorForbidden a exception ∧
  (cause = .portUnreachable →
    Ipv6DestinedForNode n true (BitVec.ofNat 128 (v6Dst a.packet)) ∧
    ∃ p nh off, ipv6Meaning cfg a.packet = some p ∧ p.tail = .upper nh off) ∧
  Icmp6ErrorFor cfg a.packet cause x ∧
  (∃ p off, Ipv6Encodes cfg p out ∧
    Ipv6NodeMaySend n (!a.onLoopback) p.header ∧
    p.tail = .upper nhIcmpv6 off ∧
    Icmp6Encodes src dst x p.body ∧
    match x with
    | .destinationUnreachable _ q | .packetTooBig _ q | .timeExceeded _ q
    | .parameterProblem _ _ q => Icmp6Quote (off - 40)
        (a.packet.take (v6ErrorInspectLength a.packet)) q
    | _ => False) ∧
  v6Dst out = v6Src a.packet ∧
  Icmp6SourceAddress n (BitVec.ofNat 128 (v6Dst a.packet)) src

/- RFC text (verbatim):
RFC 4443 2.4:
  (e.3) A packet destined to an IPv6 multicast address.  (There are
        two exceptions to this rule: (1) the Packet Too Big Message
        (Section 3.2) to allow Path MTU discovery to work for IPv6
        multicast, and (2) the Parameter Problem Message, Code 2
        (Section 3.4) reporting an unrecognized IPv6 option (see
        Section 4.2 of [IPv6]) that has the Option Type highest-
        order two bits set to 10).
-/
/-- Whether an error has the multicast exception of RFC 4443 2.4(e.3).
This is derived from its actual cause rather than supplied by the caller. -/
def Icmp6Cause.multicastException : Icmp6Cause → Bool
  | .tooBig _ => true
  | .headerError (.optionUnrecognized _ 2) => true
  | _ => false

/- RFC text (verbatim):
RFC 4443 2.4:
  (f) Finally, in order to limit the bandwidth and forwarding costs
      incurred by originating ICMPv6 error messages, an IPv6 node MUST
      limit the rate of ICMPv6 error messages it originates.  This
      situation may occur when a source sending a stream of erroneous
      packets fails to heed the resulting ICMPv6 error messages.

RFC 4443 2.4:
  Rate-limiting mechanisms that cannot cope with bursty traffic
  (e.g., traceroute) are not recommended; for example, a simple
  timer-based implementation, allowing an error message every T
  milliseconds (even with low values for T), is not reasonable.

RFC 4443 2.4:
  A recommended method for implementing the rate-limiting function
  is a token bucket, limiting the average rate of transmission to
  N, where N can be either packets/second or a fraction of the
  attached link's bandwidth, but allowing up to B error messages to
  be transmitted in a burst, as long as the long-term average is
  not exceeded.
-/
/-- The actual report for a forwarding or parsing decision. Mandatory errors
are suppressed only by RFC 4443 2.4(e) or the fixed rate limit in 2.4(f), tested
against the prior emission times with this emission appended. A caller cannot
claim rate exhaustion with a free Boolean. Parameters are positive finite
limits chosen for the node, and the supplied history consists of past sends. -/
def Icmp6ReportFor (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (cause : Icmp6Cause) (required : Prop) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  burst > 0 ∧ perSecond > 0 ∧ (∀ t ∈ past, t ≤ now) ∧
  Icmp6RateLimited burst perSecond past ∧
  match report with
  | some (out, x) =>
    Icmp6RateLimited burst perSecond (past ++ [now]) ∧ Icmp6ErrorResponse cfg n a cause out x
  | none => ¬ required ∨ Icmp6ErrorForbidden a cause.multicastException ∨
    ¬ Icmp6RateLimited burst perSecond (past ++ [now])

/- RFC text (verbatim):
RFC 8200 4.4:
  If, after processing a Routing header of a received packet, an
  intermediate node determines that the packet is to be forwarded onto
  a link whose link MTU is less than the size of the packet, the node
  must discard the packet and send an ICMP Packet Too Big message to
  the packet's Source Address.

RFC 4443 3.2:
  Originating a Packet Too Big Message makes an exception to one of the
  rules as to when to originate an ICMPv6 error message.  Unlike other
  messages, it is sent in response to a packet received with an IPv6
  multicast destination address, or with a link-layer multicast or
  link-layer broadcast address.
-/
/-- Connect IPv6 forwarding decisions to the messages actually emitted (RFC
4443 3.2 and 3.3). Option and routing errors use RFC 8200 4.2 and 4.4's report
requirements. Forwarded packets and silent address discards generate no error. -/
def Icmp6ForwardReport (cfg : Ipv6Config) (inspectHopByHop : Bool)
    (n : Ipv6NodeAddresses) (link : Ipv6OutLink) (a : Ipv6Arrival)
    (outcome : Ipv6ForwardOutcome) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  Ipv6Forward cfg inspectHopByHop link a.packet outcome ∧
  match outcome with
  | .timeExceeded => Icmp6ReportFor cfg n a .hopLimitExceeded True burst perSecond now past report
  | .packetTooBig mtu => Icmp6ReportFor cfg n a (.tooBig mtu) True burst perSecond now past report
  | .addressUnreachable => Icmp6ReportFor cfg n a .addressUnreachable False burst perSecond now past report
  | .headerError e => Icmp6ReportFor cfg n a (.headerError e)
      (¬ e.AllowedReport (v6IsMulticast (v6Dst a.packet)) .silent) burst perSecond now past report
  | _ => report = none

/- RFC text (verbatim):
RFC 8200 4:
  If, as a result of processing a header, the destination node is
  required to proceed to the next header but the Next Header value in
  the current header is unrecognized by the node, it should discard the
  packet and send an ICMP Parameter Problem message to the source of
  the packet, with an ICMP Code value of 1 ("unrecognized Next Header
  type encountered") and the ICMP Pointer field containing the offset
  of the unrecognized value within the original packet.  The same
  action should be taken if a node encounters a Next Header value of
  zero in any header other than an IPv6 header.

RFC 8200 4.2:
  The Option Type identifiers are internally encoded such that their
  highest-order 2 bits specify the action that must be taken if the
  processing IPv6 node does not recognize the Option Type:

RFC 8200 4.4:
  If Segments Left is non-zero, the node must discard the packet and
  send an ICMP Parameter Problem, Code 0, message to the packet's
  Source Address, pointing to the unrecognized Routing Type.

RFC 8200 4.5:
  o  If the length of a fragment, as derived from the fragment
     packet's Payload Length field, is not a multiple of 8 octets
     and the M flag of that fragment is 1, then that fragment must
     be discarded and an ICMP Parameter Problem, Code 0, message
     should be sent to the source of the fragment, pointing to the
     Payload Length field of the fragment packet.
-/
/-- Connect a destination's rejected packet to its required/optional report
(RFC 8200 4, 4.2, 4.4 and 4.5; RFC 4443 2.4). -/
def Icmp6RejectionReport (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (a : Ipv6Arrival)
    (e : Ipv6Error) (burst perSecond now : Nat) (past : List Nat)
    (report : Option (Bytes × Icmp6Message)) : Prop :=
  Ipv6HasError cfg a.packet e ∧
  Icmp6ReportFor cfg n a (.headerError e)
    (¬ e.AllowedReport (v6IsMulticast (v6Dst a.packet)) .silent) burst perSecond now past report

/- RFC text (verbatim):
RFC 4443 2.4:
  (d) In cases where the internet-layer protocol is required to pass an
      ICMPv6 error message to the upper-layer process, the upper-layer
      protocol type is extracted from the original packet (contained in
      the body of the ICMPv6 error message) and used to select the
      appropriate upper-layer process to handle the error.

RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 2.4:
  In cases where it is not possible to retrieve the upper-layer
  protocol type from the ICMPv6 message, the ICMPv6 message is
  silently dropped after any IPv6-layer processing.  One example of
  such a case is an ICMPv6 message with an unusually large amount
  of extension headers that does not have the upper-layer protocol
  type due to truncation of the original packet to meet the minimum
  IPv6 MTU [IPv6] limit.  Another example is an ICMPv6 message with
  an ESP extension header for which it is not possible to decrypt
  the original packet due to either truncation or the
  unavailability of the state necessary to decrypt the packet.
-/
/-- What a node does with a received, accepted ICMPv6 message. -/
inductive Icmp6Action where
  | discard
  /-- Pass to the upper-layer process identified from the invoking packet. -/
  | toUpperLayer (protocol : Nat) (x : Icmp6Message)
  /-- Pass to processes receiving ICMP messages / the ICMPv6 user. -/
  | toIcmpUser (x : Icmp6Message)
  /-- Hand to the protocol that defines this type (ND, MLD, ...). -/
  | toTypeHandler (x : Icmp6Message)
  | reply (out : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4443 4.2:
  The data received in the ICMPv6 Echo Request message MUST be returned
  entirely and unmodified in the ICMPv6 Echo Reply message.

RFC 4443 4.2:
  Code           0

  Identifier     The identifier from the invoking Echo Request message.

RFC 4443 4.2:
  Destination Address

  Copied from the Source Address field of the invoking
  Echo Request packet.

RFC 4443 4.2:
  The source address of an Echo Reply sent in response to a unicast
  Echo Request message MUST be the same as the destination address of
  that Echo Request message.

RFC 4443 4.2:
  An Echo Reply SHOULD be sent in response to an Echo Request message
  sent to an IPv6 multicast or anycast address.  In this case, the
  source address of the reply MUST be a unicast address belonging to
  the interface on which the Echo Request message was received.
-/
/-- The Echo Reply to an Echo Request `req` from `reqSrc` to `reqDst`: "The data
received in the ICMPv6 Echo Request message MUST be returned entirely and
unmodified"; identifier and sequence "from the invoking Echo Request"; destination
"Copied from the Source Address field of the invoking Echo Request packet" (RFC
4443 4.2). "The source address of an Echo Reply sent in response to a unicast
Echo Request message MUST be the same as the destination address of that Echo
Request message", whichever interface that address is on; for a multicast or
anycast request "the source address of the reply MUST be a unicast address
belonging to the interface on which the Echo Request message was received" (one
that is not an anycast address, as in 2.2 (b)). An Echo Request delivered to this
node with a destination that is neither multicast nor one of its anycast
addresses was sent to one of its unicast addresses. -/
/- RFC text (verbatim):
RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.
-/
def Icmp6EchoReplyFor (cfg : Ipv6Config) (n : Ipv6NodeAddresses) (reqSrc reqDst : BitVec 128)
    (req : Bytes) (out : Bytes) (onLoopback : Bool := false) : Prop :=
  reqSrc.toNat ≠ v6Unspecified ∧
  v6IsMulticast reqSrc.toNat = false ∧
  (onLoopback = false → reqSrc.toNat ≠ v6Loopback) ∧
  ∃ c id sq data, icmp6Meaning req = some (.echoRequest c id sq data) ∧
    let src := BitVec.ofNat 128 (v6Src out)
    (∃ p off, Ipv6Encodes cfg p out ∧
      Ipv6NodeMaySend n (!onLoopback) p.header ∧
      p.tail = .upper nhIcmpv6 off ∧
      Icmp6Encodes src reqSrc (.echoReply 0 id sq data) p.body) ∧
    BitVec.ofNat 128 (v6Dst out) = reqSrc ∧
    ((v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) →
       n.ownUnicastOnIface src ∧ n.ownUnicast src ∧ ¬ n.ownAnycast src ∧
       src.toNat ≠ 0 ∧ v6IsMulticast src.toNat = false) ∧
    (¬ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst) → src = reqDst)

/- RFC text (verbatim):
RFC 4443 2.4:
  (a) If an ICMPv6 error message of unknown type is received at its
      destination, it MUST be passed to the upper-layer process that
      originated the packet that caused the error, where this can be
      identified (see Section 2.4, (d)).

RFC 4443 3.1:
  Upper Layer Notification

  A node receiving the ICMPv6 Destination Unreachable message MUST
  notify the upper-layer process if the relevant process can be
  identified (see Section 2.4, (d)).

RFC 4443 2.4:
  In cases where it is not possible to retrieve the upper-layer
  protocol type from the ICMPv6 message, the ICMPv6 message is
  silently dropped after any IPv6-layer processing.  One example of
  such a case is an ICMPv6 message with an unusually large amount
  of extension headers that does not have the upper-layer protocol
  type due to truncation of the original packet to meet the minimum
  IPv6 MTU [IPv6] limit.  Another example is an ICMPv6 message with
  an ESP extension header for which it is not possible to decrypt
  the original packet due to either truncation or the
  unavailability of the state necessary to decrypt the packet.

RFC 4443 2.4:
  (b) If an ICMPv6 informational message of unknown type is received,
      it MUST be silently discarded.

RFC 4443 4.1:
  Description

  Every node MUST implement an ICMPv6 Echo responder function that
  receives Echo Requests and originates corresponding Echo Replies.  A
  node SHOULD also implement an application-layer interface for
  originating Echo Requests and receiving Echo Replies, for diagnostic
  purposes.

RFC 4443 4.2:
  An Echo Reply SHOULD be sent in response to an Echo Request message
  sent to an IPv6 multicast or anycast address.  In this case, the
  source address of the reply MUST be a unicast address belonging to
  the interface on which the Echo Request message was received.

RFC 4443 4.2:
  Upper Layer Notification

  Echo Reply messages MUST be passed to the process that originated an
  Echo Request message.  An Echo Reply message MAY be passed to
  processes that did not originate the Echo Request message.
-/
/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST silently ignore the following Neighbor Discovery and
  SEcure Neighbor Discovery messages if the packets carrying them
  include an IPv6 Fragmentation Header:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/
/-- ICMPv6 types that RFC 6980 section 5 forbids accepting in any packet that
included an IPv6 Fragmentation Header (NS 135, NA 136, RS 133, RA 134,
Redirect 137, CPS 148). -/
def icmp6NdNoFragmentType (t : Nat) : Bool :=
  (133 ≤ t && t ≤ 137) || t == 148

/-- Allowed actions for a received ICMPv6 message (RFC 4443 2.4, 3, 4):

* (a) an error message of unknown type "MUST be passed to the upper-layer process
  that originated the packet that caused the error, where this can be
  identified"; every known error type: "MUST notify the upper-layer process if
  the relevant process can be identified"; otherwise (d) "silently dropped".
* (b) "If an ICMPv6 informational message of unknown type is received, it MUST
  be silently discarded" (types recognized by another spec at this node go to
  it).
* Echo Request: "Every node MUST implement an ICMPv6 Echo responder function" (4.1);
  "An Echo Reply SHOULD be sent in response to an Echo Request message sent to an
  IPv6 multicast or anycast address" (4.2), so discarding is allowed only for a
  multicast destination or one of the node's anycast addresses.
* Echo Reply: "MUST be passed to the process that originated an Echo Request".
* A message breaking a may-reject rule may instead be rejected by the decoder
  (`Icmp6ReceiverContract`). -/
def Icmp6MessageAction (cfg : Ipv6Config) (recognizesType : Nat → Bool) (n : Ipv6NodeAddresses)
    (reqSrc reqDst : BitVec 128) (m : Bytes) (x : Icmp6Message) (act : Icmp6Action)
    (onLoopback : Bool := false) (hadFragmentHeader : Bool := false) : Prop :=
  icmp6Meaning m = some x ∧
  if hadFragmentHeader = true ∧ icmp6NdNoFragmentType (icmpType m) = true then
    act = .discard
  else
  match x with
  | .destinationUnreachable _ q | .packetTooBig _ q | .timeExceeded _ q
  | .parameterProblem _ _ q =>
    match deliveredQuotedProtocol6 q with
    | some p => act = .toUpperLayer p x
    | none => act = .discard
  | .otherError t _ b =>
    -- `b` starts at octet 4; every ICMPv6 error format (RFC 4443 3.1-3.4) has a
    -- 32-bit type-specific field at octets 4-7 and the invoking packet from octet
    -- 8, so the protocol is "extracted from the original packet" (RFC 4443 2.4) at `b.drop 4`
    if recognizesType t.toNat then act = .toTypeHandler x
    else match deliveredQuotedProtocol6 (b.drop 4) with
      | some p => act = .toUpperLayer p x
      | none => act = .discard
  | .echoRequest .. =>
    (∃ out, act = .reply out ∧ Icmp6EchoReplyFor cfg n reqSrc reqDst m out onLoopback) ∨
    (act = .discard ∧ (v6IsMulticast reqDst.toNat = true ∨ n.ownAnycast reqDst ∨
      reqSrc.toNat = v6Unspecified ∨ v6IsMulticast reqSrc.toNat = true ∨
      (onLoopback = false ∧ reqSrc.toNat = v6Loopback)))
  | .echoReply .. => act = .toIcmpUser x
  | .otherInformational t _ _ =>
    if recognizesType t.toNat then act = .toTypeHandler x else act = .discard

/- RFC text (verbatim):
RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.

RFC 8201 4:
  Nodes should appropriately validate the payload of ICMPv6 PTB
  messages to ensure these are received in response to transmitted
  traffic (i.e., a reported error condition that corresponds to an IPv6
  packet actually sent by the application) per [ICMPv6].
-/
/-- The allowed actions for a received ICMPv6 message at a node: those of RFC
4443 (`Icmp6MessageAction`), and one more for a Packet Too Big at a node that
does Path MTU Discovery. RFC 8201 4: "If a node receives a Packet Too Big
message reporting a next-hop MTU that is less than the IPv6 minimum link MTU,
it must discard it", and "Nodes should appropriately validate the payload of
ICMPv6 PTB messages to ensure these are received in response to transmitted
traffic". `tooBigRefused` is that node's verdict on this message: it reports
less than 1280 octets or quotes nothing the node sent. Such a message is
discarded and reaches no upper layer. -/
def Icmp6AllowedAction (cfg : Ipv6Config) (recognizesType : Nat → Bool) (tooBigRefused : Bool)
    (n : Ipv6NodeAddresses) (reqSrc reqDst : BitVec 128) (m : Bytes) (x : Icmp6Message)
    (act : Icmp6Action) (onLoopback : Bool := false) (hadFragmentHeader : Bool := false) : Prop :=
  match x with
  | .packetTooBig mtu _ =>
    if mtu.toNat < ipv6MinMtu ∨ tooBigRefused = true then
      icmp6Meaning m = some x ∧ act = .discard
    else
      Icmp6MessageAction cfg recognizesType n reqSrc reqDst m x act onLoopback hadFragmentHeader
  | _ => Icmp6MessageAction cfg recognizesType n reqSrc reqDst m x act onLoopback hadFragmentHeader

/- RFC text (verbatim):
RFC 4443 3.1:
  A Destination Unreachable message SHOULD be generated by a router, or
  by the IPv6 layer in the originating node, in response to a packet
  that cannot be delivered to its destination address for reasons other
  than congestion.  (An ICMPv6 message MUST NOT be generated if a
  packet is dropped due to congestion.)
-/
/-- "An ICMPv6 message MUST NOT be generated if a packet is dropped due to
congestion" (RFC 4443 3.1). -/
def Icmp6NotForCongestion (droppedForCongestion : Bool) (originated : Bool) : Prop :=
  droppedForCongestion = true → originated = false

/-- RFC 2675 section 5.2: a large urgent offset inside the segment needs a split. -/
example : ¬ JumboTcpUrgentSend 70000 80000 65535 none := by
  simp [JumboTcpUrgentSend]

/-- RFC 4443 2.4(c): extension headers cannot consume more than the entire
error packet's MTU budget while satisfying the quotation obligation. -/
example (q inv : Bytes) : ¬ Icmp6Quote 1233 inv q := by
  simp [Icmp6Quote, ipv6MinMtu]

/-! ## RFC examples and rejection checks

The RFC diagrams leave addresses, payload octets and checksum values open.
These fixtures choose documentation addresses, zero TOS and explicit data.
Declared lengths, identifiers, TTLs, offsets and option boundaries come from
the diagrams. The checks use the spec's interpretation and error predicates.
-/

namespace RfcExamples

set_option maxRecDepth 4096

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def forwarded : Bytes := header 5 472 0 119 6 ++ List.replicate 452 42
example : match ipv4Meaning original, ipv4Meaning forwarded with
    | some a, some b => Ipv4TtlForward (some 4) a b
    | _, _ => False := by
  have a : (ipv4Meaning original).map (fun d => d.header.ttl.toNat) = some 123 := by
    decide +kernel
  have b : (ipv4Meaning forwarded).map (fun d => d.header.ttl.toNat) = some 119 := by
    decide +kernel
  cases ha : ipv4Meaning original with
  | none => simp [ha] at a
  | some x =>
    cases hb : ipv4Meaning forwarded with
    | none => simp [hb] at b
    | some y =>
      simp only [ha, Option.map_some, Option.some.injEq] at a
      simp only [hb, Option.map_some, Option.some.injEq] at b
      simp only [Ipv4TtlForward, a, b]
      decide

/-- RFC 1122 section 3.2.1.8(c), correct form A and incorrect form B,
instantiated with S=1, D=9, and gateways 2,3,4. -/
example : OriginatedSourceRoute [2, 3, 4] 9 2 4 [3, 4, 9] := by
  exact ⟨2, [3, 4], rfl, rfl, rfl, rfl⟩

example : ¬ OriginatedSourceRoute [2, 3, 4] 9 2 8 [1, 3, 4, 9] := by
  simp [OriginatedSourceRoute]

example : ReturnSourceRoute 1 [2, 3, 4] 4 [3, 2, 1] ∧
    ReturnSourceRoute 1 [1, 2, 3, 4] 4 [3, 2, 1] := by
  simp [ReturnSourceRoute]

/-- RFC 1122 3.2.2.8(a), (b): a value on a 60 Hz clock, 16 ms behind the
operator-set clock within the same 64 ms step, is standard; one a full step
behind is not. -/
example : StandardTimestamp 3600050 3600034 ∧ ¬ StandardTimestamp 3600050 3599986 := by
  unfold StandardTimestamp
  decide

/-- RFC 1122 3.2.1.8(e): a node whose time is a full 64 ms step behind its
operator-set clock may not stamp a Timestamp option with it when forwarding. -/
example (sr : Ipv4Option) (after : List Ipv4Option) :
    ¬ Ipv4ForwardedOptions
      { outgoingAddress := 0, timestampTime := some 3599986, clockMs := 3600050,
        residenceSeconds := none, arrivalInterface := 0, outgoingInterface := 0 }
      sr [.timestamp 5 0 0 [0, 0, 0, 0]] after := by
  rintro ⟨hlen, hall⟩
  match after, hlen with
  | [op'], _ =>
    have h := hall 0 (.timestamp 5 0 0 [0, 0, 0, 0]) op' rfl rfl
    simp only [Ipv4Option.isSourceRoute] at h
    obtain ⟨_, _, _, _, _, hs, _⟩ := h
    exact absurd (hs 3599986 rfl) (by unfold StandardTimestamp; decide)

/-- RFC 1122 3.2.1.8(e), originating host: a composed flag 0 Timestamp option
(pointer 5, one empty slot) leaves with the host's nonstandard timestamp
(high bit set) in the slot and the pointer at 9. -/
example : Ipv4OriginatedOptions 0x0A000001 0 none
    [.timestamp 5 0 0 [0, 0, 0, 0]] [.timestamp 9 0 0 [128, 0, 0, 0]] := by
  refine ⟨fun _ h => (nomatch h), rfl, ?_⟩
  intro i op op' h1 h2
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact ⟨9, 0, [128, 0, 0, 0], 0x80000000, rfl, by unfold TimestampValue; decide,
      by unfold TimestampStep; decide⟩
  | _ + 1 => simp at h1

/-- RFC 1122 3.2.1.8(e), destination host: a received Timestamp option with
room for a stamp may not be passed up unstamped. -/
example (d : Ipv4Datagram) (h : d.header.options = [.timestamp 5 0 0 [0, 0, 0, 0]]) :
    ¬ Ipv4DestinationOptions 0x0A000001 0 none d [.timestamp 5 0 0 [0, 0, 0, 0]] := by
  rintro ⟨-, stamped, hlen, hall, hpass⟩
  rw [h] at hlen hall
  match stamped, hlen with
  | [op'], _ =>
    have hop : op' = .timestamp 5 0 0 [0, 0, 0, 0] := by
      have key : ∀ (p : Ipv4Option → Bool) (x y : Ipv4Option), [y] = [x].filter p → x = y := by
        intro p x y hxy
        by_cases hx : p x = true
        · simp [hx] at hxy; exact hxy.symm
        · simp [hx] at hxy
      exact key _ _ _ hpass
    subst hop
    rcases hall 0 _ _ rfl rfl with ⟨_, _, _, _, heq, _, hstep⟩ | ⟨hnone, -⟩
    · cases heq
      unfold TimestampStep at hstep
      simp at hstep
    · exact hnone ⟨_, 9, 0, [128, 0, 0, 0], 0x80000000, rfl, by unfold TimestampValue; decide,
        by unfold TimestampStep; decide⟩

/-! RFC 1812 3.2 and 4.3.2.7: the same IPv4 octets, a unicast UDP datagram,
arriving in a link-layer unicast frame and in a link-layer multicast frame.
A router may report an error about the first only; a host's list is the
RFC 1122 3.2.2 one, which names link broadcast but not link multicast. -/

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def udpDatagram : Bytes := header 5 28 0 64 17 ++ List.replicate 8 0
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def viaLinkUnicast : Ipv4Arrival := ⟨udpDatagram, .unicast, false⟩
/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the RFC examples section).
-/
def viaLinkMulticast : Ipv4Arrival := ⟨udpDatagram, .multicast, false⟩

example : ¬ Icmp4ErrorSuppressed true (fun _ => False) viaLinkUnicast ∧
    Icmp4ErrorSuppressed true (fun _ => False) viaLinkMulticast ∧
    ¬ Icmp4ErrorSuppressed false (fun _ => False) viaLinkMulticast := by
  simp only [Icmp4ErrorSuppressed, Icmp4ErrorForbidden, v4IsMulticast, v4IsLimitedBroadcast,
    v4IsLoopback, v4IsClassE, v4IsThisNetwork, Ipv4Arrival.linkLayerBroadcast,
    Ipv4Arrival.linkLayerMulticast]
  decide +kernel

/-- RFC 1812 4.3.2.7: a router sends no ICMP error about a packet that
arrived as a link-layer multicast, whatever the cause. -/
theorem router_link_multicast_unanswered (ctx : Icmp4ErrorContext) (a : Ipv4Arrival)
    (router : ctx.isRouter = true) (multicast : a.linkLayerMulticast = true)
    (cause : Icmp4Cause) (out : Ipv4Datagram) (x : Icmp4Message) :
    ¬ Icmp4ErrorResponse ctx a cause out x :=
  fun h => h.2.2.1 (Or.inr ⟨router, multicast⟩)

end RfcExamples

end FictionetSpec.Ip

