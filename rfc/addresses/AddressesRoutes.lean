module
public import WirePrelude
@[expose] public section

/-!
# Shared binary addresses and route selection

| Source | In-scope requirement | Definition |
|---|---|---|
| RFC 791 3.1, Appendix B; RFC 4291 2 | Address widths and network bit order | `Address`, `decodeAddress`, imported `Wire.beNat` |
| RFC 4632 3.1, 5; RFC 4291 2.3 | Explicit prefix length, leading significant bits | `Prefix`, `makePrefix`, `contains`, `network` |
| RFC 4632 5.1 | Longest matching route wins, including default and host routes | `LongestMatch` |
| RFC 4632 5.1 rule 2, 5.2 | Discard aggregate destinations without a more-specific match; explicit discard rows are optional | `AggregateSafe`, `AggregateSelection`, `AggregateObligations` |
| RFC 1122 3.2.1.3 | This-network sources only during initialization; no broadcast or multicast source; own source otherwise | `MaySend4`, `broadcastSource4` |
| RFC 1122 3.2.1.3 | Loopback never appears outside host; invalid sources and foreign destinations are discarded | `MaySend4`, `Receive4` |
| RFC 1122 3.2.1.3, 3.3.6 | Recognize limited and connected directed broadcasts and joined multicast; link broadcast carries IP broadcast/multicast | `Destined4`, `MaySend4` |
| RFC 1122 3.2.1.3(a), 3.3.6 | Recognized zero-form broadcast destinations do not invalidate initialization sources | `broadcast4`, `broadcastSource4`, `MaySend4`, `Receive4` |
| RFC 1122 3.2.1.3(a), 3.3.6 | {0,0} is never sent as a destination unless the interface's send option chose the 0 form; the option is separate from receive recognition and defaults to -1 | `Host4.zeroFormSend`, `zeroBroadcastSend4`, `MaySend4` |
| RFC 3927 2.6.2, 2.7; RFC 1812 5.3.7 | Link-local source or destination never uses a router; never forward link-local, loopback, limited broadcast, network 0, multicast source, or Class E | `MustSendDirect4`, `MayForward4` |
| RFC 4291 2.5.2 | Never assign unspecified; never use as destination or routing-header address; never forward unspecified source | `Assignable6`, `MaySend6`, `RoutingAddress6`, `MayForward6` |
| RFC 4291 2.5.3 | Loopback not assigned to physical interface, never sent outside node or forwarded; external loopback destination dropped | `Assignable6`, `MaySend6`, `MayForward6`, `Destined6` |
| RFC 4291 2.5.6 | Assigned link-local format; never forward link-local source or destination to another link | `Assignable6`, `MayForward6` |
| RFC 4291 2.5.7 | New implementations treat deprecated site-local prefix as ordinary unicast | `classify` |
| RFC 4291 2.6 | Anycast comes from unicast space and is explicitly configured | `Interface6.anycast`, `Interface6Valid` |
| RFC 4291 2.6.1, 2.8 | Routers recognize subnet-router anycast for their configured subnets | `Required6` |
| RFC 4291 2.7 | Never use multicast source or routing-header address | `MaySend6`, `RoutingAddress6` |
| RFC 4291 2.7 | Reserved high flag initialized zero; scope zero not assigned, not originated, and silently dropped; interface-local never sent outside node or accepted externally; scope fifteen treated as global | `MulticastAssignment6`, `MaySend6`, `Destined6`, `effectiveScope6` |
| RFC 4291 2.7; RFC 4007 5 | Multicast forwarding never leaves destination scope; global scope has no boundary | `MayForward6` |
| RFC 4291 2, 2.7.1 | Reserved permanent zero-group addresses never assigned; non-zero-scope transient zero groups remain allowed | `MulticastAssignment6` |
| RFC 4291 2.7.1, 2.8 | Compute and join solicited-node group for every unicast/anycast address on its interface | `solicitedNode6`, `Interface6Valid`, `Required6` |
| RFC 4291 2.8 | Recognize link-local, configured unicast/anycast, loopback, all-nodes, joined groups; routers also all-routers | `Node6Valid`, `Required6`, `Destined6` |
| RFC 4291 2.5.6; RFC 4007 5, 8, 9 | Link-local ownership is interpreted in the arrival link's zone | `Interface6.link`, `Required6` |
| Fictionet table policy | Fixed capacity; full insertion fails unchanged; removal preserves other rows and order | `InsertResult`, `eraseRow`, `ImplementationObligations` |

Scope: binary address values, prefix algebra, address-only host duties, and
selection from an installed forwarding table. Text syntax, interface identifier
generation, address allocation, DAD, ND state/lifetimes, DHCP options, route
advertisements, anycast topology advertisement, routing-header processing, TTL,
checksums and protocol delivery remain with their protocol/engine specs. This
does not reintroduce classful assumptions into CIDR or equate a prefix with an
on-link determination. Directed broadcasts are supplied by the connected-network
configuration: legacy noncontiguous subnet masks are not CIDR prefixes.

RFC choices: equal-length best routes are all permitted; first/last/metric/ECMP
selection is an implementation choice. The table stores an opaque next-hop
value or discard, and permits duplicate prefixes. Unspecified IPv6 sources
remain possible for protocols that permit them; this package never assigns them.
The RFC 4291 2.7 recommendation against sending to scope fifteen is a SHOULD,
not a rejection requirement. Receive6 preserves the existing IP spec's choice
to discard a source violating a sender rule. No route means no selected route;
ICMP generation belongs to the IP engine.
IPv4 zero-form broadcast compatibility has two separate settings. Receive
recognition (`Host4.directedBroadcast`) may include 0.0.0.0 and other 0 forms.
The per-interface send form (`Host4.zeroFormSend`, default the -1 form) alone
decides whether 0.0.0.0 may be sent as a destination. Neither setting changes
the initialization-source permission of RFC 1122 3.2.1.3(a).

## INTERFACE

Import `AddressesRoutes`. `Address` is bounded and family tagged; `Prefix`
admits every length from zero through the family width. Host bits in a prefix
are ignored. `makePrefix` rejects excess lengths, never clamps them.
`decodeAddress` requires the exact octet count and never pads or truncates.
`contains` never matches across families, including IPv4-mapped IPv6 values.
`LongestMatch` specifies both a present result and the absence of any match.
`Action.discard` remains a successful lookup, distinct from no route.
Binary input is `Wire.Bytes` from the shared prelude, whose `Wire.beNat`
is the only byte-order definition used here. This package imports no translation.

Host predicates are address decisions on otherwise decoded packets, not entire
packet validity. `Receive4` and `Receive6` say whether an address decision may
deliver, rather than require delivery despite unrelated packet errors.
`Host4.directedBroadcast` lists the connected broadcast destinations the
interface recognizes on receive, including any legacy zero forms.
`broadcast4` recognizes those destinations; `broadcastSource4` excludes
0.0.0.0, whose use as an initialization source is independent of broadcast
compatibility. `Host4.zeroFormSend` is the separate send-form option, false
(the -1 form) by default. `MaySend4` admits destination 0.0.0.0 only when that
option is true, still requires initialization for every this-network source,
and rejects every nonzero this-network destination.
`Receive4` cannot infer sender initialization state from an address; the protocol
validates initialization traffic. Node6
interface indices and scoped region numbers are deployment data. Region zero
has no special meaning. Each scope's regions are equivalence classes of links;
the network owner supplies their actual administrative boundaries. Interface
and link-local scopes have explicit constraints independent of those numbers.
Global scope, including reserved scope fifteen, ignores region labels because
it has exactly one zone and no boundary (RFC 4007 5).
`Interface6.link` identifies that interface's link-local zone. Different
interfaces on one link share a label; different links must have different
labels. A link-local address assigned on another link is not a local destination
in the arrival zone. Global unicast/anycast ownership remains node-wide.

`Operations` describes the implementation boundary. Its `rows` is an observation,
not a second implementation. `Reachable` includes every sequence of insertions
and removals, with arbitrary route values and indices. The final structure
requires exact address/prefix/classification behavior, all address duty decisions,
and total, bounded table behavior. `Except.error ()` represents any translated
failure, including panic; the obligations require `Except.ok` on every input.
A code proof must instantiate these fields
over translated functions; spec examples below are not code refinement proofs.

`RouteObligations` is the raw table contract. A router that generates aggregates
must additionally implement `AggregateOperations` and prove `AggregateObligations`,
included in the final structure. Configuration takes the locally generated
prefixes explicitly, not an inferred subset of installed rows. It accepts every
bounded configuration. Subsequent row updates retain that list and accept every
bounded replacement. Its lookup uses the raw table's actual longest-match
selection, retaining that result when it is safe for every generated aggregate
and discarding otherwise. `none` at this router boundary discards the packet;
it must not trigger a fallback through the raw table. An explicit discard row
is an optional way to make the raw selection safe. Full coverage by more-specific
forwarding routes needs no discard row. Withdrawing an aggregate requires explicit
reconfiguration. Raw table mutators and lookup are internal to this wrapper,
not router entry points. The wrapper must be proved over its translation;
the raw table proof alone does not discharge this rule.
-/

namespace AddressesRoutes

/-- RFC 791 3.1 and RFC 4291 2: exactly 32 or 128 bits. -/
inductive Address where
  | v4 (bits : BitVec 32)
  | v6 (bits : BitVec 128)
  deriving DecidableEq, Repr

/-- RFC 791 3.1 and RFC 4291 2: family width. -/
def Address.width : Address → Nat
  | .v4 _ => 32
  | .v6 _ => 128

/-- RFC 791 Appendix B and RFC 4291 2.2: high-order bit first. -/
def Address.value : Address → Nat
  | .v4 a => a.toNat
  | .v6 a => a.toNat

/-- RFC 791 3.1 and RFC 4291 2: exact binary widths, no implicit conversion. -/
def decodeAddress (ipv6 : Bool) (bytes : Wire.Bytes) : Option Address :=
  if ipv6 then
    if bytes.length = 16 then some (.v6 (BitVec.ofNat 128 (Wire.beNat bytes))) else none
  else
    if bytes.length = 4 then some (.v4 (BitVec.ofNat 32 (Wire.beNat bytes))) else none

/-- RFC 4632 3.1 and RFC 4291 2.3: prefix length includes both endpoints. -/
structure Prefix where
  address : Address
  length : Fin (address.width + 1)
  deriving DecidableEq, Repr

/-- RFC 4632 3.1 and RFC 4291 2.3: lengths beyond the family width are invalid. -/
def makePrefix (address : Address) (length : Nat) : Option Prefix :=
  if h : length < address.width + 1 then some ⟨address, ⟨length, h⟩⟩ else none

/-- RFC 4632 3.1 and RFC 4291 2.3: trailing bits do not participate. -/
def contains (p : Prefix) (address : Address) : Bool :=
  p.address.width == address.width &&
    p.address.value / 2 ^ (address.width - p.length.val) ==
      address.value / 2 ^ (address.width - p.length.val)

/-- RFC 4632 3.1 and RFC 4291 2.3: representative with all host bits cleared. -/
def network (p : Prefix) : Address :=
  let shift := p.address.width - p.length.val
  let value := p.address.value / 2 ^ shift * 2 ^ shift
  match p.address with
  | .v4 _ => .v4 (BitVec.ofNat 32 value)
  | .v6 _ => .v6 (BitVec.ofNat 128 value)

/-- RFC 1122 3.2.1.3 and RFC 4291 2.4: requested special ranges. -/
inductive AddressClass where
  | unspecified | loopback | multicast | linkLocal | limitedBroadcast | ordinary
  deriving DecidableEq, Repr

/-- RFC 1122 3.2.1.3; RFC 3927 2.7; RFC 4291 2.4, 2.5.2, 2.5.3, 2.5.6, 2.7.
FE80::/10 is the classification range, not the stricter assignment format. -/
def classify : Address → AddressClass
  | .v4 a =>
      let n := a.toNat
      if n = 0 then .unspecified
      else if n / 2 ^ 24 = 127 then .loopback
      else if n / 2 ^ 28 = 14 then .multicast
      else if n / 2 ^ 16 = 0xa9fe then .linkLocal
      else if n = 0xffffffff then .limitedBroadcast
      else .ordinary
  | .v6 a =>
      let n := a.toNat
      if n = 0 then .unspecified
      else if n = 1 then .loopback
      else if n / 2 ^ 120 = 255 then .multicast
      else if n / 2 ^ 118 = 0x3fa then .linkLocal
      else .ordinary

/-- RFC 1122 3.2.1.3 (a), (b): all of 0/8, beyond the single unspecified value. -/
def thisNetwork4 (a : BitVec 32) : Bool := a.toNat / 2 ^ 24 == 0

/-- RFC 1122 3.2.1.3, 3.3.6: connected broadcasts and membership are interface data.
`directedBroadcast` is receive recognition: the broadcast destinations this
interface accepts, which may include legacy zero forms ("All hosts SHOULD ...
recognize and accept" them). `zeroFormSend` is the separate per-interface send
option of RFC 1122 3.3.6 ("A host MAY optionally have a configuration option to
choose the 0 or the -1 form of broadcast address, for each physical interface,
but this option SHOULD default to the standard (-1) form"): `true` chooses the
0 form, and the default `false` is the standard -1 form. -/
structure Host4 where
  own : List (BitVec 32)
  directedBroadcast : List (BitVec 32)
  groups : List (BitVec 32)
  zeroFormSend : Bool := false

/-- RFC 1122 3.2.1.3 (c)-(f), 3.3.6: standard and recognized legacy destinations. -/
def broadcast4 (host : Host4) (a : BitVec 32) : Bool :=
  classify (.v4 a) == .limitedBroadcast || host.directedBroadcast.contains a

/-- RFC 1122 3.2.1.3(a), 3.3.6: the limited broadcast in the 0 form, {0,0},
may be sent as a destination only when this interface's send option chose the
0 form. Recognizing {0,0} on receive does not permit sending to it. -/
def zeroBroadcastSend4 (host : Host4) (a : BitVec 32) : Bool :=
  a == 0#32 && host.zeroFormSend

/-- RFC 1122 3.2.1.3 (a), (c)-(f): a zero source denotes the initializing host,
even when zero is also recognized as a legacy broadcast destination. -/
def broadcastSource4 (host : Host4) (a : BitVec 32) : Bool :=
  a != 0#32 && broadcast4 host a

/-- RFC 1122 3.2.1.3, 3.3.6: sender address restrictions only, not TTL or wire
validity. The only this-network destination exception is {0,0} on an interface
whose 3.3.6 send option chose the 0 form; that destination is then the
interface's limited broadcast, so it may go to a link broadcast address. -/
abbrev MaySend4 (host : Host4) (initializing outside linkBroadcast : Bool)
    (source destination : BitVec 32) : Prop :=
  ((host.own.contains source = true ∧ thisNetwork4 source = false) ∨
    (initializing = true ∧ thisNetwork4 source = true)) ∧
  broadcastSource4 host source = false ∧ classify (.v4 source) ≠ .multicast ∧
  (thisNetwork4 destination = false ∨ zeroBroadcastSend4 host destination = true) ∧
  (outside = true → classify (.v4 source) ≠ .loopback ∧
    classify (.v4 destination) ≠ .loopback) ∧
  (linkBroadcast = true → broadcast4 host destination = true ∨
    zeroBroadcastSend4 host destination = true ∨
    classify (.v4 destination) = .multicast)

/-- RFC 1122 3.2.1.3: recognize local, broadcast, and joined multicast destinations. -/
abbrev Destined4 (host : Host4) (external : Bool) (destination : BitVec 32) : Prop :=
  (external = true → classify (.v4 destination) ≠ .loopback) ∧
  (host.own.contains destination = true ∨ broadcast4 host destination = true ∨
    (classify (.v4 destination) = .multicast ∧ host.groups.contains destination = true))

/-- RFC 1122 3.2.1.3: silently discard invalid source or nonlocal destination. -/
def Receive4 (host : Host4) (external : Bool) (source destination : BitVec 32)
    (deliver : Bool) : Prop :=
  deliver = decide (Destined4 host external destination ∧
    broadcastSource4 host source = false ∧ classify (.v4 source) ≠ .multicast ∧
    (external = true → classify (.v4 source) ≠ .loopback))

/-- RFC 3927 2.6.2: either link-local endpoint forces direct link resolution.
The destination 169.254.255.255 uses link broadcast, not unicast ARP. -/
def MustSendDirect4 (source destination : BitVec 32) : Bool :=
  classify (.v4 source) == .linkLocal || classify (.v4 destination) == .linkLocal

/- RFC text (verbatim):
RFC 1812 5.3.7:
  An IP destination address is invalid if it is among those defined as
  illegal destinations in 4.2.3.1, or is a Class E address (except
  255.255.255.255).
-/
/-- RFC 1812 5.3.7: Class E address space (`240.0.0.0/4`, excluding limited
broadcast `255.255.255.255`). -/
def classE4 (a : BitVec 32) : Bool :=
  a.toNat / 2 ^ 28 == 15 && a.toNat != 0xffffffff

/- RFC text (verbatim):
RFC 1812 5.3.7:
  An IP source address is invalid if it is a special IP address, as
  defined in 4.2.2.11 or 5.3.7, or is not a unicast address.

  An IP destination address is invalid if it is among those defined as
  illegal destinations in 4.2.3.1, or is a Class E address (except
  255.255.255.255).

  A router SHOULD NOT forward any packet that has an invalid IP source
  address or a source address on network 0.  A router SHOULD NOT
  forward, except over a loopback interface, any packet that has a
  source address on network 127.  A router MAY have a switch that
  allows the network manager to disable these checks.  If such a switch
  is provided, it MUST default to performing the checks.

  A router SHOULD NOT forward any packet that has an invalid IP
  destination address or a destination address on network 0.  A router
  SHOULD NOT forward, except over a loopback interface, any packet that
  has a destination address on network 127.  A router MAY have a switch
  that allows the network manager to disable these checks.  If such a
  switch is provided, it MUST default to performing the checks.
-/
/-- RFC 3927 2.7, RFC 1122 3.2.1.3 and RFC 1812 5.3.7: no forwarding of
link-local, loopback, limited broadcast, network 0 (`0.0.0.0/8`), multicast
source, or Class E (`240.0.0.0/4`) addresses. Multicast destination forwarding
policy is separate. -/
abbrev MayForward4 (source destination : BitVec 32) : Prop :=
  MustSendDirect4 source destination = false ∧
  thisNetwork4 source = false ∧ thisNetwork4 destination = false ∧
  classify (.v4 source) ≠ .loopback ∧ classify (.v4 destination) ≠ .loopback ∧
  classify (.v4 source) ≠ .limitedBroadcast ∧ classify (.v4 destination) ≠ .limitedBroadcast ∧
  classify (.v4 source) ≠ .multicast ∧
  classE4 source = false ∧ classE4 destination = false

/-- RFC 4291 2.7: four-bit multicast scope field. -/
def scope6 (a : BitVec 128) : Nat := a.toNat / 2 ^ 112 % 16

/-- RFC 4291 2.7: reserved scope fifteen is treated as global, not rejected. -/
def effectiveScope6 (a : BitVec 128) : Nat := if scope6 a = 15 then 14 else scope6 a

/-- RFC 4291 2.7.1: interface-local and link-local all-nodes addresses. -/
def allNodes6 (a : BitVec 128) : Bool :=
  a.toNat == 0xff010000000000000000000000000001 ||
  a.toNat == 0xff020000000000000000000000000001

/-- RFC 4291 2.7.1: interface-local, link-local and site-local all-routers addresses. -/
def allRouters6 (a : BitVec 128) : Bool :=
  a.toNat == 0xff010000000000000000000000000002 ||
  a.toNat == 0xff020000000000000000000000000002 ||
  a.toNat == 0xff050000000000000000000000000002

/-- RFC 4291 2.7.1: FF02::1:FF00:0/104 plus the target's last 24 bits. -/
def solicitedNode6 (a : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (0xff0200000000000000000001ff000000 + a.toNat % 2 ^ 24)

/-- RFC 4291 2.5.2, 2.5.3, 2.5.6: unicast/anycast assignment, not multicast.
An address in FE80::/10 is assignable only with its intervening 54 bits zero. -/
abbrev Assignable6 (physical : Bool) (a : BitVec 128) : Prop :=
  a.toNat ≠ 0 ∧ classify (.v6 a) ≠ .multicast ∧
  (physical = true → a.toNat ≠ 1) ∧
  (classify (.v6 a) = .linkLocal → a.toNat / 2 ^ 64 = 0xfe80000000000000)

/- RFC text (verbatim):
RFC 4291 2.7:
  0  reserved

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.
-/
/-- RFC 4291 2.7, 2.7.1: reserved flag/scope/group values and predefined group scopes.
The R and P flag meanings are delegated to RFC 3956 and RFC 3306. -/
abbrev MulticastAssignment6 (a : BitVec 128) : Prop :=
  classify (.v6 a) = .multicast ∧ a.toNat / 2 ^ 119 % 2 = 0 ∧
  scope6 a ≠ 0 ∧
  (a.toNat / 2 ^ 116 % 2 = 0 →
    a.toNat % 2 ^ 112 ≠ 0 ∧
    (a.toNat % 2 ^ 112 = 1 → allNodes6 a = true) ∧
    (a.toNat % 2 ^ 112 = 2 → allRouters6 a = true) ∧
    (a.toNat % 2 ^ 112 / 2 ^ 24 = 0x1ff → scope6 a = 2))

/-- RFC 4291 2.5.2 and 2.7: neither unspecified nor multicast in Routing headers. -/
abbrev RoutingAddress6 (a : BitVec 128) : Prop :=
  a.toNat ≠ 0 ∧ classify (.v6 a) ≠ .multicast

/-- RFC 4291 2.6, 2.7.1 and 2.8: ownership and groups on one interface.
Anycast is explicit configuration, never guessed from an address's bits. -/
structure Interface6 where
  physical : Bool
  loopback : Bool := false
  /-- RFC 4007 5, 8: link-local zone, shared by interfaces on the same link. -/
  link : Nat := 0
  unicast : List (BitVec 128)
  anycast : List (BitVec 128)
  groups : List (BitVec 128)
  routerSubnets : List Prefix
  deriving DecidableEq

/-- RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.6 and 2.7.1: valid assignments,
explicit anycast and mandatory solicited-node membership. -/
abbrev Interface6Valid (iface : Interface6) : Prop :=
  (∀ a ∈ iface.unicast ++ iface.anycast, Assignable6 iface.physical a) ∧
  (∀ a ∈ iface.unicast ++ iface.anycast, solicitedNode6 a ∈ iface.groups) ∧
  (∀ a ∈ iface.groups, MulticastAssignment6 a) ∧
  (∀ p ∈ iface.routerSubnets, ∃ a ∈ iface.anycast, network p = .v6 a)

instance (iface : Interface6) : Decidable (Interface6Valid iface) := by
  unfold Interface6Valid
  -- One search per conjunct.
  exact instDecidableAnd (dq := instDecidableAnd (dq := instDecidableAnd))

/-- RFC 4291 2.8: a host or router with per-interface ownership. -/
structure Node6 where
  router : Bool
  interfaces : List Interface6

/-- RFC 4291 2.8: every interface except loopback has its required link-local
address, including virtual links. Loopback is not physical (2.5.3).
Router subnet configuration is absent on hosts. -/
abbrev Node6Valid (node : Node6) : Prop :=
  (∀ iface ∈ node.interfaces, Interface6Valid iface ∧
    (iface.loopback = false → ∃ a ∈ iface.unicast, classify (.v6 a) = .linkLocal) ∧
    (iface.loopback = true → iface.physical = false) ∧
    (node.router = false → iface.routerSubnets = []))

instance (node : Node6) : Decidable (Node6Valid node) := by
  unfold Node6Valid
  infer_instance

/-- RFC 4291 2.5.6, 2.6.1, 2.7.1, 2.8; RFC 4007 5, 8, 9: destinations
recognized in the arrival zone. Global ownership is node-wide; link-local
ownership is restricted to interfaces on the arrival link. Subnet-router
anycast uses the subnet prefix with every following bit zero. -/
abbrev Required6 (node : Node6) (iface : Interface6) (a : BitVec 128) : Prop :=
  a ∈ iface.unicast ∨ a ∈ iface.anycast ∨ a.toNat = 1 ∨
  (∃ owned ∈ node.interfaces, a ∈ owned.unicast ++ owned.anycast ∧
    (classify (.v6 a) = .linkLocal → owned.link = iface.link)) ∨
  allNodes6 a = true ∨ a ∈ iface.groups ∨
  (∃ u ∈ iface.unicast ++ iface.anycast, a = solicitedNode6 u) ∨
  (node.router = true ∧ (allRouters6 a = true ∨
    ∃ p ∈ iface.routerSubnets, network p = .v6 a))

/- RFC text (verbatim):
RFC 4291 2.7:
  Interface-Local scope spans only a single interface on a node
  and is useful only for loopback transmission of multicast.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.
-/
/-- RFC 4291 2.5.2, 2.5.3 and 2.7: mandatory destination exclusions. -/
abbrev Destined6 (node : Node6) (iface : Interface6) (external : Bool)
    (destination : BitVec 128) : Prop :=
  destination.toNat ≠ 0 ∧ (external = true → destination.toNat ≠ 1) ∧
  (classify (.v6 destination) = .multicast → scope6 destination ≠ 0) ∧
  (external = true → classify (.v6 destination) = .multicast → scope6 destination ≠ 1) ∧
  Required6 node iface destination

/-- RFC 4291 2.5.3 and 2.7: sender violations a receiver may discard.
An unspecified source remains allowed for address initialization protocols. -/
abbrev BadSource6 (external : Bool) (source : BitVec 128) : Prop :=
  classify (.v6 source) = .multicast ∨ (external = true ∧ source.toNat = 1)

/-- RFC 4291 2.5.3 and 2.7: forbidden destinations are dropped; a source
violating a sender rule may be dropped or passed to the upper protocol. -/
def Receive6 (node : Node6) (iface : Interface6) (external : Bool)
    (source destination : BitVec 128) (deliver : Bool) : Prop :=
  if deliver then Destined6 node iface external destination
  else ¬ Destined6 node iface external destination ∨ BadSource6 external source

/-- RFC 4291 2.5.2, 2.5.3, 2.7: address-only origination rules.
Unspecified-source permission must additionally come from the upper protocol. -/
abbrev MaySend6 (node : Node6) (outside : Bool) (source destination : BitVec 128) : Prop :=
  ((∃ iface ∈ node.interfaces, source ∈ iface.unicast ++ iface.anycast) ∨
    source.toNat = 0 ∨ (outside = false ∧ source.toNat = 1)) ∧
  classify (.v6 source) ≠ .multicast ∧ destination.toNat ≠ 0 ∧
  (outside = true → source.toNat ≠ 1 ∧ destination.toNat ≠ 1) ∧
  (classify (.v6 destination) = .multicast → scope6 destination ≠ 0 ∧
    destination.toNat / 2 ^ 119 % 2 = 0 ∧ (scope6 destination = 1 → outside = false))

/-- RFC 4291 2.7 and RFC 4007 5: configured non-global multicast boundaries.
Global scope has a single zone, so its supplied labels are ignored. -/
abbrev ScopeRegions := Nat → Nat → Nat

/-- RFC 4291 2.5.2, 2.5.3, 2.5.6, 2.7 and RFC 4007 5: address-only forwarding.
Interface-local never crosses a node; link-local never crosses a link;
effective global scope has no administrative boundary. -/
abbrev MayForward6 (regions : ScopeRegions) (ingress egress : Nat)
    (source destination : BitVec 128) : Prop :=
  source.toNat ≠ 0 ∧ source.toNat ≠ 1 ∧ destination.toNat ≠ 0 ∧ destination.toNat ≠ 1 ∧
  classify (.v6 source) ≠ .multicast ∧
  ((classify (.v6 source) = .linkLocal ∨ classify (.v6 destination) = .linkLocal) →
    ingress = egress) ∧
  (classify (.v6 destination) = .multicast →
    scope6 destination ≠ 0 ∧ scope6 destination ≠ 1 ∧
    (scope6 destination = 2 → ingress = egress) ∧
    (effectiveScope6 destination ≠ 14 →
      regions (effectiveScope6 destination) ingress = regions (effectiveScope6 destination) egress))

/-- RFC 4632 5.1: a route can forward or intentionally discard. -/
inductive Action (NextHop : Type) where
  | forward (nextHop : NextHop)
  | discard
  deriving DecidableEq, Repr

/-- RFC 4632 5: prefix and length are stored explicitly, alongside the action. -/
structure Route (NextHop : Type) where
  destinationPrefix : Prefix
  action : Action NextHop
  deriving DecidableEq, Repr

/-- RFC 4632 5.1: exact presence, membership, containment and maximality.
All equally specific matches are allowed; absence means no route matches. -/
abbrev LongestMatch {α : Type} (rows : List (Route α)) (destination : Address) :
    Option (Route α) → Prop
  | none => ∀ r ∈ rows, contains r.destinationPrefix destination = false
  | some r => r ∈ rows ∧ contains r.destinationPrefix destination = true ∧
      ∀ other ∈ rows, contains other.destinationPrefix destination = true →
        other.destinationPrefix.length.val ≤ r.destinationPrefix.length.val

/-- RFC 4632 5.1 rule 2: within a generated aggregate, forwarding requires
a more-specific match. Both an absent route and an explicit discard drop the packet.
This is a behavior requirement, independent of discard-row representation. -/
abbrev AggregateSafe {α : Type} (aggregate : Prefix) (destination : Address)
    (selected : Option (Route α)) : Prop :=
  contains aggregate destination = true →
    match selected with
    | none => True
    | some row => row.action = .discard ∨
        aggregate.length.val < row.destinationPrefix.length.val

instance {α : Type} [DecidableEq α] (aggregate : Prefix) (destination : Address)
    (selected : Option (Route α)) : Decidable (AggregateSafe aggregate destination selected) := by
  unfold AggregateSafe
  cases selected <;> infer_instance

/-- RFC 4632 5.1 rule 2, 5.2: preserve a safe longest-match selection;
otherwise discard rather than fall back to a less-specific forwarding route.
An explicit discard row and an implicit aggregate guard are permitted choices. -/
def AggregateSelection {α : Type} (generated : List Prefix) (destination : Address)
    (selected result : Option (Route α)) : Prop :=
  ((∀ p ∈ generated, AggregateSafe p destination selected) ∧ result = selected) ∨
  (¬ (∀ p ∈ generated, AggregateSafe p destination selected) ∧ result = none)

instance {α : Type} [DecidableEq α] (generated : List Prefix) (destination : Address)
    (selected result : Option (Route α)) :
    Decidable (AggregateSelection generated destination selected result) := by
  unfold AggregateSelection
  infer_instance

/-- RFC 4632 5.1 rule 2: every permitted aggregate result obeys the discard duty. -/
theorem aggregate_selection_safe {α : Type} {generated : List Prefix}
    {destination : Address} {selected result : Option (Route α)}
    (h : AggregateSelection generated destination selected result) :
    ∀ p ∈ generated, AggregateSafe p destination result := by
  rcases h with ⟨safe, rfl⟩ | ⟨_, rfl⟩
  · exact safe
  · intro p _ _
    trivial

/-- Fictionet fixed table policy, not a new RFC restriction: insertion appends
one row if capacity permits; a full table refuses without changing any row. -/
abbrev InsertResult {α : Type} (capacity : Nat) (before : List (Route α))
    (row : Route α) (success : Bool) (after : List (Route α)) : Prop :=
  if before.length < capacity then success = true ∧ after = before ++ [row]
  else success = false ∧ after = before

/-- Fictionet fixed table policy: out-of-range removal leaves all rows alone. -/
def eraseRow {α : Type} (rows : List (Route α)) (index : Nat) : List (Route α) :=
  rows.take index ++ rows.drop (index + 1)

/-- Fictionet implementation interface: rows is only the abstract observation.
Any translated failure maps to error; successful returns map to ok. -/
structure RouteOperations (State NextHop : Type) where
  create : Except Unit State
  rows : State → List (Route NextHop)
  lookup : State → Address → Except Unit (Option (Route NextHop))
  insert : State → Route NextHop → Except Unit (Bool × State)
  erase : State → Nat → Except Unit State

/-- Fictionet table reachability includes full-table failure and every index. -/
inductive Reachable {S α : Type} (ops : RouteOperations S α) : S → Prop where
  | create (s) : ops.create = .ok s → Reachable ops s
  | insert (s row success next) : Reachable ops s →
      ops.insert s row = .ok (success, next) → Reachable ops next
  | erase (s index next) : Reachable ops s → ops.erase s index = .ok next → Reachable ops next

/-- RFC 4632 5.1 and Fictionet fixed capacity policy: the route table's complete
target, independent of host configuration and packet processing. -/
structure RouteObligations {S α : Type} (capacity : Nat) (ops : RouteOperations S α) : Prop where
  initialized : ∃ s, ops.create = .ok s ∧ ops.rows s = []
  bounded : ∀ s, Reachable ops s → (ops.rows s).length ≤ capacity
  lookup : ∀ s, Reachable ops s → ∀ destination,
    ∃ result, ops.lookup s destination = .ok result ∧ LongestMatch (ops.rows s) destination result
  insert : ∀ s, Reachable ops s → ∀ row,
    ∃ success next, ops.insert s row = .ok (success, next) ∧
      InsertResult capacity (ops.rows s) row success (ops.rows next)
  erase : ∀ s, Reachable ops s → ∀ index,
    ∃ next, ops.erase s index = .ok next ∧ ops.rows next = eraseRow (ops.rows s) index

/-- RFC 4632 5.1 rule 2, 5.2: router boundary around the raw table.
Configuration explicitly declares local aggregates. Rows and lookup are those
of the same raw table, with aggregate protection applied to its actual lookup
result. Row replacement models any insertion or removal, without withdrawing
those declarations. No raw mutator is exposed here. Refusal is a successful
return, not a panic or an exception. -/
structure AggregateOperations {S α : Type} (table : RouteOperations S α) where
  configure : List Prefix → List (Route α) → Except Unit (Option S)
  generated : S → List Prefix
  replace : S → List (Route α) → Except Unit (Bool × S)
  lookup : S → Address → Except Unit (Option (Route α))

/-- RFC 4632 5.1 rule 2, 5.2: all router states after configuration and every
row update, including removal of explicit discard rows or more-specific routes. -/
inductive AggregateReachable {S α : Type} {table : RouteOperations S α}
    (ops : AggregateOperations table) : S → Prop where
  | configure (generated rows s) : ops.configure generated rows = .ok (some s) →
      AggregateReachable ops s
  | replace (s rows success next) : AggregateReachable ops s →
      ops.replace s rows = .ok (success, next) → AggregateReachable ops next

/-- RFC 4632 5.1 rule 2, 5.2 and Fictionet update policy: bounded updates are
accepted and over-capacity updates leave the state unchanged. Lookup enforces
aggregate protection regardless of row representation. Aggregate withdrawal is
an explicit configuration change, never a side effect of removing a table row. -/
structure AggregateObligations {S α : Type} {table : RouteOperations S α} (capacity : Nat)
    (ops : AggregateOperations table) : Prop where
  configure : ∀ generated rows, ∃ result,
    ops.configure generated rows = .ok result ∧
      match result with
      | none => ¬ rows.length ≤ capacity
      | some s => rows.length ≤ capacity ∧
          ops.generated s = generated ∧ table.rows s = rows
  bounded : ∀ s, AggregateReachable ops s →
    (table.rows s).length ≤ capacity
  lookup : ∀ s, AggregateReachable ops s → ∀ destination,
    ∃ selected result, table.lookup s destination = .ok selected ∧
      LongestMatch (table.rows s) destination selected ∧
      ops.lookup s destination = .ok result ∧
      AggregateSelection (ops.generated s) destination selected result
  replace : ∀ s, AggregateReachable ops s → ∀ rows,
    ∃ success next, ops.replace s rows = .ok (success, next) ∧
      ops.generated next = ops.generated s ∧
      ((success = true ∧ rows.length ≤ capacity ∧
          table.rows next = rows) ∨
        (success = false ∧ ¬ rows.length ≤ capacity ∧ next = s))

/-- RFC 4632 5.1 rule 2: the actual router lookup result satisfies each
generated aggregate's discard duty, including after any row replacement. -/
theorem aggregate_lookup_safe {S α : Type} {table : RouteOperations S α}
    {capacity : Nat} {ops : AggregateOperations table}
    (obligations : AggregateObligations capacity ops) (s : S)
    (reachable : AggregateReachable ops s) (destination : Address) :
    ∃ result, ops.lookup s destination = .ok result ∧
      ∀ p ∈ ops.generated s, AggregateSafe p destination result := by
  obtain ⟨_, result, _, _, actual, selection⟩ := obligations.lookup s reachable destination
  exact ⟨result, actual, aggregate_selection_safe selection⟩

/-- Fictionet capacity policy: bounded input is accepted without requiring a
discard row; aggregate protection is a lookup behavior, not a row invariant. -/
theorem bounded_configuration_accepted {S α : Type} {table : RouteOperations S α}
    {capacity : Nat} {ops : AggregateOperations table}
    (obligations : AggregateObligations capacity ops) (generated : List Prefix)
    (rows : List (Route α)) (bounded : rows.length ≤ capacity) :
    ∃ s, ops.configure generated rows = .ok (some s) ∧
      ops.generated s = generated ∧ table.rows s = rows := by
  obtain ⟨result, actual, config⟩ := obligations.configure generated rows
  cases result with
  | none => exact False.elim (config bounded)
  | some s => exact ⟨s, actual, config.2⟩

/-- RFC address helper interface, extending the independently usable route API. -/
structure Operations (State NextHop : Type) extends RouteOperations State NextHop where
  aggregateRoutes : AggregateOperations toRouteOperations
  decode : Bool → Wire.Bytes → Except Unit (Option Address)
  make : Address → Nat → Except Unit (Option Prefix)
  containment : Prefix → Address → Except Unit Bool
  addressClass : Address → Except Unit AddressClass
  send4 : Host4 → Bool → Bool → Bool → BitVec 32 → BitVec 32 → Except Unit Bool
  receive4 : Host4 → Bool → BitVec 32 → BitVec 32 → Except Unit Bool
  direct4 : BitVec 32 → BitVec 32 → Except Unit Bool
  forward4 : BitVec 32 → BitVec 32 → Except Unit Bool
  assign6 : Bool → BitVec 128 → Except Unit Bool
  routing6 : BitVec 128 → Except Unit Bool
  multicastAssignment6 : BitVec 128 → Except Unit Bool
  solicited6 : BitVec 128 → Except Unit (BitVec 128)
  send6 : Node6 → Bool → BitVec 128 → BitVec 128 → Except Unit Bool
  valid6 : Node6 → Except Unit Bool
  required6 : Node6 → Interface6 → BitVec 128 → Except Unit Bool
  receive6 : Node6 → Interface6 → Bool → BitVec 128 → BitVec 128 → Except Unit Bool
  forward6 : ScopeRegions → Nat → Nat → BitVec 128 → BitVec 128 → Except Unit Bool

/-! ## RFC examples and boundary rejections

RFC 4291 2.3: 2001:0DB8:0:CD30::/60 denotes the same prefix regardless of the
last four bits of CD30 and the following 64 bits. RFC 4632 3.1 explicitly lists
0.0.0.0/0 (default), /31 and /32 (host route); no legacy class restriction.
-/

example : decodeAddress false ([192, 0, 2, 1].map Wire.byte) = some (.v4 0xc0000201#32) := by decide
example : decodeAddress false ([192, 0, 2].map Wire.byte) = none := by decide
example : decodeAddress false ([192, 0, 2, 1, 0].map Wire.byte) = none := by decide
example : decodeAddress true [Wire.byte 0] = none := by decide
example : makePrefix (.v4 0#32) 33 = none := by decide
example : makePrefix (.v6 0#128) 129 = none := by decide
example : contains ⟨.v4 0#32, ⟨0, by decide⟩⟩ (.v4 0xffffffff#32) = true := by decide
example : contains ⟨.v4 0#32, ⟨0, by decide⟩⟩ (.v6 0#128) = false := by decide
example : contains ⟨.v4 0xc0000200#32, ⟨31, by decide⟩⟩ (.v4 0xc0000201#32) = true := by decide
example : contains ⟨.v4 0xc0000200#32, ⟨32, by decide⟩⟩ (.v4 0xc0000201#32) = false := by decide
example : contains ⟨.v6 0x20010db80000cd300000000000000000#128, ⟨60, by decide⟩⟩
    (.v6 0x20010db80000cd3fffffffffffffffff#128) = true := by decide
example : contains ⟨.v6 0x20010db80000cd300000000000000000#128, ⟨60, by decide⟩⟩
    (.v6 0x20010db80000cd400000000000000000#128) = false := by decide

/-- RFC 4291 2.7.1's explicit solicited-node example. -/
theorem solicited_example : solicitedNode6 0x403700000000000000010800200e8c6c#128 =
    0xff0200000000000000000001ff0e8c6c#128 := by decide

example : classify (.v4 0#32) = .unspecified := by decide
example : classify (.v4 0x7fffffff#32) = .loopback := by decide
example : classify (.v4 0xe0000000#32) = .multicast := by decide
example : classify (.v4 0xefffffff#32) = .multicast := by decide
example : classify (.v4 0xf0000000#32) = .ordinary := by decide
example : classify (.v4 0xa9fe0000#32) = .linkLocal := by decide
example : classify (.v4 0xa9feffff#32) = .linkLocal := by decide
example : classify (.v4 0xffffffff#32) = .limitedBroadcast := by decide
example : classify (.v6 0#128) = .unspecified := by decide
example : classify (.v6 1#128) = .loopback := by decide
example : classify (.v6 0xfebfffffffffffffffffffffffffffff#128) = .linkLocal := by decide
example : classify (.v6 0xfec00000000000000000000000000001#128) = .ordinary := by decide
example : ¬ Assignable6 true 1#128 := by decide
example : Assignable6 false 1#128 := by decide
example : ¬ Assignable6 false 0#128 := by decide
example : Assignable6 true 0xfe800000000000000000000000000001#128 := by decide
example : ¬ Assignable6 true 0xfe800000000000010000000000000001#128 := by decide
example : ¬ RoutingAddress6 0#128 := by decide
example : ¬ RoutingAddress6 0xff020000000000000000000000000001#128 := by decide
example : ¬ MulticastAssignment6 0xff020000000000000000000000000000#128 := by decide
example : ¬ MulticastAssignment6 0xff820000000000000000000000000001#128 := by decide
example : effectiveScope6 0xff0f0000000000000000000000000101#128 = 14 := by decide

namespace Examples

/-- RFC 1122 3.2.1.3(a): source zero remains usable regardless of broadcast choices. -/
theorem zero_not_broadcast_source (host : Host4) :
    broadcastSource4 host 0#32 = false := by
  simp [broadcastSource4]

theorem initialization_send (host : Host4) :
    MaySend4 host true true true 0#32 0xffffffff#32 := by
  simp [MaySend4, zero_not_broadcast_source, thisNetwork4, broadcast4, classify]

theorem initialization_receive (host : Host4) :
    Receive4 host true 0#32 0xffffffff#32 true := by
  simp [Receive4, Destined4, zero_not_broadcast_source, broadcast4, classify]

theorem zero_source_requires_initialization (host : Host4)
    (outside linkBroadcast : Bool) (destination : BitVec 32) :
    ¬ MaySend4 host false outside linkBroadcast 0#32 destination := by
  simp [MaySend4, thisNetwork4]

/-- RFC 1122 3.3.6: receive recognition and the send form are separate settings.
`standardHost4` recognizes and sends only the -1 forms. `recommendedHost4` is the
RFC's recommended setup: it recognizes the 0 forms and keeps the default -1 send
form. `legacyHost4` also chose the 0 send form. -/
def standardHost4 : Host4 :=
  { own := [0xc0000201#32], directedBroadcast := [0xc00002ff#32], groups := [] }
def recommendedHost4 : Host4 :=
  { standardHost4 with directedBroadcast := [0#32, 0xc0000200#32, 0xc00002ff#32] }
def legacyHost4 : Host4 := { recommendedHost4 with zeroFormSend := true }

/-- RFC 1122 3.3.6: the send option defaults to the standard (-1) form. -/
example : standardHost4.zeroFormSend = false ∧ recommendedHost4.zeroFormSend = false := by
  decide

theorem legacy_zero_send :
    MaySend4 legacyHost4 false true true 0xc0000201#32 0#32 := by decide

/-- RFC 1122 3.3.6: a 0-form directed broadcast is an ordinary destination
outside this network; the send option governs only {0,0}. -/
theorem legacy_directed_zero_send :
    MaySend4 legacyHost4 false true true 0xc0000201#32 0xc0000200#32 := by decide

/-- RFC 1122 3.2.1.3(a), 3.3.6: the recommended setup accepts {0,0} on receive
and sends the -1 form, and the spec never permits it to send to {0,0}. Before
the send form was separated from recognition, listing 0.0.0.0 for receive made
this send permitted; this theorem keeps that counterexample rejected. -/
theorem recommended_zero_recognized_not_sent :
    Receive4 recommendedHost4 true 0xc0000202#32 0#32 true ∧
    ¬ MaySend4 recommendedHost4 false true true 0xc0000201#32 0#32 ∧
    ¬ MaySend4 recommendedHost4 true true true 0#32 0#32 ∧
    MaySend4 recommendedHost4 false true true 0xc0000201#32 0xffffffff#32 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Receive4
    decide
  · decide
  · decide
  · decide

/-- RFC 1122 3.3.6: choosing the 0 send form does not require recognizing
{0,0} on receive; the two settings are independent. -/
theorem zero_send_without_recognition :
    MaySend4 { standardHost4 with zeroFormSend := true } false true true
      0xc0000201#32 0#32 ∧
    Receive4 { standardHost4 with zeroFormSend := true } true 0xc0000202#32 0#32 false := by
  unfold Receive4
  decide

theorem legacy_zero_receive :
    Receive4 legacyHost4 true 0xc0000202#32 0#32 true := by
  unfold Receive4
  decide

theorem legacy_zero_initialization :
    MaySend4 legacyHost4 true true true 0#32 0#32 ∧
    Receive4 legacyHost4 true 0#32 0#32 true := by
  unfold Receive4
  decide

theorem unconfigured_zero_rejected :
    ¬ MaySend4 standardHost4 false true true 0xc0000201#32 0#32 ∧
    Receive4 standardHost4 true 0xc0000202#32 0#32 false := by
  unfold Receive4
  decide

theorem nonzero_this_network_destination_rejected :
    ¬ MaySend4 { legacyHost4 with directedBroadcast := [7#32] }
      false true true 0xc0000201#32 7#32 := by decide

theorem nonzero_initialization_source :
    MaySend4 legacyHost4 true true true 7#32 0xffffffff#32 ∧
    Receive4 legacyHost4 true 7#32 0xffffffff#32 true := by
  unfold Receive4
  decide

theorem directed_broadcast_sources_rejected :
    ∀ source ∈ [0xc0000200#32, 0xc00002ff#32, 0xffffffff#32],
      ¬ MaySend4 { legacyHost4 with own := [source] }
        true true true source 0xffffffff#32 ∧
      Receive4 legacyHost4 true source 0xffffffff#32 false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_⟩ <;> unfold Receive4 <;> decide

/-- RFC 4632 5.2: the parent's 192.168.0.0/16 leads upward. -/
def parent : Route Nat := ⟨⟨.v4 0xc0a80000#32, ⟨16, by decide⟩⟩, .forward 1⟩

/-- RFC 4632 5.2: the child's aggregate 192.168.64.0/19 prevents a loop. -/
def aggregate : Route Nat := ⟨⟨.v4 0xc0a84000#32, ⟨19, by decide⟩⟩, .discard⟩

/-- RFC 4632 5.2: when 192.168.65.0/24 is reachable, its route is more specific. -/
def specific : Route Nat := ⟨⟨.v4 0xc0a84100#32, ⟨24, by decide⟩⟩, .forward 2⟩

/-- RFC 4632 5.2's loss-of-connectivity example must discard 192.168.65.1. -/
theorem aggregate_hole : LongestMatch [parent, aggregate] (.v4 0xc0a84101#32)
    (some aggregate) := by decide

theorem aggregate_no_fallback : ¬ LongestMatch [parent, aggregate] (.v4 0xc0a84101#32)
    (some parent) := by decide

theorem safe_aggregate (destination : Address) :
    AggregateSafe aggregate.destinationPrefix destination (some aggregate) := by
  intro _
  exact Or.inl rfl

/-- RFC 4632 5.2: an explicit discard is retained after losing more specifics. -/
theorem aggregate_after_specific_loss : AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some aggregate) (some aggregate) := by decide

/-- RFC 4632 5.1 rule 2: without an explicit discard, a guard discards the hole. -/
theorem aggregate_without_discard : AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some parent) none := by decide

theorem rejects_aggregate_hole : ¬ AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some parent) (some parent) := by decide

theorem rejects_aggregate_forwarding_tie : ¬ AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a84101#32) (some { aggregate with action := .forward 3 })
    (some { aggregate with action := .forward 3 }) := by decide

/-- Explicitly withdrawing the generated aggregate removes its discard duty. -/
theorem permits_aggregate_withdrawal : AggregateSelection []
    (.v4 0xc0a84101#32) (some parent) (some parent) := by decide

theorem outside_aggregate_keeps_parent : AggregateSelection [aggregate.destinationPrefix]
    (.v4 0xc0a80101#32) (some parent) (some parent) := by decide

/-- The aggregate wrapper still refuses configurations above its capacity. -/
theorem rejects_aggregate_over_capacity {S : Type} {table : RouteOperations S Nat}
    {ops : AggregateOperations table} (obligations : AggregateObligations 1 ops) :
    ops.configure [aggregate.destinationPrefix] [parent, aggregate] = .ok none := by
  obtain ⟨result, actual, config⟩ :=
    obligations.configure [aggregate.destinationPrefix] [parent, aggregate]
  cases result with
  | none => exact actual
  | some s => exact False.elim (by simpa using config.1)

/-- RFC 4632 5.1: two forwarding /20 routes fully cover the generated /19. -/
def lowerHalf : Route Nat := ⟨⟨.v4 0xc0a84000#32, ⟨20, by decide⟩⟩, .forward 2⟩
def upperHalf : Route Nat := ⟨⟨.v4 0xc0a85000#32, ⟨20, by decide⟩⟩, .forward 3⟩

theorem covered_aggregate_capacity : [lowerHalf, upperHalf].length ≤ 2 := by decide

theorem covered_aggregate_lower :
    LongestMatch [lowerHalf, upperHalf] (.v4 0xc0a84000#32) (some lowerHalf) ∧
    AggregateSelection [aggregate.destinationPrefix] (.v4 0xc0a84000#32)
      (some lowerHalf) (some lowerHalf) := by decide

theorem covered_aggregate_upper :
    LongestMatch [lowerHalf, upperHalf] (.v4 0xc0a85fff#32) (some upperHalf) ∧
    AggregateSelection [aggregate.destinationPrefix] (.v4 0xc0a85fff#32)
      (some upperHalf) (some upperHalf) := by decide

/-- Losing half of the coverage still cannot expose the parent's route. -/
theorem coverage_loss_discards :
    LongestMatch [parent, lowerHalf] (.v4 0xc0a85001#32) (some parent) ∧
    AggregateSelection [aggregate.destinationPrefix] (.v4 0xc0a85001#32)
      (some parent) none := by decide

theorem covered_specific_forwarding (destination : Address) :
    AggregateSelection [aggregate.destinationPrefix] destination (some lowerHalf) (some lowerHalf) ∧
    AggregateSelection [aggregate.destinationPrefix] destination (some upperHalf) (some upperHalf) := by
  constructor <;> simp [AggregateSelection, AggregateSafe, aggregate, lowerHalf, upperHalf]

/-- Every address in the /19 has a forwarding match in one of the two /20s. -/
theorem covered_aggregate (destination : BitVec 32)
    (inside : contains aggregate.destinationPrefix (.v4 destination) = true) :
    ∃ result, LongestMatch [lowerHalf, upperHalf] (.v4 destination) result ∧
      AggregateSelection [aggregate.destinationPrefix] (.v4 destination) result result := by
  have coverage : contains lowerHalf.destinationPrefix (.v4 destination) = true ∨
      contains upperHalf.destinationPrefix (.v4 destination) = true := by
    simp [contains, aggregate, lowerHalf, upperHalf, Address.width, Address.value] at inside ⊢
    omega
  rcases coverage with lower | upper
  · refine ⟨some lowerHalf, ?_, (covered_specific_forwarding _).1⟩
    simpa [LongestMatch, lowerHalf, upperHalf] using lower
  · refine ⟨some upperHalf, ?_, (covered_specific_forwarding _).2⟩
    simpa [LongestMatch, lowerHalf, upperHalf] using upper

theorem more_specific : LongestMatch [parent, aggregate, specific] (.v4 0xc0a84101#32)
    (some specific) := by decide

theorem no_match : LongestMatch [parent, aggregate] (.v4 0x0a000001#32) none := by decide

/-- RFC 4291 2.3: a full-length IPv6 prefix matches only the identical address. -/
theorem ipv6_host_prefix : contains
    ⟨.v6 0x20010db8000000000000000000000001#128, ⟨128, by decide⟩⟩
    (.v6 0x20010db8000000000000000000000002#128) = false := by decide

theorem cannot_hide_match : ¬ LongestMatch [parent, aggregate] (.v4 0xc0a84101#32) none := by decide

/-- RFC 4632 5.1 prescribes specificity, leaving the equal-length choice open. -/
def alternate : Route Nat := { specific with action := .forward 3 }

theorem tie_first : LongestMatch [specific, alternate] (.v4 0xc0a84101#32)
    (some specific) := by decide

theorem tie_second : LongestMatch [specific, alternate] (.v4 0xc0a84101#32)
    (some alternate) := by decide

/-- RFC 4291 2.8: a configured host interface and its mandatory group. -/
def iface : Interface6 := {
  physical := true
  unicast := [0xfe800000000000000000000000000001#128]
  anycast := []
  groups := [0xff0200000000000000000001ff000001#128]
  routerSubnets := [] }

def node : Node6 := ⟨false, [iface]⟩

/-- RFC 4291 2.7, 2.7.1: permanent zero-group addresses FF00:: through FF0F:: are
reserved; for non-zero scopes (1..15), transient (T = 1) zero-group addresses
remain allowed. Scope 0 is reserved for all multicast addresses. -/
theorem zero_group_scopes : ∀ scope ∈ (List.range 16).drop 1,
    ¬ MulticastAssignment6 (BitVec.ofNat 128 (0xff00 * 2 ^ 112 + scope * 2 ^ 112)) ∧
    MulticastAssignment6 (BitVec.ofNat 128 (0xff10 * 2 ^ 112 + scope * 2 ^ 112)) := by decide

theorem rejects_scope_zero_permanent_assignment :
    ¬ MulticastAssignment6 0xff000000000000000000000000000000#128 := by decide

theorem rejects_scope_zero_transient_zero_group :
    ¬ MulticastAssignment6 0xff100000000000000000000000000000#128 := by decide

theorem rejects_scope_zero_transient_assignment :
    ¬ MulticastAssignment6 0xff100000000000000000000000000001#128 := by decide

theorem transient_zero_group_interface : Interface6Valid
    { iface with groups := iface.groups ++ [0xff120000000000000000000000000000#128] } := by
  simp [Interface6Valid, iface]
  decide

theorem transient_zero_group_delivery : Destined6
    ⟨false, [{ iface with groups := iface.groups ++ [0xff120000000000000000000000000000#128] }]⟩
    { iface with groups := iface.groups ++ [0xff120000000000000000000000000000#128] }
    true 0xff120000000000000000000000000000#128 := by decide

/-- RFC 4007 5, 8, 9: distinct arrival links give distinct link-local zones. -/
def linkA : Interface6 := { iface with link := 1 }
def linkB : Interface6 := { iface with
  link := 2
  unicast := [0xfe800000000000000000000000000002#128]
  groups := [0xff0200000000000000000001ff000002#128] }
def twoLinks : Node6 := ⟨false, [linkA, linkB]⟩

theorem two_links_valid : Node6Valid twoLinks := by
  simp [Node6Valid, twoLinks, linkA, linkB, iface, Interface6Valid]
  decide

theorem rejects_other_link_unicast : ¬ Required6 twoLinks linkB
    0xfe800000000000000000000000000001#128 := by
  simp [Required6, twoLinks, linkA, linkB, iface]
  decide

theorem rejects_other_link_delivery : ¬ Destined6 twoLinks linkB true
    0xfe800000000000000000000000000001#128 := by
  intro h
  exact rejects_other_link_unicast h.2.2.2.2

theorem drops_other_link_packet : Receive6 twoLinks linkB true
    0xfe800000000000000000000000000099#128
    0xfe800000000000000000000000000001#128 false := by
  exact Or.inl rejects_other_link_delivery

theorem cannot_deliver_other_link_packet : ¬ Receive6 twoLinks linkB true
    0xfe800000000000000000000000000099#128
    0xfe800000000000000000000000000001#128 true := by
  exact rejects_other_link_delivery

theorem accepts_own_link : Destined6 twoLinks linkA true
    0xfe800000000000000000000000000001#128 := by decide

theorem accepts_shared_link : Destined6 ⟨false, [linkA, { linkB with link := 1 }]⟩
    { linkB with link := 1 } true
    0xfe800000000000000000000000000001#128 := by decide

def anycastLinkA : Interface6 := { linkA with
  anycast := [0xfe800000000000000000000000000003#128]
  groups := linkA.groups ++ [0xff0200000000000000000001ff000003#128] }

def anycastNode : Node6 := ⟨false, [anycastLinkA, linkB]⟩

theorem anycast_node_valid : Node6Valid anycastNode := by
  simp [Node6Valid, anycastNode, anycastLinkA, linkA, linkB, iface, Interface6Valid]
  decide

theorem rejects_other_link_anycast : ¬ Required6
    anycastNode linkB 0xfe800000000000000000000000000003#128 := by
  simp [Required6, anycastNode, anycastLinkA, linkA, linkB, iface]
  decide

theorem accepts_global_other_interface : Destined6
    ⟨false, [{ linkA with unicast := linkA.unicast ++ [0x20010db8000000000000000000000001#128] },
      linkB]⟩ linkB true 0x20010db8000000000000000000000001#128 := by decide

/-- A nonempty valid configuration witnesses that the host duties are consistent. -/
theorem valid_host : Node6Valid node := by
  simp only [Node6Valid, node, List.mem_cons, List.not_mem_nil, or_false]
  intro current hc
  subst current
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      have h : a = 0xfe800000000000000000000000000001#128 := by simpa [iface] using ha
      subst a
      decide
    · intro a ha
      have h : a = 0xfe800000000000000000000000000001#128 := by simpa [iface] using ha
      subst a
      decide
    · intro a ha
      have h : a = 0xff0200000000000000000001ff000001#128 := by simpa [iface] using ha
      subst a
      decide
    · intro p hp
      exact False.elim (List.not_mem_nil hp)
  constructor
  · intro _
    exact ⟨0xfe800000000000000000000000000001#128, by decide, by decide⟩
  · constructor
    · decide
    · intro _
      rfl

theorem accepts_all_nodes : Destined6 node iface true
    0xff020000000000000000000000000001#128 := by decide

theorem virtual_link_requires_link_local : ¬ Node6Valid
    ⟨false, [{ iface with physical := false, unicast := [], groups := [] }]⟩ := by
  intro h
  have current := h _ List.mem_cons_self
  rcases current.2.1 rfl with ⟨a, ha, _⟩
  exact List.not_mem_nil ha

theorem router_anycast_is_configured : ¬ Interface6Valid
    { iface with routerSubnets := [⟨.v6 0xfe800000000000000000000000000000#128,
        ⟨64, by decide⟩⟩] } := by
  intro h
  rcases h.2.2.2 _ List.mem_cons_self with ⟨a, ha, _⟩
  exact List.not_mem_nil ha

/-- RFC 4291 2.7.1: the predefined solicited-node group IDs have scope two only. -/
theorem rejects_solicited_site_scope : ¬ MulticastAssignment6
    0xff0500000000000000000001ff000001#128 := by decide

theorem rejects_solicited_interface : ¬ Interface6Valid
    { iface with groups := iface.groups ++ [0xff0500000000000000000001ff000001#128] } := by
  intro h
  exact rejects_solicited_site_scope (h.2.2.1 _ (by simp [iface]))

theorem solicited_scopes : ∀ scope ∈ List.range 16,
    (MulticastAssignment6
      (BitVec.ofNat 128 (0xff0000000000000000000001ff000000 + scope * 2 ^ 112)) ↔ scope = 2) ∧
    (MulticastAssignment6
      (BitVec.ofNat 128 (0xff0000000000000000000001ffffffff + scope * 2 ^ 112)) ↔ scope = 2) := by
  decide

/-- RFC 4291 2.7: transient group IDs do not inherit permanent assignments. -/
theorem permits_transient_solicited_id : MulticastAssignment6
    0xff1500000000000000000001ff000001#128 := by decide

theorem permits_neighboring_group_ids :
    MulticastAssignment6 0xff0500000000000000000001feffffff#128 ∧
    MulticastAssignment6 0xff050000000000000000000200000000#128 := by decide

theorem rejects_external_loopback : ¬ Destined6 node iface true 1#128 := by decide

theorem rejects_scope_zero : ¬ MaySend6 node true 0xfe800000000000000000000000000001#128
    0xff000000000000000000000000000101#128 := by decide

/-- RFC 4291 2.7 says SHOULD NOT originate scope fifteen, rather than MUST NOT. -/
theorem permits_scope_fifteen : MaySend6 node true 0xfe800000000000000000000000000001#128
    0xff0f0000000000000000000000000101#128 := by decide

theorem no_cross_link : ¬ MayForward6 (fun _ _ => 0) 1 2
    0xfe800000000000000000000000000001#128 0x20010db8000000000000000000000001#128 := by decide

theorem no_unspecified_forward : ¬ MayForward6 (fun _ _ => 0) 1 1 0#128
    0x20010db8000000000000000000000001#128 := by decide

theorem no_multicast_scope_escape : ¬ MayForward6 (fun _ link => link) 1 2
    0x20010db8000000000000000000000001#128 0xff050000000000000000000000000101#128 := by decide

/-- RFC 4291 2.7; RFC 4007 5: global multicast ignores administrative labels. -/
theorem global_multicast_forwarding (regions : ScopeRegions) (ingress egress : Nat) :
    MayForward6 regions ingress egress 0x20010db8000000000000000000000001#128
      0xff0e0000000000000000000000000101#128 := by
  simp [MayForward6, classify, effectiveScope6, scope6]

theorem scope_fifteen_forwarding (regions : ScopeRegions) (ingress egress : Nat) :
    MayForward6 regions ingress egress 0x20010db8000000000000000000000001#128
      0xff0f0000000000000000000000000101#128 := by
  simp [MayForward6, classify, effectiveScope6, scope6]

theorem no_link_multicast_escape : ¬ MayForward6 (fun _ _ => 0) 1 2
    0x20010db8000000000000000000000001#128 0xff020000000000000000000000000101#128 := by decide

theorem no_ipv4_link_local_forward : ¬ MayForward4 0xa9fe0101#32 0xc0000201#32 := by decide

/-! ### Round-3 audit witnesses (R3-M3) -/

theorem permits_transient_link_local_multicast :
    MulticastAssignment6 0xff120000000000000000000000000001#128 := by decide

theorem accepts_internal_interface_local_multicast :
    Destined6 node iface false 0xff010000000000000000000000000001#128 := by decide

theorem rejects_external_interface_local_multicast :
    ¬ Destined6 node iface true 0xff010000000000000000000000000001#128 := by decide

theorem permits_internal_send_interface_local_multicast :
    MaySend6 node false 0xfe800000000000000000000000000001#128
      0xff010000000000000000000000000001#128 := by decide

theorem rejects_external_send_interface_local_multicast :
    ¬ MaySend6 node true 0xfe800000000000000000000000000001#128
      0xff010000000000000000000000000001#128 := by decide

theorem permits_ipv4_unicast_forward :
    MayForward4 0xc0000201#32 0xc6336401#32 := by decide

theorem rejects_ipv4_this_network_source_forward :
    ¬ MayForward4 0x00000001#32 0xc6336401#32 := by decide

theorem rejects_ipv4_this_network_dest_forward :
    ¬ MayForward4 0xc0000201#32 0x00000000#32 := by decide

theorem rejects_ipv4_multicast_source_forward :
    ¬ MayForward4 0xe0000001#32 0xc6336401#32 := by decide

theorem rejects_ipv4_class_e_source_forward :
    ¬ MayForward4 0xf0000001#32 0xc6336401#32 := by decide

theorem rejects_ipv4_class_e_dest_forward :
    ¬ MayForward4 0xc0000201#32 0xf0000001#32 := by decide

/-- Full and zero-capacity insertion refuse without evicting any route. -/
theorem full_table : InsertResult 1 [specific] alternate false [specific] := by decide
theorem zero_capacity : InsertResult 0 [] specific false [] := by decide
theorem insertion : InsertResult 1 [] specific true [specific] := by decide
theorem erase_outside : eraseRow [specific] 100 = [specific] := by decide

end Examples

#print axioms Examples.zero_not_broadcast_source
#print axioms Examples.initialization_send
#print axioms Examples.initialization_receive
#print axioms Examples.zero_source_requires_initialization
#print axioms Examples.legacy_zero_send
#print axioms Examples.legacy_directed_zero_send
#print axioms Examples.recommended_zero_recognized_not_sent
#print axioms Examples.zero_send_without_recognition
#print axioms Examples.legacy_zero_receive
#print axioms Examples.legacy_zero_initialization
#print axioms Examples.unconfigured_zero_rejected
#print axioms Examples.nonzero_this_network_destination_rejected
#print axioms Examples.nonzero_initialization_source
#print axioms Examples.directed_broadcast_sources_rejected
#print axioms solicited_example
#print axioms aggregate_selection_safe
#print axioms aggregate_lookup_safe
#print axioms bounded_configuration_accepted
#print axioms Examples.aggregate_hole
#print axioms Examples.aggregate_no_fallback
#print axioms Examples.safe_aggregate
#print axioms Examples.aggregate_after_specific_loss
#print axioms Examples.aggregate_without_discard
#print axioms Examples.rejects_aggregate_hole
#print axioms Examples.rejects_aggregate_forwarding_tie
#print axioms Examples.permits_aggregate_withdrawal
#print axioms Examples.outside_aggregate_keeps_parent
#print axioms Examples.rejects_aggregate_over_capacity
#print axioms Examples.covered_aggregate_capacity
#print axioms Examples.covered_aggregate_lower
#print axioms Examples.covered_aggregate_upper
#print axioms Examples.coverage_loss_discards
#print axioms Examples.covered_specific_forwarding
#print axioms Examples.covered_aggregate
#print axioms Examples.zero_group_scopes
#print axioms Examples.rejects_scope_zero_permanent_assignment
#print axioms Examples.rejects_scope_zero_transient_zero_group
#print axioms Examples.rejects_scope_zero_transient_assignment
#print axioms Examples.transient_zero_group_interface
#print axioms Examples.transient_zero_group_delivery
#print axioms Examples.two_links_valid
#print axioms Examples.rejects_other_link_unicast
#print axioms Examples.rejects_other_link_delivery
#print axioms Examples.drops_other_link_packet
#print axioms Examples.cannot_deliver_other_link_packet
#print axioms Examples.accepts_own_link
#print axioms Examples.accepts_shared_link
#print axioms Examples.rejects_other_link_anycast
#print axioms Examples.anycast_node_valid
#print axioms Examples.accepts_global_other_interface
#print axioms Examples.more_specific
#print axioms Examples.no_match
#print axioms Examples.ipv6_host_prefix
#print axioms Examples.cannot_hide_match
#print axioms Examples.tie_first
#print axioms Examples.tie_second
#print axioms Examples.valid_host
#print axioms Examples.accepts_all_nodes
#print axioms Examples.virtual_link_requires_link_local
#print axioms Examples.router_anycast_is_configured
#print axioms Examples.rejects_solicited_site_scope
#print axioms Examples.rejects_solicited_interface
#print axioms Examples.solicited_scopes
#print axioms Examples.permits_transient_solicited_id
#print axioms Examples.permits_neighboring_group_ids
#print axioms Examples.rejects_external_loopback
#print axioms Examples.rejects_scope_zero
#print axioms Examples.permits_scope_fifteen
#print axioms Examples.no_cross_link
#print axioms Examples.no_unspecified_forward
#print axioms Examples.no_multicast_scope_escape
#print axioms Examples.global_multicast_forwarding
#print axioms Examples.scope_fifteen_forwarding
#print axioms Examples.no_link_multicast_escape
#print axioms Examples.no_ipv4_link_local_forward
#print axioms Examples.permits_transient_link_local_multicast
#print axioms Examples.accepts_internal_interface_local_multicast
#print axioms Examples.rejects_external_interface_local_multicast
#print axioms Examples.permits_internal_send_interface_local_multicast
#print axioms Examples.rejects_external_send_interface_local_multicast
#print axioms Examples.permits_ipv4_unicast_forward
#print axioms Examples.rejects_ipv4_this_network_source_forward
#print axioms Examples.rejects_ipv4_this_network_dest_forward
#print axioms Examples.rejects_ipv4_multicast_source_forward
#print axioms Examples.rejects_ipv4_class_e_source_forward
#print axioms Examples.rejects_ipv4_class_e_dest_forward
#print axioms Examples.full_table
#print axioms Examples.zero_capacity
#print axioms Examples.insertion
#print axioms Examples.erase_outside

/-! ## Implementation obligations

The final structure is the implementation target, not an implementation proof.
No caller-supplied conformance premise may replace any field. Each operation
must return ok; error cannot be hidden in an observation or unreachable invariant.
-/

/-- RFC requirements and explicit table policy, quantified over all input values.
Capacity applies to all reachable states, including capacity zero. -/
structure ImplementationObligations {S α : Type} (capacity : Nat) (ops : Operations S α)
    : Prop extends RouteObligations capacity ops.toRouteOperations where
  aggregates : AggregateObligations capacity ops.aggregateRoutes
  decode : ∀ ipv6 bytes, ops.decode ipv6 bytes = .ok (decodeAddress ipv6 bytes)
  prefixConstruction : ∀ address length, ops.make address length = .ok (makePrefix address length)
  containment : ∀ p address, ops.containment p address = .ok (contains p address)
  classification : ∀ address, ops.addressClass address = .ok (classify address)
  send4 : ∀ host initializing outside linkBroadcast source destination,
    ops.send4 host initializing outside linkBroadcast source destination =
      .ok (decide (MaySend4 host initializing outside linkBroadcast source destination))
  receive4 : ∀ host external source destination,
    ∃ deliver, ops.receive4 host external source destination = .ok deliver ∧
      Receive4 host external source destination deliver
  direct4 : ∀ source destination, ops.direct4 source destination = .ok (MustSendDirect4 source destination)
  forward4 : ∀ source destination,
    ops.forward4 source destination = .ok (decide (MayForward4 source destination))
  assign6 : ∀ physical address, ops.assign6 physical address = .ok (decide (Assignable6 physical address))
  routing6 : ∀ address, ops.routing6 address = .ok (decide (RoutingAddress6 address))
  multicast_assignment6 : ∀ address,
    ops.multicastAssignment6 address = .ok (decide (MulticastAssignment6 address))
  solicited6 : ∀ address, ops.solicited6 address = .ok (solicitedNode6 address)
  send6 : ∀ node outside source destination,
    ops.send6 node outside source destination = .ok (decide (MaySend6 node outside source destination))
  valid6 : ∀ node, ops.valid6 node = .ok (decide (Node6Valid node))
  required6 : ∀ node iface address,
    ops.required6 node iface address = .ok (decide (Required6 node iface address))
  receive6 : ∀ node iface external source destination,
    ∃ deliver, ops.receive6 node iface external source destination = .ok deliver ∧
      Receive6 node iface external source destination deliver
  forward6 : ∀ regions ingress egress source destination,
    ops.forward6 regions ingress egress source destination =
      .ok (decide (MayForward6 regions ingress egress source destination))

end AddressesRoutes
