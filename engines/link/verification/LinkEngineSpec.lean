import LinkProtoSpec
import StackBoundary
import Admission

namespace LinkEngineSpec

/-! # Host address resolution

## Mandatory requirements

Names below are relative to `LinkEngineSpec`. Wire validation and wire-only
sender duties are indexed in the imported `LinkProtoSpec`. This instance is
always a host: router advertisement scheduling, proxy service and router
Redirect generation are outside its scope. IP source selection, receive
delivery and cryptographic authentication belong to the interface described
below. The Ethernet interface identifier is `Config.interfaceId`. A
configuration that says it is derived from the hardware address
(`Config.hardwareDerivedId`) carries the RFC 2464 section 4 identifier of
its built-in address (`Config.IdentifierDerived`); any other identifier is
the integrator's and is used as given.

| Standard section | MUST or MUST NOT obligation | Definition |
| --- | --- | --- |
| RFC 826, Packet Generation | Resolve a cache miss with a broadcast request carrying the local sender fields | `send4`, `serviceArp`, `serviceArp_request` |
| RFC 826, Packet Generation | A missing translation produces a broadcast request with the station's source fields and target protocol address | `Arp.Resolves`, `Arp.IsRequest`, `Arp.EthRequestEncodes` |
| RFC 826, Packet Reception | Reject unsupported spaces; refresh sender before target/opcode checks; learn targeted senders; unicast swapped replies | `receiveArp`, `receiveArp_receive` |
| RFC 826, Packet Reception | Check supported spaces; merge before target and opcode tests; add targeted sender; swap fields and unicast replies | `Arp.receive`, `Arp.Receives`, `Arp.EthReplyEncodes` |
| RFC 1122 2.3.2.1 | Provide stale ARP entry invalidation | `ArpAging`, `validateArpEntry`, `validateArpEntry_request`, `expireCaches`, `Action.arpFailure`, `failArp`, `step` |
| RFC 1122 2.3.2.1 | Prevent ARP flooding, retaining per-destination history across invalidation | `Config.Valid`, `arpAllowed`, `markArp`, `serviceArp`, `validateArpEntry` |
| RFC 2464 2 | Ignore MTUs above 1500 or a smaller configured value | `Config.Valid`, `raOption` |
| RFC 894; RFC 1122 2.3.3 | An IPv4 datagram sent on Ethernet is at most 1500 octets, in a frame of type 0x0800 padded with octets of zero | `ipv4Mtu`, `send4`, `send4_fits`, `Interface.OutputFrame` |
| RFC 2464 2 | An IPv6 packet sent on Ethernet is no longer than the link MTU: 1500 octets, a smaller manually configured value, or a smaller value from an MTU option | `State.linkMtu`, `send6`, `send6_fits`, `raOption` |
| RFC 2464 4 | A hardware-derived interface identifier is the EUI-64 of the built-in address with the U/L bit complemented | `Config.IdentifierDerived`, `Initial`, `Link.Nd.interfaceIdentifier` |
| RFC 2464 4, 5 | Ethernet SLAAC prefixes are 64 bits; form link-local using FE80::/64 and the interface identifier | `autonomousPrefix`, `makeAddress`, `linkLocalAddress`, `linkLocalAddress_eq` |
| RFC 2464 6, 7 | Use the current Ethernet address in ND options; map IPv6 multicast to Ethernet | `currentLinkAddress`, `emit`, `Link.Nd.multicastMac` |
| RFC 4861 4; RFC 2464 3, 6, 7 | Every Neighbor Discovery message, ARP packet and IP packet the engine queues for the wire is one the protocol lets this host send, in a frame the protocol allows | `Interface.Sendable`, `Interface.SendsConform`, `Interface.Obligations.transmitTotal` |
| RFC 4861 7.2.2 | Address resolution is never performed on a multicast address | `routePacket` |
| RFC 4291 2.7 | A packet whose source is a multicast address is not processed | `receiveNd` |
| RFC 4861 6.1.1, 6.2.6 | Hosts silently discard Router Solicitations | `receiveNd` |
| RFC 4861 6.2.4, 8.3 | Hosts never send RA or Redirect | `initial`, `step`, `serviceRs`, `receiveNs`, `serviceNeighbor`, `serviceDad`, `serviceAnnouncement` |
| RFC 4861 5.3, 6.3.4 | RA preserves unrelated information except for permitted cache collection under storage pressure | `receiveRa`, `raOption`, `onLinkPrefix`, `autonomousPrefix` |
| RFC 4861 6.3.4 | Unspecified RA parameter values preserve current values rather than restoring defaults | `receiveRa` |
| RFC 4861 6.3.4 | Bounded default-router retention accommodates at least two routers | `Config.Valid`, `receiveRa` |
| RFC 4861 6.3.4 | RA sets IsRouter even without SLLA for an existing neighbor; new or changed link addresses become STALE | `receiveRa`, `learn` |
| RFC 4861 6.3.4 | An RA with a source link-layer address creates the router's neighbor entry if there is none, whatever its Router Lifetime and whether or not the Default Router List keeps the source | `receiveRa`, `learn` |
| RFC 4861 4.6.2, 6.3.4 | L clear never withdraws on-link information | `onLinkPrefix` |
| RFC 4861 4.6.2 | L clear conveys no off-link conclusion and preserves prior on-link status | `Nd.onLinkUpdate`, `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4861 6.3.4 | L clear and omitted prefix options preserve prior on-link information | `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4861 6.3.5 | Removing an expired router forces next-hop determination for all dependent destinations | `expireCaches`, `removeRouter` |
| RFC 4861 6.3.7 | After sending RS, a nonzero-lifetime RA stops further RS until reinitialization | `receiveRa`, `serviceRs`, `reinitialize` |
| RFC 4861 7.2 | Solicitations, Router Advertisements and Redirects without link address options do not create or change cache entries except the IsRouter updates of 6.3.4 and 7.2.5; a TLLA-less Redirect with Target unequal to Destination also sets IsRouter on an existing entry, following 8.3, which 7.2's exception list omits (a disagreement between the two sections, kept as 8.3 states it) | `sourceMac`, `targetMac`, `receiveRa`, `receiveNs`, `receiveRedirect` |
| RFC 4861 7.2.1 | Join all-nodes and each assigned address's solicited-node group; join and leave as addresses change | `initial`, `installAddress`, `serviceDad`, `removeAddress`, `reinitialize` |
| RFC 4861 7.2.1 | Do not leave a solicited-node group still used by another assigned address | `removeAddress` |
| RFC 4861 7.2.2 | Multicast resolution NS includes SLLA | `nsPacket`, `serviceNeighbor` |
| RFC 4861 7.2.2 | Retain at least one queued packet per unresolved neighbor | `Config.Valid`, `enqueue`, `sendToHop` |
| RFC 4861 7.2.2 | Resolution retransmissions are at most once per neighbor per RetransTimer | `nsAllowed`, `markNs`, `serviceNeighbor` |
| RFC 4861 7.2.2 | After resolution fails, report Address Unreachable code three for every queued packet | `serviceNeighbor`, `failNeighbor` |
| RFC 4861 7.2.3 | Silently ignore NS for targets neither assigned nor tentative | `receiveNs` |
| RFC 4861 7.2.3 | New or changed source link addresses become STALE; preserve an existing IsRouter flag | `receiveNs`, `learn` |
| RFC 4861 7.2.3 | Unspecified-source NS never creates or updates the neighbor cache | `receiveNs` |
| RFC 4861 7.2.4 | NA Router flag is clear for this host; multicast NS responses carry TLLA | `receiveNs` |
| RFC 4861 7.2.4 | For unspecified NS source send all-nodes NA with Solicited clear; otherwise unicast to source with Solicited set | `receiveNs` |
| RFC 4861 7.2.5 | Conflicting non-Override NA only makes REACHABLE stale; otherwise do not change the entry | `receiveNa` |
| RFC 4861 7.2.5 | Permitted NA updates install changed MAC, set REACHABLE for solicited or STALE for changed unsolicited MAC, otherwise preserve state | `receiveNa` |
| RFC 4861 7.2.5 | Set IsRouter from accepted NA; router-to-host change removes router and dependent destinations | `receiveNa`, `removeRouter` |
| RFC 4861 7.2.6 | Space unsolicited NA by RetransTimer seconds; clear Solicited and host Router flags | `serviceAnnouncement`, `linkAddressChanged` |
| RFC 4861 7.3.1 | Unsolicited ND does not confirm forward reachability | `learn`, `receiveRa`, `receiveNs`, `receiveNa`, `receiveRedirect`, `confirm` |
| RFC 4861 7.3.3 | All NS sends respect one per neighbor per RetransTimer | `nsAllowed`, `markNs`, `serviceNeighbor`, `serviceDad` |
| RFC 4861 7.3.3 | Router-to-host detection purges router and dependent destination mappings | `receiveNa`, `removeRouter` |
| RFC 4861 7.3.3 | Link failure advice never confirms reachability | `Action.linkFailure`, `failNeighbor`, `step` |
| RFC 4861 8.1 | Reject Redirect not from the current first hop; do not require the target to match an advertised prefix | `receiveRedirect`, `currentHop` |
| RFC 4861 8.2 | Routers preserve routing tables on Redirect receipt | `Nd.ReceivesWithRoutes` |
| RFC 4861 8.3 | Redirect's new or changed target MAC is STALE | `receiveRedirect`, `learn` |
| RFC 4861 8.3 | Target equal to destination is on-link; otherwise set target IsRouter | `receiveRedirect`, `determineHop` |
| RFC 4861 Appendix D | Redirect with target equal to destination must preserve an existing IsRouter flag | `receiveRedirect`, `learn` |
| RFC 4861 9 | Unknown options do not suppress recognized options; option absence does not erase old state; process independently in received order | `receiveRa`, `raOption`, `raOptions_eq_fold`, `sourceMac`, `targetMac`, `onLinkPrefix` |
| RFC 4861 9 | Absence of an option causes no update | `Nd.OnLinkEffects`, `Nd.ReceivesWithOnLink` |
| RFC 4862 5.1 | Permit per-interface DAD transmit configuration | `Config.dupAddrDetectTransmits` |
| RFC 4862 5.4 | Perform DAD before assigning each unicast address unless disabled; never DAD anycast; do not skip DAD based on a shared identifier | `installAddress`, `serviceDad`, `Action.install`, `initial`, `reinitialize` |
| RFC 4862 5.4.1 | Discard invalid NS/NA before state processing | `Link.Nd.ReceivesInEthernet` at the input boundary described below |
| RFC 4862 5.4.2 | Join all-nodes and solicited-node before DAD NS; receive during the randomized delay | `initial`, `installAddress`, `serviceDad`, `receiveNd` |
| RFC 4862 5.4.3 | Never answer NS for a tentative address | `receiveNs`, `dadSolicitation` |
| RFC 4862 5.4.5 | A duplicate tentative address is never assigned | `dadSolicitation`, `duplicateAddress`, `receiveNd` |
| RFC 4862 5.5.3 | SLAAC defaults enabled; ignore prefix when prefix length plus identifier length is not 128 | `Config.autoconfigure`, `autonomousPrefix` |
| RFC 4862 5.5.3 b) | Ignore a Prefix Information option for the link-local prefix | `autonomousPrefix`, `Link.Nd.mustIgnore` at the input boundary described below |
| RFC 8981 4 | Configurable global SLAAC creation limits prevent resource exhaustion while preserving updates to existing addresses | `Config.slaacCapacity`, `autonomousPrefix` |
| RFC 4862 5.5.4 | Deprecated addresses remain usable as sources and unicast destinations; no default facility blocks their use | `assigned`, `send6`, `receiveNd`, `expireAddress`, `Output.deprecated` |
| RFC 4862 5.5.4 | Invalid addresses cannot source outgoing packets or receive incoming unicast | `expireAddress`, `removeAddress`, `assigned`, `send6`, `receiveNd` |

INTERFACE
Inputs: decoded ARP and validated decoded Neighbor Discovery packets, outgoing
IP packets, address configuration, positive upper-layer progress, link failure,
and a millisecond tick. Outputs: ordered Ethernet transmissions, multicast
listening and membership requests, address events, configuration updates, and
address-unreachable errors. One instance serves one Ethernet interface.
Its ARP table serves IPv4: hardware type and protocol space are fixed to
Ethernet and IPv4, so its key is the IPv4 next hop. RFC 826 Packet Reception
rejects hardware and protocol spaces this instance does not support.
Dependencies: LinkProtoSpec supplies ARP decoding
and ND wire validity, including option framing, checksum, hop limit, source
scope, NS and NA flag checks. The receive action supplies its Message after
those checks and retains every recognized option. This engine additionally
checks state-dependent reception, particularly Redirect's current first hop.
The adapter uses the protocol's ReceivesInEthernet composition with the actual
IPv6 routing and security providers. Thus no Fragment header, including an
atomic fragment, reaches an ND action (RFC 6980 section 5), and an AH/ESP
authentication failure is silently discarded before any cache or address
transition (RFC 4861 section 11.2). On send, the adapter uses EncodesInEthernet,
including extension and security overhead in the actual MTU budget. The
security association and replay state belongs to the IPsec provider, not the
ND cache (RFC 4861 sections 3.3 and 11.2).
IP selects outgoing interfaces and data-packet source addresses (RFC 4861
section 5); it delivers ND multicast while listening is requested and observes
address lifecycle events, and for data packets accepts deprecated destinations
and discards invalid or tentative unicast destinations; for ND, `receiveNd`
states that rule itself. Authentication is supplied by the authenticating
protocol; it is used only by RFC 4862's authenticated lifetime exception.
Choices are samples in explicitly bounded integer ranges, uniformly drawn by
the environment where the RFC calls for randomness. All SHOULDs are required.
Appending a transmission to the output queue is the send event at State.now;
the adapter drains in order and preserves these emission times. Expired local
addresses are removed from pending packets before any later send event.
Exclusions: this is an always-host instance, never an advertising router;
router RA and Redirect transmission (RFC 4861 sections 6.2.4 and
8.3 forbid these for hosts), proxy service (section 7.2.8 assigns it to a
router), MLD wire implementation, source selection, and reactions to duplicates
discovered after DAD (RFC 4862 section 5.4.4 leaves those outside its scope).
Router and prefix entries are retained until their lifetimes expire unless
their configured storage is full (RFC 4861 section 5.3). New global SLAAC
addresses have a configurable limit (RFC 8981 section 4); existing addresses
still receive every lifetime update. Idle neighbor and destination entries
may be collected explicitly; active resolution and probing cannot be evicted.
-/

/-- Octets, addresses, decoded ARP and ND messages and their IP fields are
the protocol's (`LinkProtoSpec`); the engine names them briefly. -/
abbrev Bytes := Link.Bytes
abbrev Mac := Link.Eth.Mac
abbrev Ip6 := Link.Nd.Ip6
abbrev ArpPacket := Link.Arp.Packet
abbrev Lifetime := Link.Nd.Lifetime
abbrev PrefixInfo := Link.Nd.PrefixInfo
abbrev NdOption := Link.Nd.Option'
abbrev NdMessage := Link.Nd.Message
abbrev IpFields := Link.Nd.IpFields

open Link.Nd (isMulticast isLinkLocal allNodes allRouters solicitedNode multicastMac maskPrefix
  ethLinkAddr)

/-! ## RFC 826 station model

RFC 826's own statement of Packet Generation and Packet Reception over a
translation table, for any hardware and protocol space. `receiveArp` below
is this engine's Ethernet/IPv4 instance with RFC 1122 aging. With an IPv4
address they keep the same entries and send the same reply. With none,
both discard every packet ("Do I speak the protocol in ar$pro?").
`receiveArp_receive` below proves this for every state. -/

namespace Arp

open Link.Arp (Packet opRequest opReply WellFormed EthFrameFor hrdEthernet)

/-- A station as reception sees it. -/
structure Station where
  /-- The hardware type it has ("Do I have the hardware type in ar$hrd?"). -/
  hrd : Nat
  /-- Its own hardware address. -/
  hw : Bytes
  /-- The protocols it speaks, each with its own address in that protocol
  ("Do I speak the protocol in ar$pro?", "Am I the target protocol
  address?"). -/
  addrs : List (Nat × Bytes)

/-- A translation table entry: <protocol type, sender protocol address,
sender hardware address>. -/
structure Entry where
  pro : Nat
  spa : Bytes
  sha : Bytes
deriving DecidableEq, Repr

abbrev Table := List Entry

/-- The checks RFC 826 leaves optional: "[optionally check the hardware
length ar$hln]" and "[optionally check the protocol length ar$pln]". A
receiver chooses each. -/
structure OptionalChecks where
  hln : Bool
  pln : Bool

/-- A reply the station sends, with the hardware address it goes to. -/
structure Reply where
  /-- "Send the packet to the (new) target hardware address on the same
  hardware on which the request was received." -/
  toHw : Bytes
  packet : Packet
deriving DecidableEq, Repr

/-- The reception algorithm ("Packet Reception"), with the optional checks
chosen. Every negative answer ends processing and discards the packet.
The reply is the request with the fields swapped, as the RFC says. If a
receiver skipped the ar$hln check and ar$hln differs from its own address
length, the swapped packet's hardware addresses differ in length, so no
octets satisfy `Link.Arp.Encodes` for it: the reply cannot be sent. -/
def receive (st : Station) (chk : OptionalChecks) (tbl : Table) (p : Packet) :
    Table × Option Reply :=
  -- ?Do I have the hardware type in ar$hrd?
  if p.hrd ≠ st.hrd then (tbl, none) else
  -- [optionally check the hardware length ar$hln]
  if chk.hln ∧ p.sha.length ≠ st.hw.length then (tbl, none) else
  -- ?Do I speak the protocol in ar$pro?
  match st.addrs.find? (·.1 == p.pro) with
  | none => (tbl, none)
  | some (_, myAddr) =>
    -- [optionally check the protocol length ar$pln]
    if chk.pln ∧ p.spa.length ≠ myAddr.length then (tbl, none) else
    -- If <protocol type, sender protocol address> is already in the table,
    -- update the sender hardware address and set Merge_flag.
    let merge := tbl.any fun e => e.pro == p.pro && e.spa == p.spa
    let tbl1 := tbl.map fun e =>
      if e.pro == p.pro && e.spa == p.spa then { e with sha := p.sha } else e
    -- ?Am I the target protocol address?
    if ¬ st.addrs.contains (p.pro, p.tpa) then (tbl1, none) else
    -- If Merge_flag is false, add the triplet.
    let tbl2 := if merge then tbl1 else tbl1 ++ [⟨p.pro, p.spa, p.sha⟩]
    -- ?Is the opcode ares_op$REQUEST? (NOW look at the opcode!!)
    if p.op ≠ opRequest then (tbl2, none) else
    -- Swap hardware and protocol fields, putting the local hardware and
    -- protocol addresses in the sender fields; set ar$op to REPLY.
    (tbl2, some { toHw := p.sha,
                  packet := { p with op := opReply,
                                     sha := st.hw, spa := p.tpa,
                                     tha := p.sha, tpa := p.spa } })

/-- What a receiver may do with a packet: the algorithm under either choice
of each optional check. -/
def Receives (st : Station) (tbl : Table) (p : Packet) (tbl' : Table)
    (out : Option Reply) : Prop :=
  ∃ chk, receive st chk tbl p = (tbl', out)

/-- The requests a station may generate to resolve `target` in protocol
`pro` ("Packet Generation"): ar$hrd its hardware type, ar$pro the protocol,
ar$hln its hardware address length, ar$pln the protocol address length,
ar$op REQUEST, ar$sha and ar$spa its own addresses, ar$tpa the target.
"It does not set ar$tha to anything in particular", so any value of the
right length is allowed (the broadcast address among them). -/
def IsRequest (st : Station) (pro : Nat) (target : Bytes) (p : Packet) : Prop :=
  ∃ myAddr, (pro, myAddr) ∈ st.addrs ∧ target.length = myAddr.length
  ∧ p.hrd = st.hrd ∧ p.pro = pro ∧ p.op = opRequest
  ∧ p.sha = st.hw ∧ p.spa = myAddr ∧ p.tha.length = st.hw.length ∧ p.tpa = target

/-- Address resolution either returns an existing mapping or generates a
request on a cache miss (RFC 826, Packet Generation). This connects the
request fields to the actual translation table, instead of permitting an
unconditional request regardless of whether resolution is already known. -/
def Resolves (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (result : Sum Bytes Packet) : Prop :=
  match result with
  | .inl hw => ∃ e ∈ tbl, e.pro = pro ∧ e.spa = target ∧ e.sha = hw
  | .inr p => (¬ ∃ e ∈ tbl, e.pro = pro ∧ e.spa = target)
      ∧ IsRequest st pro target p ∧ WellFormed p

/-- Complete Ethernet request emission for a cache miss (RFC 826, Packet
Generation and Generalization). The station is Ethernet hardware, the
request is well formed, its destination is broadcast, and the frame
contains exactly that request plus permitted Ethernet padding. -/
def EthRequestEncodes (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (p : Packet) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ Resolves st tbl pro target (.inr p)
  ∧ EthFrameFor st.hw p none r ∧ Link.Eth.Encodes r wire

/-- Complete Ethernet reply emission, tied to the received packet and
the actual reception step (RFC 826, Packet Reception). A skipped optional
length check cannot make an unencodable reply count as a wire reply. -/
def EthReplyEncodes (st : Station) (chk : OptionalChecks) (tbl tbl' : Table)
    (request : Packet) (reply : Reply) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ WellFormed request
  ∧ receive st chk tbl request = (tbl', some reply)
  ∧ WellFormed reply.packet
  ∧ EthFrameFor st.hw reply.packet (some reply.toHw) r ∧ Link.Eth.Encodes r wire

end Arp

/-! ## RFC 4861 reception effects on on-link and routing state -/

namespace Nd

/-- The change a Prefix Information option makes to the remaining on-link
lifetime of this exact prefix (RFC 4861 sections 4.6.2 and 6.3.4). An L-clear
option leaves prior knowledge unchanged; it is not an off-link assertion.
An L-set option for a non-link-local prefix installs or refreshes its
lifetime, or removes that prefix when the advertised lifetime is zero.
Address autoconfiguration uses A independently and is not this operation. -/
def onLinkUpdate (p : PrefixInfo) (before : Option Lifetime) : Option Lifetime :=
  if !p.onLink || p.isLinkLocal then before
  else if p.validLifetime = .seconds 0 then none
  else some p.validLifetime

/-- Apply received options to one exact prefix's on-link lifetime
(RFC 4861 sections 4.6.2, 6.3.4 and 9). Absent, unknown and unrelated
options make no change. A receiver may process any permutation of the
options; each occurrence, including a duplicate, is processed independently. -/
def OnLinkEffects (options : List NdOption) (prefixAddr : Ip6) (len : Nat)
    (before after : Option Lifetime) : Prop :=
  ∃ order : List NdOption, order.Perm options ∧ after = order.foldl (fun current o =>
    match o with
    | .prefixInfo p =>
      if p.prefixLength = len ∧ p.prefixAddr = prefixAddr then onLinkUpdate p current else current
    | _ => current) before

/-- Reception with the routing-table effect made explicit. A router may
inspect or discard a Redirect, but its actual routing state must remain
unchanged (RFC 4861 section 8.2). The state representation is arbitrary;
the equality requirement is not. Host routing changes belong to section
8.3's engine processing. -/
def ReceivesWithRoutes {RoutingState : Type} (rx : Link.Nd.Receiver) (ip : IpFields)
    (icmp : Bytes) (out : Link.Nd.Outcome) (before after : RoutingState) : Prop :=
  Link.Nd.Receives rx ip icmp out
  ∧ (rx.role = .router → Link.byteAt icmp 0 = Link.Nd.Kind.redirect.type → after = before)

/-- Reception's on-link effect for one prefix, including preservation when
an option is absent or L is clear (RFC 4861 sections 4.6.2, 6.3.4 and 9).
This describes option processing; independent timer expiry and storage-pressure
collection (RFC 4861 section 5.3) are not folded into this effect. -/
def ReceivesWithOnLink (rx : Link.Nd.Receiver) (ip : IpFields) (icmp : Bytes)
    (out : Link.Nd.Outcome) (prefixAddr : Ip6) (len : Nat) (before after : Option Lifetime) : Prop :=
  Link.Nd.Receives rx ip icmp out
  ∧ (rx.role = .host → match out with
    | .accept _ options => OnLinkEffects options prefixAddr len before after
    | _ => after = before)


end Nd

/-- RFC 4861 sections 4.1 and 4.3 unspecified address. -/
def unspecified : Ip6 := Vector.replicate 16 0

/-- RFC 4861 section 5.2 on-link prefix matching. -/
def matchesPrefix (a p : Ip6) (len : Nat) : Bool := maskPrefix a len == maskPrefix p len

/-- RFC 4861 section 4.6.2 expiry, with none meaning infinity. -/
abbrev Expiry := Option Nat

/-- RFC 4861 sections 4.6.2 and 6.3.5 seconds converted to absolute milliseconds. -/
def expiration (now : Nat) : Lifetime → Expiry
  | .seconds n => some (now + 1000 * n)
  | .infinity => none

/-- RFC 4861 section 6.3.5 expiry includes the deadline itself. -/
def alive (now : Nat) : Expiry → Bool
  | none => true
  | some deadline => now < deadline

/-- RFC 4862 section 5.5.3 remaining lifetime in milliseconds, infinity preserved. -/
def remaining (now : Nat) : Expiry → Option Nat
  | none => none
  | some deadline => some (deadline - now)

/-- RFC 4862 section 5.5.3 lifetime comparison with infinity greater than finite. -/
def lifetimeLe : Lifetime → Lifetime → Bool
  | _, .infinity => true
  | .infinity, .seconds _ => false
  | .seconds a, .seconds b => a ≤ b

/-- RFC 4861 sections 6.3.2 and 6.3.7 and RFC 4862 section 5.4.2 bounded
random samples. A sample of bound zero is necessarily zero. -/
structure Choices where
  sample : (draw bound : Nat) → Fin (bound + 1)

/-- RFC 4862 section 5.4.2 independent draw index for each address's DAD. -/
def addressNumber (a : Ip6) : Nat := Wire.beNat (a.toList.map Link.toWire)

/-- RFC 4861 section 6.3.2 ReachableTime is between one half and three halves
of BaseReachableTime, sampled uniformly at millisecond resolution. -/
def reachableSample (c : Choices) (base : Nat) : Nat :=
  let low := (base + 1) / 2
  let high := 3 * base / 2
  low + (c.sample 0 (high - low)).val

/-- RFC 1122 section 2.3.2.1 permits periodic expiry, unicast polling,
or delivery-failure advice, individually or in combination. Failure advice
invalidates entries in every mode; advice-only relies on the integrating
IP or link driver actually reporting delivery problems it detects. -/
inductive ArpAging where
  | timeout
  | poll (attempts : Nat)
  | advice
  deriving DecidableEq, Repr

/-- RFC 1122 section 2.3.2.1 configurable timeout; RFC 4861 section 6.3.2
defaults; RFC 4862 section 5.1 configurable DAD and autoconfiguration. -/
structure Config where
  mac : Mac
  ipv4 : List Bytes
  arpTimeout : Nat := 60000
  arpAging : ArpAging := .timeout
  arpRequestInterval : Nat := 1000
  arpPollInterval : Nat := 1000
  arpQueueCapacity : Nat := 1
  /-- RFC 826 Packet Generation leaves the target hardware bytes open. -/
  arpRequestHardware : Mac := Vector.replicate 6 0
  interfaceId : Vector UInt8 8
  hardwareDerivedId : Bool := true
  dupAddrDetectTransmits : Nat := 1
  multicastLoopback : Bool := false
  autoconfigure : Bool := true
  defaultHopLimit : Nat := 64
  queueCapacity : Nat := 3
  rsLimit : Nat := 3
  /-- RFC 4861 section 5.3 permits bounded router and prefix retention. -/
  routerCapacity : Nat := 16
  prefixCapacity : Nat := 32
  /-- RFC 8981 section 4 recommends limits on the number of SLAAC prefixes
  used for autoconfiguration. This limits new global SLAAC addresses;
  link-local and trusted manual configuration do not consume this budget. -/
  slaacCapacity : Nat := 16
  /-- Runtime work and pending output storage. Trusted configuration lists
  remain unrestricted; runtime API requests can return busy. Receive
  admission reserves every mandatory effect (RFC 826 Packet Reception;
  RFC 4861 sections 5.3, 7.2.2 and 7.2.4). -/
  workCapacity : Nat := 256
  outputCapacity : Nat := 65536
  manualMtu : Option Nat := none
  idleRetention : Nat := 600000
  deriving DecidableEq, Repr

/-- RFC 1122 section 2.3.2.1 expiration cannot be disabled by a zero timeout.
RFC 4861 section 5.3 retains at least two routers and permits finite prefix
storage; RFC 8981 section 4 permits finite global SLAAC creation budgets.
The runtime and output minima are implementation storage policy: they
reserve initialization and every admitted timer or receive effect under
RFC 4861 sections 6.3, 7.2 and 7.3 and RFC 4862 section 5.4. RFC 8200
section 3 and RFC 4861 section 4.6 bound a wire packet's option count. -/
def Config.Valid (c : Config) : Prop :=
  0 < c.arpTimeout ∧ 1000 ≤ c.arpRequestInterval ∧
  c.arpRequestInterval ≤ c.arpPollInterval ∧ 0 < c.arpQueueCapacity ∧
  (match c.arpAging with | .poll attempts => 0 < attempts | _ => True) ∧
  c.ipv4.all (fun a => a.length == 4) = true ∧
  0 < c.queueCapacity ∧ 1 ≤ c.rsLimit ∧ c.rsLimit ≤ 3 ∧
  2 ≤ c.routerCapacity ∧ 0 < c.prefixCapacity ∧ 0 < c.slaacCapacity ∧
  11 ≤ c.workCapacity ∧
  c.workCapacity + 4 * 8191 + c.queueCapacity + 5 ≤ c.outputCapacity ∧
  (∀ n, c.manualMtu = some n → 1280 ≤ n ∧ n ≤ 1500) ∧
  c.mac[0].toNat % 2 = 0 ∧ c.defaultHopLimit < 256 ∧ 0 < c.idleRetention

/-- RFC 2464 section 4: "The Interface Identifier for an Ethernet interface
is based on the EUI-64 identifier derived from the interface's built-in
48-bit IEEE 802 address", formed as `Link.Nd.interfaceIdentifier` states. A
configuration whose identifier is said to be derived from the hardware
address carries exactly that identifier of `mac`, the address the
interface starts with. An identifier not derived from the hardware address
is used as given. A later change of the link address
(`linkAddressChanged`) keeps the identifier: "A different MAC address set
manually or by software should not be used to derive the Interface
Identifier." -/
def Config.IdentifierDerived (c : Config) : Prop :=
  c.hardwareDerivedId = true → c.interfaceId = Link.Nd.interfaceIdentifier c.mac

instance (c : Config) : Decidable c.IdentifierDerived := by
  unfold Config.IdentifierDerived; exact inferInstance

/-- RFC 4861 section 5.1 all five neighbor states. -/
inductive Nud where
  | incomplete | reachable | stale | delay | probe
  deriving DecidableEq, Repr

/-- RFC 4861 section 7.2.4: control packets also await address resolution. -/
inductive Content where
  | data (bytes : Bytes)
  | nd (message : NdMessage)
  deriving DecidableEq, Repr

/-- RFC 4861 sections 5.2 and 7.2.2 a queued IPv6 packet, including its source. -/
abbrev Packet6 := StackBoundary.Packet6 Ip6 Content

namespace Packet6
export StackBoundary.Packet6 (mk)
abbrev source (p : Packet6) := StackBoundary.Packet6.source p
abbrev destination (p : Packet6) := StackBoundary.Packet6.destination p
abbrev content (p : Packet6) := StackBoundary.Packet6.content p
end Packet6

/-- RFC 1122 section 2.3.2.2 IPv4 packet handed down with its IP-selected
on-link next hop in `destination`. The original remote IP destination stays
in `bytes`; routing to that destination belongs to IP, not ARP. IP also
maps its broadcast and multicast sends without unicast ARP resolution. -/
abbrev Packet4 := StackBoundary.Packet4

namespace Packet4
export StackBoundary.Packet4 (mk)
abbrev source (p : Packet4) := StackBoundary.Packet4.source p
abbrev destination (p : Packet4) := StackBoundary.Packet4.destination p
abbrev bytes (p : Packet4) := StackBoundary.Packet4.bytes p
end Packet4

/-- RFC 826 translation cache with RFC 1122 section 2.3.2.1 expiration. -/
structure ArpEntry where
  spa : Bytes
  sha : Bytes
  expires : Nat
  /-- RFC 1122 section 2.3.2.1 unanswered unicast validation polls. -/
  polls : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 4861 section 5.1 neighbor entries are shared by every destination. -/
structure Neighbor where
  address : Ip6
  mac : Option Mac := none
  isRouter : Bool := false
  nud : Nud := .incomplete
  due : Nat := 0
  probes : Nat := 0
  source : Ip6
  queue : List Packet6 := []
  /-- When this host last sent a packet through the entry (RFC 4861
  section 5.3). `none` is an entry its own traffic never used: one learned
  from a received message only. -/
  lastUsed : Option Nat := none
  confirmedAt : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 4861 section 5.1 independent on-link prefix lifetime. -/
structure Prefix where
  address : Ip6
  length : Nat
  expires : Expiry
  deriving DecidableEq, Repr

/-- RFC 4861 sections 5.1 and 6.3.4 default-router lifetime. -/
structure Router where
  address : Ip6
  expires : Nat
  deriving DecidableEq, Repr

/-- RFC 4861 sections 5.1 and 8.3 destination mapping applies to all flows. -/
structure Destination where
  address : Ip6
  nextHop : Ip6
  lastUsed : Nat
  deriving DecidableEq, Repr

/-- RFC 4862 sections 2 and 5.4 address assignment status. -/
inductive AddressStatus where
  | tentative | preferred | deprecated
  deriving DecidableEq, Repr

/-- RFC 4862 sections 5.4 and 5.5.3 address and DAD counters. Anycast is
administrative knowledge, never guessed from address bits. -/
structure LocalAddress where
  address : Ip6
  status : AddressStatus := .tentative
  anycast : Bool := false
  autoconfigured : Bool := false
  hardwareDerived : Bool := false
  prefixLength : Nat := 128
  validUntil : Expiry := none
  preferredUntil : Expiry := none
  dadSent : Nat := 0
  dadReceived : Nat := 0
  dadDue : Nat := 0
  joined : Bool := false
  deriving DecidableEq, Repr

/-- RFC 4861 sections 7.2.4 and 7.2.7 delayed anycast response. -/
structure Delayed where
  due : Nat
  packet : Packet6
  deriving DecidableEq, Repr

/-- RFC 4861 section 7.2.6 bounded unsolicited announcement series. -/
structure Announcement where
  target : Ip6
  override : Bool
  sent : Nat := 0
  limit : Nat := 0
  due : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 826 and RFC 4861 output requests preserve packet contents and
destinations; the protocol package encodes ND with Hop Limit 255. -/
inductive Output where
  | arp (destination : Bytes) (packet : ArpPacket)
  | ipv4 (destination : Bytes) (packet : Packet4)
  | ipv6 (destination : Mac) (packet : Packet6)
  | addressUnreachable (packet : Packet6) (code : Nat)
  /-- RFC 1122 section 2.3.2.1: an IPv4 packet that waited for an address
  the higher layer reported as failed, handed back to IP unsent. It is the
  IPv4 counterpart of `addressUnreachable`. -/
  | unresolved4 (packet : Packet4)
  | noRoute (packet : Packet6)
  | invalidSource (packet : Packet6)
  /-- The requested packet is longer than the MTU, `maximum`: 1500 octets
  for IPv4 (RFC 894) and the link MTU for IPv6 (RFC 2464 section 2). It is
  not sent. -/
  | packetTooLarge (ipv6 : Bool) (length maximum : Nat)
  | listen (group : Ip6)
  | join (group : Ip6)
  | leave (group : Ip6)
  | assigned (address : Ip6)
  | preferred (address : Ip6)
  | deprecated (address : Ip6)
  | invalidated (address : Ip6)
  | duplicate (address : Ip6)
  | ipv6Disabled
  | parameters (hopLimit mtu reachable retrans : Nat)
  | configurationFlags (managed other : Bool)
  | noRouters
  /-- Immediate API result: the trusted request was not consumed. This
  indication is returned directly, never appended to the output queue. -/
  | busy
  /-- Immediate admission result: the input or tick was not consumed.
  The caller retains it and can drain outputs before retrying. -/
  | blocked
  /-- Immediate admission result: output fits, but retained runtime work
  cannot fit even after eligible cache collection. Input stays with its caller. -/
  | full
  deriving DecidableEq, Repr

/-- A queued control packet cannot outlive the address that licenses it.
DAD uses the unspecified source, so its target identifies that address. -/
def Output.controlUsesAddress (address : Ip6) : Output → Bool
  | .ipv6 _ packet => match packet.content with
    | .nd message => packet.source == address || match message.body with
      | .ns target => packet.source == unspecified && target == address
      | _ => false
    | .data _ => false
  | _ => false

/-- Assignment ends DAD for this target and ends the period in which an
RS may use the unspecified source (RFC 4861 section 4.1; RFC 4862 5.4). -/
def Output.obsoleteOnAssignment (address : Ip6) : Output → Bool
  | .ipv6 _ packet => match packet.content with
    | .nd message => match message.body with
      | .ns target => packet.source == unspecified && target == address
      | .rs => packet.source == unspecified
      | _ => false
    | .data _ => false
  | _ => false

/-- ND control traffic pending before IPv6 is disabled or reinitialized
must not be sent using the former interface state. -/
def Output.isNd : Output → Bool
  | .ipv6 _ packet => match packet.content with
    | .nd _ => true
    | .data _ => false
  | _ => false

/-- RFC 4861 sections 5 and 6.3.2 and RFC 4862 section 5.2 state.
Solicitation timestamps are separate from the cache so eviction or failed
resolution cannot bypass the per-neighbor rate limit. -/
structure State where
  config : Config
  now : Nat := 0
  ipv6Enabled : Bool := true
  arp : List ArpEntry := []
  arpPending : List Packet4 := []
  lastArp : List (Bytes × Nat) := []
  neighbors : List Neighbor := []
  destinations : List Destination := []
  prefixes : List Prefix := []
  routers : List Router := []
  routerCursor : Nat := 0
  routerTried : List Ip6 := []
  addresses : List LocalAddress := []
  lastNs : List (Ip6 × Nat) := []
  lastNa : List (Ip6 × Nat) := []
  linkMtu : Nat := 1500
  curHopLimit : Nat := 64
  baseReachableTime : Nat := 30000
  reachableTime : Nat := 30000
  randomizeAt : Nat := 7200000
  retransTimer : Nat := 1000
  rsSent : Nat := 0
  rsDue : Nat := 0
  rsStopped : Bool := false
  sawRa : Bool := false
  reportedNoRouters : Bool := false
  delayed : List Delayed := []
  announcements : List Announcement := []
  out : List Output := []
  deriving DecidableEq, Repr

/-- Reserve cooldown keys before admitting the work that can send a
solicitation. Timers consequently need no new unreserved key (RFC 1122
section 2.3.2.1; RFC 4861 sections 5.3, 7.2.2, 7.2.6 and 7.3.3).
These are derived sets, not additional stored tables. -/
def arpReservations (s : State) : List Bytes :=
  (s.lastArp.map (·.1) ++ s.arp.map (·.spa) ++ s.arpPending.map (·.destination)).eraseDups

/-- DAD, neighbor resolution and delayed replies reserve their NS cooldown
keys before timer service (RFC 4861 section 7.3.3; RFC 4862 section 5.4). -/
def nsReservations (s : State) : List Ip6 :=
  (s.lastNs.map (·.1) ++ s.neighbors.map (·.address) ++ s.addresses.map (·.address) ++
    s.delayed.map (·.packet.destination)).eraseDups

/-- Local addresses and pending announcement series reserve NA cooldown
keys (RFC 4861 section 7.2.6). -/
def naReservations (s : State) : List Ip6 :=
  (s.lastNa.map (·.1) ++ s.addresses.map (·.address) ++ s.announcements.map (·.target)).eraseDups

/-- Runtime storage and timer-output reservation. A delayed response can
become a neighbor plus a queued packet, so it reserves the same amount as
a neighbor. Four events cover address expiry and DAD service. Configuration
such as the world's IPv4 address list is not runtime work and is not capped
(RFC 4861 sections 5.3, 7.2.2 and 7.2.4; RFC 4862 sections 5.4 and 5.5.4). -/
def workReserve (s : State) : Nat :=
  s.arp.length + s.arpPending.length + 4 * s.addresses.length +
    (s.neighbors.length + s.delayed.length) * (s.config.queueCapacity + 1) +
    s.announcements.length + s.destinations.length + s.prefixes.length +
    s.routers.length + s.routerTried.length + (arpReservations s).length +
    (nsReservations s).length + (naReservations s).length + 5

/-- RFC 2464 section 6 and RFC 4861 section 4.6.1 an outgoing control
packet carries the interface's link address at transmission time, including
packets that were queued or delayed across a link-address change. -/
def currentLinkAddress (s : State) (p : Packet6) : Packet6 :=
  match p.content with
  | .data _ => p
  | .nd m =>
    let options := m.options.map fun o => match o with
      | .sourceLinkAddr _ => .sourceLinkAddr s.config.mac.toList
      | .targetLinkAddr _ => .targetLinkAddr s.config.mac.toList
      | other => other
    { p with content := .nd { m with options } }

/-- RFC 826 and RFC 4861 sections 5.2 and 7.2.2 ordered output queue.
The internal RA batch uses front insertion while its queue is reversed. -/
def emit (s : State) (o : Output) (front : Bool := false) : State :=
  let o := match o with
    | .ipv6 mac packet => .ipv6 mac (currentLinkAddress s packet)
    | other => other
  { s with out := match front with | true => o :: s.out | false => s.out ++ [o] }

/-- RFC 4861 section 5.1 lookup the shared neighbor entry. -/
def neighbor (s : State) (a : Ip6) : Option Neighbor :=
  s.neighbors.find? (fun n => n.address == a)

/-- RFC 4861 section 5.1 replace a shared entry without duplicate keys,
with core's `Admission.replaceKey`. -/
def putNeighbor (s : State) (n : Neighbor) : State :=
  { s with neighbors := Admission.replaceKey Neighbor.address n s.neighbors }

theorem putNeighbor_eq (s : State) (n : Neighbor) :
    putNeighbor s n =
      { s with neighbors := s.neighbors.filter (fun x => x.address != n.address) ++ [n] } := rfl

/-- RFC 4861 sections 5.3, 6.3.5 and 6.3.6 invalidate every destination
using a removed router and retain selection order only for live routers.
Rows are erased by key with core's `Admission.eraseKey`. -/
def removeRouter (s : State) (a : Ip6) : State :=
  { s with routers := Admission.eraseKey Router.address a s.routers
           routerTried := Admission.eraseKey id a s.routerTried
           destinations := Admission.eraseKey Destination.nextHop a s.destinations }

/-- RFC 4861 section 7.3.3 failed neighbors force next-hop determination again. -/
def removeNeighbor (s : State) (a : Ip6) : State :=
  { s with neighbors := Admission.eraseKey Neighbor.address a s.neighbors
           destinations := Admission.eraseKey Destination.nextHop a s.destinations }

/-- RFC 4861 sections 7.2.2 and 7.3.3 failed resolution returns an
Address Unreachable indication for every retained packet before deletion. -/
def failNeighbor (s : State) (a : Ip6) : State :=
  let waiting := (neighbor s a).map (·.queue) |>.getD []
  removeNeighbor (waiting.foldl (fun acc p => emit acc (.addressUnreachable p 3)) s) a

/-- RFC 4861 section 5.3 an entry "not used in some time": never used by
this host's traffic, or last used at least the retention time ago. -/
def neighborIdle (s : State) (n : Neighbor) : Bool :=
  match n.lastUsed with
  | none => true
  | some used => used + s.config.idleRetention ≤ s.now

/-- RFC 4861 section 5.3 optional collection preserves active resolution,
active probes, queued packets, and the independent solicitation cooldown. -/
def collectNeighbor (s : State) (a : Ip6) : State :=
  match neighbor s a with
  | some n =>
    if n.queue.isEmpty && (n.nud == .stale || n.nud == .reachable) &&
        neighborIdle s n then
      { s with neighbors := Admission.eraseKey Neighbor.address a s.neighbors } else s
  | none => s

/-- RFC 4861 section 5.3 optional destination collection preserves entries
with queued traffic and recently used mappings. -/
def collectDestination (s : State) (a : Ip6) : State :=
  let pending := s.neighbors.any fun n => n.queue.any fun p => p.destination == a
  { s with destinations := s.destinations.filter fun d =>
      d.address != a || pending || s.now < d.lastUsed + s.config.idleRetention }

/-- A stable least-key selection. Equal keys retain the earlier table row. -/
def oldestBy {α : Type} (key : α → Nat) : List α → Option α
  | [] => none
  | row :: rest => match oldestBy key rest with
    | none => some row
    | some old => some (if key row ≤ key old then row else old)

/-- Cache collection never interrupts resolution, probes, or retained
packets. Default-router neighbor rows are selected only after other
eligible rows (RFC 4861 section 5.3). -/
def collectibleNeighbors (s : State) : List Neighbor :=
  let eligible := s.neighbors.filter fun n =>
    n.queue.isEmpty && (n.nud == .stale || n.nud == .reachable) && neighborIdle s n
  let ordinary := eligible.filter fun n => !(s.routers.any fun r => r.address == n.address)
  if ordinary.isEmpty then eligible else ordinary

/-- Remove one cache row under storage pressure. Never-used neighbor rows
precede used rows, then the least last-use time wins. ARP collection is
permitted by RFC 826's Related Issue and RFC 1122 section 2.3.2.1; pending
validation polls are considered after other ARP rows. Destination rows
with retained traffic are protected. No cooldown timestamp is removed. The
chosen row is erased with core's `Admission.eraseKey`. -/
def collectOne (s : State) : State :=
  match oldestBy (fun n : Neighbor => n.lastUsed.map (· + 1) |>.getD 0)
      (collectibleNeighbors s) with
  | some n => { s with neighbors := Admission.eraseKey id n s.neighbors }
  | none =>
    let quiet := s.arp.filter fun e => e.polls == 0
    let candidates := if quiet.isEmpty then s.arp else quiet
    match oldestBy (fun e : ArpEntry => e.expires) candidates with
    | some e => { s with arp := Admission.eraseKey ArpEntry.spa e.spa s.arp }
    | none =>
      let candidates := s.destinations.filter fun d =>
        !(s.neighbors.any fun n => n.queue.any fun p => p.destination == d.address)
      match oldestBy (fun d : Destination => d.lastUsed) candidates with
      | some d => { s with destinations := Admission.eraseKey Destination.address d.address s.destinations }
      | none => s

/-- RFC 4862 sections 5.4 and 5.5.4 only assigned, still-valid addresses can
be sources; deprecated addresses remain valid. -/
def assigned (s : State) (a : Ip6) : Bool := s.addresses.any fun x =>
  x.address == a && x.status != .tentative && alive s.now x.validUntil

/-- RFC 4862 section 5.5.4 an immediately deprecated assignment is reported
as such so IP's source selection and destination acceptance remain correct. -/
def reportAssigned (s : State) (a : LocalAddress) (front : Bool := false) : State :=
  let s := { s with out := s.out.filter (fun o => !o.obsoleteOnAssignment a.address) }
  let s := emit s (.assigned a.address) front
  if a.status == .deprecated then emit s (.deprecated a.address) front else s

/-- RFC 4861 section 7.2.2 prefer the prompting packet's assigned source. -/
def solicitationSource (s : State) (prompt : Ip6) : Option Ip6 :=
  if assigned s prompt then some prompt
  else (s.addresses.find? fun a => a.status != .tentative && alive s.now a.validUntil).map (·.address)

/-- RFC 4861 section 7.2.2 retain a small queue and replace the oldest:
core's `Admission.keepRecent` (drop-oldest, unlike core `Queue::push`,
which refuses when full). -/
def enqueue (capacity : Nat) (q : List Packet6) (p : Packet6) : List Packet6 :=
  Admission.keepRecent capacity (q ++ [p])

theorem enqueue_eq (capacity : Nat) (q : List Packet6) (p : Packet6) :
    enqueue capacity q p = (q ++ [p]).drop ((q ++ [p]).length - capacity) := rfl

/-- RFC 4861 sections 7.2.2 and 7.3.3 all NS transmissions share this
cooldown, core's `Admission.Cooldown.allowed`. -/
def nsAllowed (s : State) (a : Ip6) : Bool :=
  Admission.Cooldown.allowed s.lastNs s.retransTimer s.now a

theorem nsAllowed_eq (s : State) (a : Ip6) :
    nsAllowed s a = match s.lastNs.find? (fun x => x.1 == a) with
      | none => true
      | some (_, time) => time + s.retransTimer ≤ s.now := by
  unfold nsAllowed Admission.Cooldown.allowed
  cases s.lastNs.find? (fun x => x.1 == a) <;> rfl

/-- RFC 4861 section 7.3.3 timestamp survives Neighbor Cache deletion. -/
def markNs (s : State) (a : Ip6) : State :=
  { s with lastNs := Admission.Cooldown.mark s.lastNs a s.now }

theorem markNs_eq (s : State) (a : Ip6) :
    markNs s a = { s with lastNs := s.lastNs.filter (fun x => x.1 != a) ++ [(a, s.now)] } := rfl

/-- RFC 4861 sections 4.3 and 7.2.2 multicast and unicast NS fields,
including the required source link-layer option. -/
def nsPacket (s : State) (source target : Ip6) (unicast : Bool) : Packet6 :=
  { source, destination := if unicast then target else solicitedNode target
    content := .nd { body := .ns target, options := [.sourceLinkAddr s.config.mac.toList] } }

/-- RFC 4861 sections 7.2.2 and 7.3.3 one due NS, or fixed failure after
three unanswered attempts and a complete final RetransTimer interval. -/
def serviceNeighbor (s : State) (a : Ip6) : State :=
  match neighbor s a with
  | none => s
  | some original =>
    let n := if original.nud == .delay && original.due ≤ s.now then
      { original with nud := .probe, probes := 0, due := s.now } else original
    if n.nud == .reachable && n.confirmedAt + s.reachableTime ≤ s.now then
      putNeighbor s { n with nud := .stale }
    else if (n.nud == .incomplete || n.nud == .probe) && n.due ≤ s.now then
      if n.probes ≥ 3 then failNeighbor s a
      else if !nsAllowed s a then putNeighbor s n
      else match solicitationSource s n.source with
      | none => s
      | some src =>
        let p := nsPacket s src a (n.nud == .probe)
        let mac := if n.nud == .probe then n.mac else some (multicastMac p.destination)
        match mac with
        | none => s
        | some m =>
          let s := emit (markNs s a) (.ipv6 m p)
          putNeighbor s { n with probes := n.probes + 1, due := s.now + s.retransTimer }
    else s

/-- RFC 4861 section 6.3.6 prefer routers not in INCOMPLETE. When none are
probably reachable, select an untried router or the least recently selected
current router. Lifetime refresh does not change selection order; removal
forgets that router's place, and readmission makes it untried. -/
def selectRouter (s : State) : Option Ip6 :=
  let known := s.routers.filter fun r =>
    match neighbor s r.address with
    | some n => n.nud != .incomplete
    | none => false
  if known.isEmpty then
    let untried := s.routers.find? fun r => !s.routerTried.contains r.address
    match untried with
    | some r => some r.address
    | none => s.routerTried.find? fun a => s.routers.any fun r => r.address == a
  else (known[s.routerCursor % known.length]?).map (·.address)

/-- RFC 4861 sections 5.1 and 5.2: link-local is permanently on-link;
absence of a default router does not imply every destination is on-link. -/
def determineHop (s : State) (destination : Ip6) : Option Ip6 :=
  if isMulticast destination || isLinkLocal destination ||
      s.prefixes.any (fun p => alive s.now p.expires && matchesPrefix destination p.address p.length)
  then some destination else selectRouter s

/-- RFC 4861 sections 5.2 and 8.3 use a destination mapping before recomputation. -/
def currentHop (s : State) (destination : Ip6) : Option Ip6 :=
  match s.destinations.find? (fun d => d.address == destination) with
  | some d => some d.nextHop
  | none => determineHop s destination

/-- RFC 4861 sections 5.2 and 7.3.3 sending to a known next hop triggers
STALE to DELAY while continuing ordinary traffic throughout NUD. -/
def sendToHop (s : State) (p : Packet6) (hop : Ip6) : State :=
  if isMulticast p.destination then emit s (.ipv6 (multicastMac p.destination) p)
  else match neighbor s hop with
  | none =>
    let isRouter := s.routers.any (fun r => r.address == hop) ||
      s.destinations.any (fun d => d.nextHop == hop && d.address != hop)
    let n : Neighbor := { address := hop, source := p.source, due := s.now,
                          queue := [p], isRouter, lastUsed := some s.now }
    serviceNeighbor (putNeighbor s n) hop
  | some n =>
    match n.mac with
    | none => serviceNeighbor (putNeighbor s { n with queue := enqueue s.config.queueCapacity n.queue p, lastUsed := some s.now }) hop
    | some m =>
      let n := if n.nud == .stale || (n.nud == .reachable && n.confirmedAt + s.reachableTime ≤ s.now)
        then { n with nud := .delay, due := s.now + 5000, probes := 0, lastUsed := some s.now }
        else { n with lastUsed := some s.now }
      emit (putNeighbor s n) (.ipv6 m p)

/-- A next hop the link can resolve for this destination. "Address
resolution is never performed on multicast addresses" (RFC 4861 section
7.2.2), and the unspecified address is no neighbor's (RFC 4291 section
2.5.2), so a packet to a unicast destination needs a unicast next hop. A
multicast destination needs no resolution (RFC 2464 section 7). -/
def resolvableHop (destination hop : Ip6) : Bool :=
  isMulticast destination || !(isMulticast hop || hop == unspecified)

/-- RFC 4861 section 5.2 next-hop determination and cache insertion. A
packet whose next hop cannot be resolved has no route. -/
def routePacket (s : State) (p : Packet6) : State :=
  match p.nextHop.orElse (fun _ => currentHop s p.destination) with
  | none => emit s (.noRoute p)
  | some hop =>
    if !resolvableHop p.destination hop then emit s (.noRoute p) else
    let fresh := !(s.destinations.any fun d => d.address == p.destination)
    let s := { s with
      destinations :=
      s.destinations.filter (fun d => d.address != p.destination) ++
        [{ address := p.destination, nextHop := hop, lastUsed := s.now }],
      routerCursor := if fresh && hop != p.destination then s.routerCursor + 1 else s.routerCursor }
    let s := if fresh && hop != p.destination then
      { s with routerTried := s.routerTried.filter (fun a => a != hop) ++ [hop] } else s
    sendToHop s p hop

theorem routePacket_uses_supplied_hop (s : State) (p : Packet6) (hop : Ip6)
    (selected : p.nextHop = some hop) (resolvable : resolvableHop p.destination hop = true) :
    routePacket s p =
      let fresh := !(s.destinations.any fun d => d.address == p.destination)
      let routed := { s with
        destinations := s.destinations.filter (fun d => d.address != p.destination) ++
          [{ address := p.destination, nextHop := hop, lastUsed := s.now }],
        routerCursor := if fresh && hop != p.destination then s.routerCursor + 1 else s.routerCursor }
      let routed := if fresh && hop != p.destination then
        { routed with routerTried := routed.routerTried.filter (fun a => a != hop) ++ [hop] }
        else routed
      sendToHop routed p hop := by
  simp only [routePacket, selected, Option.orElse_some, resolvable, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]

/-- RFC 4861 section 7.2.2: a packet to a unicast destination whose next
hop is multicast or unspecified is not queued for resolution. -/
theorem routePacket_unresolvable (s : State) (p : Packet6) (hop : Ip6)
    (selected : p.nextHop = some hop) (unresolvable : resolvableHop p.destination hop = false) :
    routePacket s p = emit s (.noRoute p) := by
  simp only [routePacket, selected, Option.orElse_some, unresolvable, Bool.not_false, ↓reduceIte]

/-- RFC 894: "the maximum length of an IP datagram sent over an Ethernet is
1500 octets" (RFC 1122 section 2.3.3: "The MTU for an Ethernet is 1500"). -/
def ipv4Mtu : Nat := Link.Eth.maxClientData

/-- RFC 4862 sections 5.4 and 5.5.4 prohibit tentative and invalid sources,
while accepting an application's explicitly selected deprecated source.
RFC 2464 section 2: an IPv6 packet longer than the link MTU is not sent.
The link MTU is 1500 octets, a smaller manually configured value, or a
smaller value from a Router Advertisement's MTU option (`raOption`). -/
def send6 (s : State) (p : Packet6) : State :=
  if !s.ipv6Enabled then s
  else if !assigned s p.source then emit s (.invalidSource p)
  else match p.content with
    | .data bytes =>
      if s.linkMtu < bytes.length then
        emit s (.packetTooLarge true bytes.length s.linkMtu)
      else routePacket s p
    | .nd _ => s

/-- A packet that waited for address resolution is sent once the link
address is known, when its source is still assigned (RFC 4862 section
5.5.4). A data packet is sent only if it is still no longer than the link
MTU, which a Router Advertisement's MTU option may have lowered while it
waited (RFC 2464 section 2); a longer one goes back to IP as
`packetTooLarge`. -/
def release (s : State) (mac : Mac) (p : Packet6) : State :=
  if !assigned s p.source then s else
  match p.content with
  | .data bytes =>
    if s.linkMtu < bytes.length then emit s (.packetTooLarge true bytes.length s.linkMtu)
    else emit s (.ipv6 mac p)
  | .nd _ => emit s (.ipv6 mac p)

/-- RFC 4861 sections 6.3.4, 7.2.3 and 8.3 learn a link address without
claiming forward reachability; resolving INCOMPLETE also transmits its queue. -/
def learn (s : State) (address : Ip6) (mac : Mac) (router : Option Bool) : State :=
  let prior := neighbor s address
  let n := prior.getD { address, source := unspecified, due := s.now }
  let changed := n.mac != some mac
  let n := { n with
    mac := some mac,
    isRouter := router.getD n.isRouter,
    nud := if prior.isNone || changed then .stale else n.nud,
    queue := [] }
  let s := putNeighbor s n
  (prior.map (·.queue) |>.getD []).foldl (fun acc p => release acc mac p) s

/-- RFC 4861 section 9 repeated link-address options have no specified
precedence; choose one of the actual usable instances, never an invented MAC. -/
def sourceMac (m : NdMessage) (c : Choices) : Option Mac :=
  let addresses := m.options.filterMap fun o => match o with
    | .sourceLinkAddr b => ethLinkAddr b
    | _ => none
  addresses[(c.sample 7 (addresses.length - 1)).val]?

/-- RFC 4861 sections 7.2.5 and 8.3 target link-address extraction. -/
def targetMac (m : NdMessage) (c : Choices) : Option Mac :=
  let addresses := m.options.filterMap fun o => match o with
    | .targetLinkAddr b => ethLinkAddr b
    | _ => none
  addresses[(c.sample 8 (addresses.length - 1)).val]?

/-- RFC 4861 sections 7.2.5 and 7.3.3 router demotion is detected on every
NA, including an otherwise ignored changed-address advertisement. The
Override-clear branch preserves the neighbor's IsRouter field as section
7.2.5 requires, while section 7.3.3 still invalidates forwarding state. -/
def receiveNa (s : State) (m : NdMessage) (router solicited override : Bool)
    (target : Ip6) (c : Choices) : State :=
  match neighbor s target with
  | none => s
  | some n =>
    let s := if n.isRouter && !router then removeRouter s target else s
    let supplied := targetMac m c
    if n.nud == .incomplete then
      match supplied with
      | none => s
      | some mac =>
        let n' := { n with
          mac := some mac, isRouter := router,
          nud := if solicited then .reachable else .stale,
          due := s.now + s.reachableTime, confirmedAt := if solicited then s.now else n.confirmedAt,
          queue := [], probes := 0 }
        n.queue.foldl (fun acc p => release acc mac p) (putNeighbor s n')
    else
      let changed := supplied.isSome && supplied != n.mac
      if !override && changed then
        if n.nud == .reachable then putNeighbor s { n with nud := .stale } else s
      else
        putNeighbor s { n with
          mac := supplied.or n.mac, isRouter := router,
          nud := if solicited then .reachable else if changed then .stale else n.nud,
          due := if solicited then s.now + s.reachableTime else n.due,
          confirmedAt := if solicited then s.now else n.confirmedAt,
          probes := if solicited then 0 else n.probes }

/-- RFC 4861 section 7.3.1 upper-layer forward progress confirms only a
resolved neighbor; INCOMPLETE is explicitly unaffected. -/
def confirm (s : State) (nextHop : Ip6) : State :=
  match neighbor s nextHop with
  | some n => if n.nud == .incomplete then s else
      putNeighbor s { n with
        nud := .reachable, due := s.now + s.reachableTime, confirmedAt := s.now, probes := 0 }
  | none => s

/-- RFC 4861 section 6.3.4 on-link processing is independent of SLAAC,
including its two-hour protection; L zero conveys no withdrawal. Under
storage pressure, discard the oldest retained prefixes (section 5.3),
without removing addresses or destination mappings. -/
def onLinkPrefix (s : State) (p : PrefixInfo) : State :=
  if !p.onLink || (p.prefixLength ≥ 10 && isLinkLocal p.prefixAddr) || p.prefixLength > 128 then s else
  let rest := s.prefixes.filter fun old =>
    old.length != p.prefixLength || !matchesPrefix old.address p.prefixAddr p.prefixLength
  let expires := expiration s.now p.validLifetime
  let entry : Prefix := ⟨maskPrefix p.prefixAddr p.prefixLength, p.prefixLength, expires⟩
  let entries := rest ++ [entry]
  { s with prefixes := if alive s.now expires then
      entries.drop (rest.length + 1 - s.config.prefixCapacity)
    else rest }

/-- RFC 4862 section 5.5.3 and RFC 2464 section 4 combine a 64-bit Ethernet
interface identifier with an advertised 64-bit prefix. -/
def makeAddress (s : State) (network : Ip6) : Ip6 := Vector.ofFn fun i =>
  if i.val < 8 then network[i] else s.config.interfaceId[i.val - 8]'(by have := i.isLt; omega)

/-- RFC 4862 sections 5.4.2 and 5.5.3 start listening immediately, and
delay only membership reporting and the first DAD NS. -/
def installAddress (s : State) (a : LocalAddress) (c : Choices) (multicastRa : Bool)
    (front : Bool := false) : State :=
  if s.addresses.any (fun old => old.address == a.address) || isMulticast a.address ||
      a.address == unspecified || !alive s.now a.validUntil then s else
  let dad := !a.anycast && s.config.dupAddrDetectTransmits != 0
  let first := s.addresses.isEmpty
  let delay := if dad && (first || multicastRa) then (c.sample (16 * addressNumber a.address + 2) 1000).val else 0
  let a := { a with status := if dad then .tentative else
                    if alive s.now a.preferredUntil then .preferred else .deprecated,
                    dadDue := s.now + delay, dadSent := 0, dadReceived := 0, joined := !dad }
  let group := solicitedNode a.address
  let listening := s.addresses.any fun old => solicitedNode old.address == group
  let joined := s.addresses.any fun old => old.joined && solicitedNode old.address == group
  let s := if listening then s else emit s (.listen group) front
  let s := if !dad && !joined then emit s (.join group) front else s
  let s := { s with addresses := s.addresses ++ [a] }
  if dad then s else reportAssigned s a front

/-- RFC 4862 section 5.5.3 authenticated advertisements bypass the two-hour
floor only in the short-remaining-lifetime case stated by the RFC. -/
def updatedValid (now : Nat) (old : Expiry) (new : Lifetime) (authenticated : Bool) : Expiry :=
  match new with
  | .infinity => none
  | .seconds seconds =>
    let advertised := seconds * 1000
    match remaining now old with
    | none => if advertised > 7200000 then some (now + advertised) else some (now + 7200000)
    | some rem =>
      if advertised > 7200000 || advertised > rem then some (now + advertised)
      else if rem ≤ 7200000 then if authenticated then some (now + advertised) else old
      else some (now + 7200000)

/-- RFC 4862 section 5.5.3 SLAAC updates preferred lifetime even when the
valid lifetime is protected. Manual and DHCP addresses are never overwritten.
RFC 8981 section 4 explicitly recommends implementation limits on configured
addresses and SLAAC prefixes, including existing SLAAC implementations.
The limit applies only to creation: updates to existing addresses are never
refused, and manually configured and link-local addresses are retained. -/
def autonomousPrefix (s : State) (p : PrefixInfo) (authenticated multicastRa : Bool)
    (c : Choices) (front : Bool := false) : State :=
  if !s.config.autoconfigure || !p.autonomous || isLinkLocal p.prefixAddr ||
      !lifetimeLe p.preferredLifetime p.validLifetime || p.prefixLength != 64 then s else
  let old := s.addresses.find? fun a => a.autoconfigured && a.prefixLength == p.prefixLength &&
    matchesPrefix a.address p.prefixAddr p.prefixLength
  match old with
  | none =>
    if (s.addresses.filter fun a => a.autoconfigured && !isLinkLocal a.address).length ≥
        s.config.slaacCapacity then s else
    installAddress s {
      address := makeAddress s p.prefixAddr, autoconfigured := true,
      prefixLength := p.prefixLength, validUntil := expiration s.now p.validLifetime,
      preferredUntil := expiration s.now p.preferredLifetime } c multicastRa front
  | some a =>
    let validUntil := updatedValid s.now a.validUntil p.validLifetime authenticated
    let preferredUntil := expiration s.now p.preferredLifetime
    let a' := { a with
      validUntil, preferredUntil,
      status := if a.status == .tentative then .tentative
        else if alive s.now preferredUntil then .preferred else .deprecated }
    let s := { s with addresses := s.addresses.map fun x => if x.address == a.address then a' else x }
    if a.status != .deprecated && a'.status == .deprecated then emit s (.deprecated a.address) front
    else if a.status == .deprecated && a'.status == .preferred then emit s (.preferred a.address) front else s

/-- RFC 4861 section 6.3.4 valid options are processed independently and
unrecognized, malformed and irrelevant options have no effect. -/
def raOption (s : State) (o : NdOption) (authenticated multicastRa : Bool) (c : Choices)
    (front : Bool := false) : State :=
  match o with
  | .prefixInfo p => autonomousPrefix (onLinkPrefix s p) p authenticated multicastRa c front
  | .mtu mtu => if 1280 ≤ mtu && mtu ≤ s.config.manualMtu.getD 1500 then { s with linkMtu := mtu } else s
  | _ => s

/-- RA options accumulate output at the front, with one reversal at each
boundary. Repeated valid lifetime changes can emit once per option; using
tail append for each of them would rewalk a growing output list. -/
def reverseOut (s : State) : State := { s with out := s.out.reverse }

theorem reverseOut_involutive (s : State) : reverseOut (reverseOut s) = s := by
  simp [reverseOut]

theorem emit_reverse (s : State) (o : Output) :
    reverseOut (emit s o true) = emit (reverseOut s) o := by
  cases o <;> simp [reverseOut, emit, currentLinkAddress]

theorem reportAssigned_reverse (s : State) (a : LocalAddress) :
    reverseOut (reportAssigned s a true) = reportAssigned (reverseOut s) a := by
  simp only [reportAssigned]
  split <;> simp [reverseOut, emit, List.filter_reverse]

set_option maxHeartbeats 1000000 in
theorem installAddress_reverse (s : State) (a : LocalAddress) (c : Choices)
    (multicastRa : Bool) :
    reverseOut (installAddress s a c multicastRa true) =
      installAddress (reverseOut s) a c multicastRa := by
  simp only [installAddress, reverseOut, emit, reportAssigned]
  split_ifs <;> simp_all only [List.reverse_cons, List.filter_reverse, List.filter_append,
    List.filter_cons, List.filter_nil, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  all_goals split_ifs <;> simp_all [List.reverse_cons, List.append_assoc]

set_option maxHeartbeats 1000000 in
theorem autonomousPrefix_reverse (s : State) (p : PrefixInfo)
    (authenticated multicastRa : Bool) (c : Choices) :
    reverseOut (autonomousPrefix s p authenticated multicastRa c true) =
      autonomousPrefix (reverseOut s) p authenticated multicastRa c := by
  unfold autonomousPrefix
  simp only [reverseOut]
  split
  · simp_all only [↓reduceIte]
  · split
    · split
      · simp_all only [Bool.false_eq_true, ↓reduceIte]
      · simp_all only [Bool.false_eq_true, ↓reduceIte]
        exact installAddress_reverse _ _ _ _
    · split_ifs <;> simp_all only [emit, List.reverse_cons,
        Bool.false_eq_true, ↓reduceIte]

theorem raOption_reverse (s : State) (o : NdOption)
    (authenticated multicastRa : Bool) (c : Choices) :
    reverseOut (raOption s o authenticated multicastRa c true) =
      raOption (reverseOut s) o authenticated multicastRa c := by
  cases o <;> simp only [raOption]
  case prefixInfo p =>
    have frame : onLinkPrefix (reverseOut s) p = reverseOut (onLinkPrefix s p) := by
      unfold onLinkPrefix
      simp only [reverseOut]
      split_ifs <;> first | rfl | simp_all only [Bool.false_eq_true, ↓reduceIte]
    rw [frame]
    exact autonomousPrefix_reverse _ _ _ _ _
  case mtu n =>
    simp only [reverseOut, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> simp_all
    rename_i large range
    have small : n ≤ s.config.manualMtu.getD 1500 := of_decide_eq_true range.2
    omega

def raOptions (s : State) (options : List NdOption) (authenticated multicastRa : Bool)
    (c : Choices) : State :=
  reverseOut (options.foldl
    (fun acc o => raOption acc o authenticated multicastRa c true) (reverseOut s))

/-- Batching preserves every event, its order, and cancellation of obsolete
queued controls, for arbitrary semantic options and arbitrary initial outputs. -/
@[simp] theorem raOptions_eq_fold (s : State) (options : List NdOption)
    (authenticated multicastRa : Bool) (c : Choices) :
    raOptions s options authenticated multicastRa c =
      options.foldl (fun acc o => raOption acc o authenticated multicastRa c) s := by
  have fold (s : State) :
      reverseOut (options.foldl
        (fun acc o => raOption acc o authenticated multicastRa c true) s) =
      options.foldl (fun acc o => raOption acc o authenticated multicastRa c) (reverseOut s) := by
    induction options generalizing s with
    | nil => rfl
    | cons o options ih =>
      simp only [List.foldl_cons, ih, raOption_reverse]
  simpa only [raOptions, reverseOut_involutive] using fold (reverseOut s)

#print axioms raOptions_eq_fold

/-- RFC 4861 sections 6.3.4 and 6.3.7 RA union semantics, positive values
authoritative, unspecified values preserved, and stop only after an RS was sent.
Section 6.3.4 records the source link-layer address "in the Neighbor Cache
entry for the router (creating an entry if necessary)" and sets IsRouter.
An existing entry is always updated, new or changed addresses becoming STALE
as in section 7.2.3; a created entry is STALE with IsRouter TRUE. This
holds whatever the Router Lifetime: lifetime zero only keeps the source out
of the Default Router List, and a host may still need the router as a
neighbor. The neighbor cache bounds the new row by its own admission
(`roomRows`, with section 5.3 collection in `effects`), as for an NS.
`receiveRa_creates` in `Capacity` proves the RA adds at most its source's
row. -/
def receiveRa (s : State) (ip : IpFields) (m : NdMessage) (hop : Option Nat)
    (managed other : Bool) (lifetime : Nat) (reachable retrans : Option Nat)
    (authenticated : Bool) (c : Choices) : State :=
  let existing := s.routers.any fun r => r.address == ip.src
  let capacity := s.config.routerCapacity
  let victim := (c.sample 9 s.routers.length).val
  let s := if lifetime > 0 && !existing && s.routers.length ≥ capacity && victim > 0 then
    match s.routers[victim - 1]? with
    | some r => removeRouter s r.address
    | none => s
    else s
  let admit := existing || s.routers.length < capacity
  let s := if lifetime = 0 then removeRouter s ip.src else if existing then
    { s with routers := s.routers.map fun r => if r.address == ip.src then
      { r with expires := s.now + 1000 * lifetime } else r }
    else if admit then
    { s with routers := s.routers ++ [{ address := ip.src, expires := s.now + 1000 * lifetime }] }
    else s
  let base := match reachable with
    | some n => if n = 0 then s.baseReachableTime else n
    | none => s.baseReachableTime
  let changed := base != s.baseReachableTime
  let s := { s with
    curHopLimit := match hop with
      | some n => if n = 0 then s.curHopLimit else n
      | none => s.curHopLimit,
    baseReachableTime := base,
    reachableTime := if changed then reachableSample c base else s.reachableTime,
    randomizeAt := if changed then s.now + 7200000 else s.randomizeAt,
    retransTimer := match retrans with
      | some n => if n = 0 then s.retransTimer else n
      | none => s.retransTimer,
    sawRa := true,
    rsStopped := s.rsStopped || (s.rsSent > 0 && lifetime > 0) }
  let s := match sourceMac m c with
    | some mac => learn s ip.src mac (some true)
    | none => match neighbor s ip.src with
      | some n => putNeighbor s { n with isRouter := true }
      | none => s
  let s := raOptions s m.options authenticated (isMulticast ip.dst) c
  emit (emit s (.configurationFlags managed other))
    (.parameters s.curHopLimit s.linkMtu s.reachableTime s.retransTimer)

/-- RFC 4862 sections 5.4.5 and 5.5.4 remove an address, leaving a shared
solicited-node membership only when the last address using it disappears.
Its pending announcement series leaves too (RFC 4861 section 7.2.6);
the independent cooldown still protects any later readmission. -/
def removeAddress (s : State) (a : Ip6) : State :=
  let group := solicitedNode a
  let wasJoined := s.addresses.any fun old => old.address == a && old.joined
  let addresses := (s.addresses.filter (fun old => old.address != a)).map fun old =>
    if wasJoined && solicitedNode old.address == group then { old with joined := true } else old
  let shared := addresses.any fun old => solicitedNode old.address == group
  let s := { s with
    addresses,
    out := s.out.filter (fun o => !o.controlUsesAddress a),
    neighbors := s.neighbors.map (fun n => { n with queue := n.queue.filter (fun p => p.source != a) }),
    announcements := s.announcements.filter (fun announcement => announcement.target != a),
    delayed := s.delayed.filter (fun d => d.packet.source != a) }
  if shared then s else emit s (.leave group)

/-- RFC 4862 section 5.4.5 DAD failure is logged and prevents assignment;
hardware-derived duplicate link-local identifiers disable IPv6 only. -/
def duplicateAddress (s : State) (a : Ip6) : State :=
  let derived := s.addresses.any fun old => old.address == a && old.hardwareDerived
  let s := emit (removeAddress s a) (.duplicate a)
  if isLinkLocal a && derived then
    emit { s with
      ipv6Enabled := false, delayed := [], announcements := [],
      out := s.out.filter (fun o => !o.isNd),
      neighbors := s.neighbors.map (fun n => { n with queue := [] }) } .ipv6Disabled
  else s

/-- RFC 4862 section 5.4.3 DAD NS collision tests use observed counts and
the interface's fixed multicast loopback semantics, including before first NS. -/
def dadSolicitation (s : State) (a : LocalAddress) (source : Ip6) : State :=
  if source != unspecified then s else
  let received := a.dadReceived + 1
  let expected := if s.config.multicastLoopback then a.dadSent else 0
  if a.dadSent = 0 || received > expected then duplicateAddress s a.address else
  { s with addresses := s.addresses.map fun old =>
      if old.address == a.address then { old with dadReceived := received } else old }

/-- RFC 4861 sections 7.2.3, 7.2.4 and 7.2.7 NS learning and NA response,
including a queued control packet when the solicitor has no known MAC. -/
def receiveNs (s : State) (ip : IpFields) (m : NdMessage) (target : Ip6) (c : Choices) : State :=
  match s.addresses.find? (fun a => a.address == target && alive s.now a.validUntil) with
  | none => s
  | some a =>
    if a.status == .tentative then dadSolicitation s a ip.src else
    let s := if ip.src == unspecified then s else
      match sourceMac m c with
      | some mac => learn s ip.src mac none
      | none => s
    let p : Packet6 :=
      { source := target, destination := if ip.src == unspecified then allNodes else ip.src
        content := .nd { body := .na false (ip.src != unspecified) (!a.anycast) target,
                         options := [.targetLinkAddr s.config.mac.toList] } }
    if a.anycast then
      { s with delayed := s.delayed ++ [{ due := s.now + (c.sample (16 * addressNumber target + 3) 1000).val, packet := p }] }
    else sendToHop s p p.destination

/-- RFC 4861 sections 8.1 and 8.3 derive the redirect sender check from
current routing state, even if the destination was not previously cached. -/
def receiveRedirect (s : State) (ip : IpFields) (m : NdMessage) (target destination : Ip6)
    (c : Choices) : State :=
  if currentHop s destination != some ip.src || isMulticast destination ||
      (!isLinkLocal target && target != destination) then s else
  let s := { s with destinations := s.destinations.filter (fun d => d.address != destination) ++
    [{ address := destination, nextHop := target, lastUsed := s.now }] }
  match targetMac m c with
  | none =>
    if target == destination then s else
    match neighbor s target with
    | some n => putNeighbor s { n with isRouter := true }
    | none => s
  | some mac => learn s target mac (if target != destination then some true else none)

/-- RFC 4861 sections 6 through 8 and RFC 4862 section 5.4: a host ignores
RS, never responds to a tentative target, and drops every packet whose IP
destination is tentative, including an otherwise valid NS or NA. RFC 4862
section 5.5.4: an invalid address is not recognized as a unicast destination,
so ND unicast to any address not `assigned` is dropped; deprecated addresses
remain `assigned` and keep receiving. RFC 4291 section 2.7: "Multicast
addresses must not be used as source addresses in IPv6 packets", so a
message from a multicast source is dropped: it names no neighbor to learn
or to answer. -/
def receiveNd (s : State) (ip : IpFields) (m : NdMessage) (authenticated : Bool) (c : Choices) : State :=
  if !s.ipv6Enabled || s.addresses.any (fun a => a.address == ip.dst && a.status == .tentative)
      || (!isMulticast ip.dst && !assigned s ip.dst) || isMulticast ip.src
  then s else
  match m.body with
  | .rs => s
  | .ra hop managed other lifetime reachable retrans =>
    receiveRa s ip m hop managed other lifetime reachable retrans authenticated c
  | .ns target => receiveNs s ip m target c
  | .na router solicited override target =>
    match s.addresses.find? (fun a => a.address == target) with
    | some a => if a.status == .tentative then duplicateAddress s target else s
    | none => receiveNa s m router solicited override target c
  | .redirect target destination => receiveRedirect s ip m target destination c

/-- RFC 4862 section 5.4.2 DAD NS has unspecified source and no SLLA. -/
def dadPacket (target : Ip6) : Packet6 :=
  { source := unspecified, destination := solicitedNode target,
    content := .nd { body := .ns target, options := [] } }

/-- RFC 4862 sections 5.4.2 and 5.4: join after the selected delay, send
the configured number of NS, and wait the full final RetransTimer interval. -/
def serviceDad (s : State) (address : Ip6) : State :=
  match s.addresses.find? (fun a => a.address == address) with
  | none => s
  | some a =>
    if a.status != .tentative || a.dadDue > s.now then s else
    if a.dadSent ≥ s.config.dupAddrDetectTransmits then
      let a' := { a with status := if alive s.now a.preferredUntil then .preferred else .deprecated }
      reportAssigned { s with addresses := s.addresses.map fun x => if x.address == address then a' else x } a'
    else if !nsAllowed s address then s else
      let shared := s.addresses.any fun x => x.joined && solicitedNode x.address == solicitedNode address
      let s := if !a.joined && !shared then emit s (.join (solicitedNode address)) else s
      let a' := { a with joined := true, dadSent := a.dadSent + 1, dadDue := s.now + s.retransTimer }
      let s := { s with addresses := s.addresses.map fun x => if x.address == address then a' else x }
      emit (markNs s address) (.ipv6 (multicastMac (solicitedNode address)) (dadPacket address))

/-- RFC 4861 section 6.3.7 initial bounded delay, three RS at four-second
intervals, and a no-router conclusion one second after the final solicitation. -/
def serviceRs (s : State) : State :=
  if s.rsStopped || s.rsDue > s.now then s else
  if s.rsSent ≥ s.config.rsLimit then
    if !s.sawRa && !s.reportedNoRouters then emit { s with reportedNoRouters := true } .noRouters else s
  else
    let source := (solicitationSource s unspecified).getD unspecified
    let options := if source == unspecified then [] else [.sourceLinkAddr s.config.mac.toList]
    let p : Packet6 := { source, destination := allRouters, content := .nd { body := .rs, options } }
    emit { s with rsSent := s.rsSent + 1, rsDue := s.now + (if s.rsSent + 1 = s.config.rsLimit then 1000 else 4000) }
      (.ipv6 (multicastMac allRouters) p)

/-- RFC 4861 section 6.3.7: "A host sends Router Solicitations to the
all-routers multicast address", the destination `Link.Nd.Encodes` requires
of a solicitation. Every solicitation this host sends goes there, in a frame
to the mapped all-routers MAC. -/
theorem serviceRs_allRouters (s : State) :
    (serviceRs s).out = s.out ∨ (serviceRs s).out = s.out ++ [.noRouters] ∨
    ∃ p : Packet6, (serviceRs s).out = s.out ++ [.ipv6 (multicastMac allRouters) p]
      ∧ p.destination = allRouters ∧ ∃ options, p.content = .nd { body := .rs, options } := by
  unfold serviceRs
  split_ifs <;> simp [emit, currentLinkAddress] <;> exact ⟨_, rfl⟩

/-- RFC 4861 section 7.2.6 unsolicited NAs have S and R clear and TLLA.
The section literally says RetransTimer seconds, although section 6.3.2
defines the variable in milliseconds. This model conservatively uses that
literal minimum, converting it to milliseconds for repeated announcements. -/
def serviceAnnouncement (s : State) (target : Ip6) : State :=
  match s.announcements.find? (fun a => a.target == target) with
  | none => s
  | some a =>
    let ready := Admission.Cooldown.allowed s.lastNa (1000 * s.retransTimer) s.now target
    if a.due > s.now || a.sent ≥ a.limit || !assigned s target || !ready then s else
    let p : Packet6 := {
      source := target, destination := allNodes,
      content := .nd { body := .na false false a.override target,
                       options := [.targetLinkAddr s.config.mac.toList] } }
    let a' := { a with sent := a.sent + 1, due := s.now + 1000 * s.retransTimer }
    emit { s with
      announcements := s.announcements.map (fun x => if x.target == target then a' else x),
      lastNa := Admission.Cooldown.mark s.lastNa target s.now }
      (.ipv6 (multicastMac allNodes) p)

theorem serviceAnnouncement_eq (s : State) (target : Ip6) :
    serviceAnnouncement s target =
      match s.announcements.find? (fun a => a.target == target) with
      | none => s
      | some a =>
        let ready := match s.lastNa.find? (fun old => old.1 == target) with
          | none => true
          | some (_, last) => last + 1000 * s.retransTimer ≤ s.now
        if a.due > s.now || a.sent ≥ a.limit || !assigned s target || !ready then s else
        let p : Packet6 := {
          source := target, destination := allNodes,
          content := .nd { body := .na false false a.override target,
                           options := [.targetLinkAddr s.config.mac.toList] } }
        let a' := { a with sent := a.sent + 1, due := s.now + 1000 * s.retransTimer }
        emit { s with
          announcements := s.announcements.map (fun x => if x.target == target then a' else x),
          lastNa := s.lastNa.filter (fun old => old.1 != target) ++ [(target, s.now)] }
          (.ipv6 (multicastMac allNodes) p) := by
  unfold serviceAnnouncement Admission.Cooldown.allowed
  cases s.announcements.find? (fun a => a.target == target) with
  | none => rfl
  | some a => cases s.lastNa.find? (fun old => old.1 == target) <;> rfl

/-- RFC 1122 section 2.3.2.1 per-destination ARP flood prevention at one
request per second, independent of cache invalidation. -/
def arpAllowed (s : State) (a : Bytes) : Bool :=
  Admission.Cooldown.allowed s.lastArp s.config.arpRequestInterval s.now a

theorem arpAllowed_eq (s : State) (a : Bytes) :
    arpAllowed s a = match s.lastArp.find? (fun x => x.1 == a) with
      | none => true
      | some (_, time) => time + s.config.arpRequestInterval ≤ s.now := by
  unfold arpAllowed Admission.Cooldown.allowed
  cases s.lastArp.find? (fun x => x.1 == a) <;> rfl

/-- RFC 1122 section 2.3.2.1 the flood limit covers broadcasts and unicast
polls together, and its history survives translation-table invalidation. -/
def markArp (s : State) (a : Bytes) : State :=
  { s with lastArp := Admission.Cooldown.mark s.lastArp a s.now }

theorem markArp_eq (s : State) (a : Bytes) :
    markArp s a = { s with lastArp := s.lastArp.filter (fun x => x.1 != a) ++ [(a, s.now)] } := rfl

/-- RFC 1122 section 2.3.2.1 timeout expires an entry even when it is in
use. Polling retains it until the configured unanswered polls fail;
advice-only retains it until a delivery-failure event or a replacement. -/
def arpEntryUsable (s : State) (entry : ArpEntry) : Bool :=
  match s.config.arpAging with
  | .timeout => s.now < entry.expires
  | .poll _ | .advice => true

/-- RFC 1122 section 2.3.2.1 unicast validation polls. A failed sequence
waits a complete poll interval after the last unanswered request before
deleting the entry. An accepted ARP sender refresh resets the sequence. -/
def validateArpEntry (s : State) (address : Bytes) : State :=
  match s.config.arpAging, s.arp.find? (fun e => e.spa == address) with
  | .timeout, some entry =>
    if entry.expires ≤ s.now then
      { s with arp := s.arp.filter (fun e => e.spa != address) }
    else s
  | .poll attempts, some entry =>
    if entry.expires > s.now then s
    else if entry.polls ≥ attempts then
      { s with arp := s.arp.filter (fun e => e.spa != address) }
    else if !arpAllowed s address then s
    else match s.config.ipv4.head? with
      | none => { s with arp := s.arp.filter (fun e => e.spa != address) }
      | some source =>
        let request : ArpPacket := {
          hrd := 1, pro := 0x0800, op := 1,
          sha := s.config.mac.toList, spa := source,
          tha := s.config.arpRequestHardware.toList, tpa := address }
        let s := { s with arp := s.arp.map fun e => if e.spa == address then
          { e with polls := e.polls + 1, expires := s.now + s.config.arpPollInterval } else e }
        emit (markArp s address) (.arp entry.sha request)
  | _, _ => s

/-- RFC 826 Packet Generation and RFC 1122 section 2.3.2.1 throttled retry. -/
def serviceArp (s : State) (p : Packet4) : State :=
  if !arpAllowed s p.destination then s else
  let request : ArpPacket := {
    hrd := 1, pro := 0x0800, op := 1,
    sha := s.config.mac.toList, spa := p.source, tha := s.config.arpRequestHardware.toList,
    tpa := p.destination }
  emit (markArp s p.destination)
    (.arp (List.replicate 6 255) request)

/-- RFC 1122 section 2.3.2.2 sends immediately if resolved and otherwise
retains the latest packet for each destination. IP supplies the IPv4 next hop. -/
def send4 (s : State) (p : Packet4) : State :=
  if ipv4Mtu < p.bytes.length then
    emit s (.packetTooLarge false p.bytes.length ipv4Mtu)
  else if p.destination == [255, 255, 255, 255] &&
      (s.config.ipv4.contains p.source || p.source == [0, 0, 0, 0]) then
    emit s (.ipv4 (List.replicate 6 255) p)
  else if !s.config.ipv4.contains p.source || p.destination.length != 4 then s else
  match s.arp.find? (fun e => e.spa == p.destination && arpEntryUsable s e) with
  | some entry => emit s (.ipv4 entry.sha p)
  | none =>
    let waiting := s.arpPending.filter (fun old => old.destination == p.destination) ++ [p]
    let kept := waiting.drop (waiting.length - s.config.arpQueueCapacity)
    serviceArp { s with arpPending :=
      s.arpPending.filter (fun old => old.destination != p.destination) ++ kept } p

theorem send4_initializing_broadcast (s : State) (bytes : Bytes)
    (fits : bytes.length ≤ ipv4Mtu) :
    send4 s ⟨[0, 0, 0, 0], [255, 255, 255, 255], bytes⟩ =
      emit s (.ipv4 (List.replicate 6 255) ⟨[0, 0, 0, 0], [255, 255, 255, 255], bytes⟩) := by
  simp [send4, Nat.not_lt.mpr fits]

/-- RFC 894: an IPv4 datagram longer than 1500 octets is refused whole. -/
theorem send4_oversize (s : State) (p : Packet4) (large : ipv4Mtu < p.bytes.length) :
    send4 s p = emit s (.packetTooLarge false p.bytes.length ipv4Mtu) := by
  simp [send4, large]

/-- RFC 2464 section 2: an IPv6 packet longer than the link MTU is refused
whole. -/
theorem send6_oversize (s : State) (p : Packet6) (bytes : Bytes)
    (enabled : s.ipv6Enabled = true) (source : assigned s p.source = true)
    (data : p.content = .data bytes) (large : s.linkMtu < bytes.length) :
    send6 s p = emit s (.packetTooLarge true bytes.length s.linkMtu) := by
  simp [send6, enabled, source, data, large]

/-- RFC 894: every IPv4 datagram `send4` queues for the wire, at once or to
wait for address resolution, is at most 1500 octets. -/
theorem send4_fits (s : State) (p : Packet4) :
    (∀ dst q, Output.ipv4 dst q ∈ (send4 s p).out → Output.ipv4 dst q ∈ s.out ∨ q.bytes.length ≤ ipv4Mtu)
    ∧ ∀ q ∈ (send4 s p).arpPending, q ∈ s.arpPending ∨ q.bytes.length ≤ ipv4Mtu := by
  unfold send4
  by_cases large : ipv4Mtu < p.bytes.length
  · simp only [large, ↓reduceIte, emit]
    exact ⟨fun dst q h => Or.inl (by simpa using h), fun q h => Or.inl h⟩
  · have fits : p.bytes.length ≤ ipv4Mtu := Nat.le_of_not_lt large
    simp only [large, ↓reduceIte]
    split
    · simp only [emit]
      refine ⟨fun dst q h => ?_, fun q h => Or.inl h⟩
      rcases List.mem_append.mp h with old | new
      · exact Or.inl old
      · simp only [List.mem_singleton, Output.ipv4.injEq] at new
        exact Or.inr (new.2 ▸ fits)
    · split
      · exact ⟨fun dst q h => Or.inl h, fun q h => Or.inl h⟩
      · split
        · simp only [emit]
          refine ⟨fun dst q h => ?_, fun q h => Or.inl h⟩
          rcases List.mem_append.mp h with old | new
          · exact Or.inl old
          · simp only [List.mem_singleton, Output.ipv4.injEq] at new
            exact Or.inr (new.2 ▸ fits)
        · unfold serviceArp
          split
          · refine ⟨fun dst q h => Or.inl h, fun q h => ?_⟩
            rcases List.mem_append.mp h with old | kept
            · exact Or.inl (List.mem_filter.mp old).1
            · rcases List.mem_append.mp (List.mem_of_mem_drop kept) with waiting | new
              · exact Or.inl (List.mem_filter.mp waiting).1
              · exact Or.inr (List.mem_singleton.mp new ▸ fits)
          · simp only [emit, markArp]
            refine ⟨fun dst q h => ?_, fun q h => ?_⟩
            · rcases List.mem_append.mp h with old | new
              · exact Or.inl old
              · simp at new
            · rcases List.mem_append.mp h with old | kept
              · exact Or.inl (List.mem_filter.mp old).1
              · rcases List.mem_append.mp (List.mem_of_mem_drop kept) with waiting | new
                · exact Or.inl (List.mem_filter.mp waiting).1
                · exact Or.inr (List.mem_singleton.mp new ▸ fits)

/-- RFC 2464 section 2: `send6` hands a data packet to next-hop
determination only when it is no longer than the link MTU. -/
theorem send6_fits (s : State) (p : Packet6) (bytes : Bytes) (data : p.content = .data bytes) :
    send6 s p = s ∨ send6 s p = emit s (.invalidSource p)
    ∨ send6 s p = emit s (.packetTooLarge true bytes.length s.linkMtu)
    ∨ (bytes.length ≤ s.linkMtu ∧ send6 s p = routePacket s p) := by
  unfold send6
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · simp only [data]
      split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · rename_i small
        exact Or.inr (Or.inr (Or.inr ⟨Nat.le_of_not_lt small, rfl⟩))

/-- RFC 826 Packet Reception: hardware and protocol checks, merge existing
sender before testing target or opcode, add new sender only when target is
local, then reply to REQUEST. Optional length checks are both enabled.
A station with no IPv4 address does not speak the protocol in ar$pro and
discards the packet before the merge. RFC 1122 section 2.3.2.1 resets the
sender's timeout on refresh. -/
def receiveArp (s : State) (p : ArpPacket) : State :=
  if s.config.ipv4.isEmpty then s else
  if p.hrd != 1 || p.pro != 0x0800 || p.sha.length != 6 || p.tha.length != 6 ||
      p.spa.length != 4 || p.tpa.length != 4 then s else
  let merge := s.arp.any fun e => e.spa == p.spa
  let targeted := s.config.ipv4.contains p.tpa
  let s := if merge || targeted then
    { s with arp := s.arp.filter (fun e => e.spa != p.spa) ++
      [{ spa := p.spa, sha := p.sha, expires := s.now + s.config.arpTimeout }] }
    else s
  let waiting := if merge || targeted then s.arpPending.filter (fun q => q.destination == p.spa) else []
  let s := if merge || targeted then { s with arpPending := s.arpPending.filter (fun q => q.destination != p.spa) } else s
  let s := waiting.foldl (fun acc q => emit acc (.ipv4 p.sha q)) s
  if !targeted || p.op != 1 then s else
  emit s (.arp p.sha { p with op := 2, sha := s.config.mac.toList, spa := p.tpa, tha := p.sha, tpa := p.spa })

/-- The station RFC 826 reception sees: Ethernet hardware, this interface's
address, and IPv4 with each configured address. -/
def arpStation (s : State) : Arp.Station :=
  { hrd := 1, hw := s.config.mac.toList, addrs := s.config.ipv4.map fun a => (0x0800, a) }

/-- The engine's ARP cache as RFC 826's translation table. -/
def arpTable (s : State) : Arp.Table := s.arp.map fun e => ⟨0x0800, e.spa, e.sha⟩

/-- The output request for an RFC 826 reply. -/
def arpReplyOutput : Option Arp.Reply → List Output
  | none => []
  | some reply => [.arp reply.toHw reply.packet]

/-- Sending the packets that waited for one address only appends them. -/
theorem fold_emit_ipv4 (sha : Bytes) (waiting : List Packet4) (s : State) :
    waiting.foldl (fun acc q => emit acc (.ipv4 sha q)) s =
      { s with out := s.out ++ waiting.map (Output.ipv4 sha) } := by
  induction waiting generalizing s with
  | nil => simp
  | cons q rest ih =>
    rw [List.foldl_cons, ih]
    simp [emit]

/-- `receiveArp` is RFC 826 Packet Reception. For every state and every
well-formed packet, the cache afterwards holds the entries `Arp.receive`
gives with both optional length checks on, and the only ARP output is its
reply. The IPv4 packets that waited for the sender (RFC 1122 section
2.3.2.2) go out before the reply. This covers the station with no IPv4
address, where both discard the packet. RFC 826 keeps a merged entry in
place and the engine moves it to the end, so the tables agree as sets. -/
theorem receiveArp_receive (s : State) (p : ArpPacket) (valid : s.config.Valid)
    (formed : Link.Arp.WellFormed p) :
    (∀ e, e ∈ arpTable (receiveArp s p) ↔
      e ∈ (Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p).1) ∧
    ∃ waiting : List Packet4, (receiveArp s p).out =
      s.out ++ waiting.map (Output.ipv4 p.sha) ++
        arpReplyOutput (Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p).2 := by
  obtain ⟨tha, tpa, -⟩ := formed
  have lengths : s.config.ipv4.all (fun a => a.length == 4) = true := valid.2.2.2.2.2.1
  cases addresses : s.config.ipv4 with
  | nil =>
    have same : receiveArp s p = s := by simp [receiveArp, addresses]
    have none : Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p = (arpTable s, none) := by
      simp [Arp.receive, arpStation, addresses]
    rw [same, none]
    exact ⟨fun _ => Iff.rfl, [], by simp [arpReplyOutput]⟩
  | cons mine rest =>
    rw [addresses] at lengths
    have mineLength : mine.length = 4 := by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at lengths
      exact lengths.1
    have hw : s.config.mac.toList.length = 6 := by simp
    by_cases hrd : p.hrd = 1
    case neg =>
      have same : receiveArp s p = s := by simp [receiveArp, hrd]
      have none : Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p = (arpTable s, none) := by
        simp [Arp.receive, arpStation, hrd]
      rw [same, none]
      exact ⟨fun _ => Iff.rfl, [], by simp [arpReplyOutput]⟩
    by_cases sha : p.sha.length = 6
    case neg =>
      have same : receiveArp s p = s := by simp [receiveArp, sha]
      have none : Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p = (arpTable s, none) := by
        simp [Arp.receive, arpStation, hrd, sha]
      rw [same, none]
      exact ⟨fun _ => Iff.rfl, [], by simp [arpReplyOutput]⟩
    by_cases pro : p.pro = 0x0800
    case neg =>
      have same : receiveArp s p = s := by simp [receiveArp, pro]
      have silent : (List.map (fun a => (0x0800, a)) (mine :: rest)).find?
          (fun x : Nat × Bytes => x.1 == p.pro) = none := by
        rw [List.find?_eq_none]
        intro x member
        simp only [List.mem_map] at member
        obtain ⟨a, _, rfl⟩ := member
        simp only [beq_iff_eq]
        exact fun h => pro h.symm
      have none : Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p = (arpTable s, none) := by
        simp only [Arp.receive, arpStation, addresses, silent]
        simp
      rw [same, none]
      exact ⟨fun _ => Iff.rfl, [], by simp [arpReplyOutput]⟩
    by_cases spa : p.spa.length = 4
    case neg =>
      have same : receiveArp s p = s := by simp [receiveArp, spa]
      have none : Arp.receive (arpStation s) ⟨true, true⟩ (arpTable s) p = (arpTable s, none) := by
        simp [Arp.receive, arpStation, addresses, hrd, sha, pro, spa, mineLength]
      rw [same, none]
      exact ⟨fun _ => Iff.rfl, [], by simp [arpReplyOutput]⟩
    rw [sha] at tha
    rw [spa] at tpa
    have targeted : (arpStation s).addrs.contains (p.pro, p.tpa) = s.config.ipv4.contains p.tpa := by
      simp [arpStation, pro]
    have merged : ((arpTable s).any fun e => e.pro == p.pro && e.spa == p.spa) =
        s.arp.any fun e => e.spa == p.spa := by
      simp [arpTable, pro, List.any_map, Function.comp_def]
    have speaks : (arpStation s).addrs.find? (fun x : Nat × Bytes => x.1 == p.pro) =
        some (0x0800, mine) := by
      simp [arpStation, addresses, pro]
    have unmerged : (s.arp.any fun e => e.spa == p.spa) = false → ∀ e : Arp.Entry,
        (∃ a ∈ s.arp, ({ pro := 2048, spa := a.spa, sha := a.sha } : Arp.Entry) = e) ↔
          ∃ a ∈ s.arp, (if a.spa = p.spa then ({ pro := 2048, spa := a.spa, sha := p.sha } : Arp.Entry)
            else { pro := 2048, spa := a.spa, sha := a.sha }) = e := by
      intro absent e
      simp only [List.any_eq_false, beq_iff_eq] at absent
      constructor
      · rintro ⟨a, member, rfl⟩
        exact ⟨a, member, by simp [absent a member]⟩
      · rintro ⟨a, member, rfl⟩
        exact ⟨a, member, by simp [absent a member]⟩
    have added : ∀ e : Arp.Entry,
        (∃ a ∈ s.arp, ¬a.spa = p.spa ∧ ({ pro := 2048, spa := a.spa, sha := a.sha } : Arp.Entry) = e) ∨
            e = { pro := 2048, spa := p.spa, sha := p.sha } ↔
          (∃ a ∈ s.arp, (if a.spa = p.spa then ({ pro := 2048, spa := a.spa, sha := p.sha } : Arp.Entry)
            else { pro := 2048, spa := a.spa, sha := a.sha }) = e) ∨
            e = { pro := 2048, spa := p.spa, sha := p.sha } := by
      intro e
      constructor
      · rintro (⟨a, member, other, rfl⟩ | rfl)
        · exact Or.inl ⟨a, member, by simp [other]⟩
        · exact Or.inr rfl
      · rintro (⟨a, member, rfl⟩ | rfl)
        · by_cases same : a.spa = p.spa
          · exact Or.inr (by simp [same])
          · exact Or.inl ⟨a, member, same, by simp [same]⟩
        · exact Or.inr rfl
    have refreshed : (s.arp.any fun e => e.spa == p.spa) = true → ∀ e : Arp.Entry,
        (∃ a ∈ s.arp, ¬a.spa = p.spa ∧ ({ pro := 2048, spa := a.spa, sha := a.sha } : Arp.Entry) = e) ∨
            e = { pro := 2048, spa := p.spa, sha := p.sha } ↔
          ∃ a ∈ s.arp, (if a.spa = p.spa then ({ pro := 2048, spa := a.spa, sha := p.sha } : Arp.Entry)
            else { pro := 2048, spa := a.spa, sha := a.sha }) = e := by
      intro present e
      simp only [List.any_eq_true, beq_iff_eq] at present
      obtain ⟨known, knownMember, knownSame⟩ := present
      constructor
      · rintro (⟨a, member, other, rfl⟩ | rfl)
        · exact ⟨a, member, by simp [other]⟩
        · exact ⟨known, knownMember, by simp [knownSame]⟩
      · rintro ⟨a, member, rfl⟩
        by_cases same : a.spa = p.spa
        · exact Or.inr (by simp [same])
        · exact Or.inl ⟨a, member, same, by simp [same]⟩
    have speaking : s.config.ipv4.isEmpty = false := by simp [addresses]
    have station : (arpStation s).hrd = 1 ∧ (arpStation s).hw = s.config.mac.toList := ⟨rfl, rfl⟩
    cases hm : (s.arp.any fun e => e.spa == p.spa) <;>
      cases ht : s.config.ipv4.contains p.tpa <;>
      by_cases op : p.op = 1 <;>
      simp only [receiveArp, Arp.receive, speaking, speaks, merged, targeted, hm, ht,
        station, hrd, sha, spa, hw, mineLength, op, fold_emit_ipv4, Link.Arp.opRequest] <;>
      simp [pro, tha, tpa, op, emit, arpTable, arpReplyOutput, Link.Arp.opReply] <;>
      first | exact unmerged hm | exact added | exact refreshed hm

#print axioms receiveArp_receive

/-- `serviceArp` is RFC 826 Packet Generation. When the flood limit lets a
request out for a packet whose source is one of the host's IPv4 addresses,
the one output is a well-formed request the protocol's station may generate
for that target (`Arp.IsRequest`), sent to the broadcast address. `send4`
admits only such packets, so every request the engine makes for a waiting
packet is one RFC 826 allows. -/
theorem serviceArp_request (s : State) (p : Packet4) (valid : s.config.Valid)
    (source : p.source ∈ s.config.ipv4) (target : p.destination.length = 4)
    (allowed : arpAllowed s p.destination = true) :
    ∃ request : ArpPacket,
      (serviceArp s p).out = s.out ++ [.arp (List.replicate 6 255) request] ∧
      Arp.IsRequest (arpStation s) 0x0800 p.destination request ∧
      Link.Arp.WellFormed request := by
  have lengths : s.config.ipv4.all (fun a => a.length == 4) = true := valid.2.2.2.2.2.1
  have sourceLength : p.source.length = 4 := by
    simpa using (List.all_eq_true.mp lengths) p.source source
  refine ⟨{ hrd := 1, pro := 0x0800, op := 1, sha := s.config.mac.toList, spa := p.source,
            tha := s.config.arpRequestHardware.toList, tpa := p.destination }, ?_, ?_, ?_⟩
  · simp [serviceArp, allowed, emit, markArp_eq]
  · refine ⟨p.source, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    · simpa [arpStation] using source
    · rw [target, sourceLength]
    · simp [arpStation]
  · simp [Link.Arp.WellFormed, target, sourceLength]

#print axioms serviceArp_request

/-- `validateArpEntry` sends only RFC 826 requests. A unicast validation
poll (RFC 1122 section 2.3.2.1) for a four-octet address is a well-formed
request the protocol's station may generate for that address
(`Arp.IsRequest`), sent to the hardware address the cache holds for it.
Every other ARP output was already queued. -/
theorem validateArpEntry_request (s : State) (address : Bytes) (valid : s.config.Valid)
    (target : address.length = 4) (dst : Bytes) (p : ArpPacket)
    (sent : Output.arp dst p ∈ (validateArpEntry s address).out) :
    Output.arp dst p ∈ s.out ∨
      (Arp.IsRequest (arpStation s) 0x0800 address p ∧ Link.Arp.WellFormed p ∧
        ∃ e ∈ s.arp, e.spa = address ∧ dst = e.sha) := by
  have lengths : s.config.ipv4.all (fun a => a.length == 4) = true := valid.2.2.2.2.2.1
  unfold validateArpEntry at sent
  split at sent
  · split at sent <;> exact Or.inl sent
  · rename_i attempts entry aging found
    split at sent
    · exact Or.inl sent
    split at sent
    · exact Or.inl sent
    split at sent
    · exact Or.inl sent
    split at sent
    · exact Or.inl sent
    · rename_i source first
      have member : source ∈ s.config.ipv4 := List.mem_of_mem_head? first
      have sourceLength : source.length = 4 := by
        simpa using (List.all_eq_true.mp lengths) source member
      simp only [emit, markArp_eq, List.mem_append, List.mem_singleton, Output.arp.injEq] at sent
      rcases sent with old | ⟨rfl, rfl⟩
      · exact Or.inl old
      · refine Or.inr ⟨⟨source, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩, ?_,
          entry, List.mem_of_find?_eq_some found, ?_, rfl⟩
        · simpa [arpStation] using member
        · rw [target, sourceLength]
        · simp [arpStation]
        · simp [Link.Arp.WellFormed, target, sourceLength]
        · simpa using List.find?_some found
  · exact Or.inl sent

#print axioms validateArpEntry_request

/-- RFC 1122 section 2.3.2.1 "Higher-layer Advice": a delivery failure
reported for `destination` invalidates its cache entry. The packets that
waited for that address (section 2.3.2.2) go back to IP as `unresolved4`,
as `failNeighbor` returns a failed neighbor's queue (RFC 4861 section
7.3.3). The flood-limit history stays, so the next request for the address
still waits its interval. -/
def failArp (s : State) (destination : Bytes) : State :=
  let waiting := s.arpPending.filter (fun q => q.destination == destination)
  let s := { s with
    arp := s.arp.filter (fun e => e.spa != destination)
    arpPending := s.arpPending.filter (fun q => q.destination != destination) }
  waiting.foldl (fun acc q => emit acc (.unresolved4 q)) s

/-- RFC 4862 section 5.5.4 lifetime expiry operates during DAD too;
preferred expiry deprecates assigned addresses but never assigns a tentative one. -/
def expireAddress (s : State) (address : Ip6) : State :=
  match s.addresses.find? (fun a => a.address == address) with
  | none => s
  | some a =>
    if !alive s.now a.validUntil then emit (removeAddress s address) (.invalidated address)
    else if a.status == .preferred && !alive s.now a.preferredUntil then
      emit { s with addresses := s.addresses.map fun x =>
        if x.address == address then { x with status := .deprecated } else x } (.deprecated address)
    else s

/-- RFC 4861 sections 5.3 and 6.3.5 and RFC 1122 section 2.3.2.1 timer
expiration. Prefix expiry does not destroy destination mappings; router
expiry always forces their next-hop determination again. -/
def expireCaches (s : State) : State :=
  let s := s.arp.foldl (fun acc e => validateArpEntry acc e.spa) s
  let s := { s with prefixes := s.prefixes.filter (fun p => alive s.now p.expires) }
  let expired := s.routers.filter fun r => r.expires ≤ s.now
  expired.foldl (fun acc r => removeRouter acc r.address) s

/-- Expired cooldown records leave runtime storage without allowing a
flood after cache deletion (RFC 1122 section 2.3.2.1; RFC 4861 sections
4.2, 7.2.6 and 7.3.3). A later valid RA may increase RetransTimer, so ND
history survives the largest 32-bit wire timer, not just today's timer.
The maximum also preserves a currently larger raw semantic timer. Future
timer preservation is claimed for wire-valid RAs; arbitrary raw semantic
actions remain representable without a wire-validity precondition. -/
def expireHistory (s : State) : State :=
  let horizon := max 4294967295 s.retransTimer
  { s with
    lastArp := Admission.Cooldown.expire s.lastArp s.config.arpRequestInterval s.now
    lastNs := Admission.Cooldown.expire s.lastNs horizon s.now
    lastNa := Admission.Cooldown.expire s.lastNa (1000 * horizon) s.now }

theorem expireHistory_eq (s : State) :
    expireHistory s =
      let horizon := max 4294967295 s.retransTimer
      { s with
        lastArp := s.lastArp.filter (fun entry => s.now < entry.2 + s.config.arpRequestInterval)
        lastNs := s.lastNs.filter (fun entry => s.now < entry.2 + horizon)
        lastNa := s.lastNa.filter (fun entry => s.now < entry.2 + 1000 * horizon) } := rfl

/-- RFC 4861 sections 6.3.2, 6.3.7, 7.2 and 7.3 and RFC 4862 section 5.4
one elapsed millisecond runs every due timer, with no fairness escape hatch. -/
def tick (s : State) (c : Choices) : State :=
  let s := expireCaches (expireHistory { s with now := s.now + 1 })
  let s := s.arpPending.foldl serviceArp s
  if !s.ipv6Enabled then s else
  let s := if s.randomizeAt ≤ s.now then
    { s with reachableTime := reachableSample c s.baseReachableTime, randomizeAt := s.now + 7200000 }
    else s
  let s := s.addresses.foldl (fun acc a => expireAddress acc a.address) s
  let s := s.addresses.foldl (fun acc a => serviceDad acc a.address) s
  let s := s.neighbors.foldl (fun acc n => serviceNeighbor acc n.address) s
  let s := serviceRs s
  let due := s.delayed.filter fun d => d.due ≤ s.now
  let s := { s with delayed := s.delayed.filter (fun d => d.due > s.now) }
  let s := due.foldl (fun acc d =>
    if assigned acc d.packet.source then sendToHop acc d.packet d.packet.destination else acc) s
  s.announcements.foldl (fun acc a => serviceAnnouncement acc a.target) s

/-- RFC 4862 section 5.3 link-local formation from the interface identifier. -/
def linkLocalAddress (s : State) : Ip6 :=
  makeAddress s (Vector.ofFn fun i => if i.val = 0 then 254 else if i.val = 1 then 128 else 0)

/-- RFC 2464 section 5: "The IPv6 link-local address for an Ethernet
interface is formed by appending the Interface Identifier, as defined
above, to the prefix FE80::/64." -/
theorem linkLocalAddress_eq (s : State) :
    linkLocalAddress s = Link.Nd.linkLocalOf s.config.interfaceId := by
  unfold linkLocalAddress makeAddress Link.Nd.linkLocalOf
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  split
  · simp [Fin.getElem_fin]
  · simp

/-- RFC 4861 sections 6.3.2, 6.3.3 and 6.3.7, RFC 4862 sections 5.3 and
5.4 initial values and immediate all-nodes listening. -/
def initial (config : Config) (c : Choices) : State :=
  let s : State := {
    config, curHopLimit := config.defaultHopLimit,
    reachableTime := reachableSample c 30000, rsDue := (c.sample 1 1000).val,
    linkMtu := config.manualMtu.getD 1500,
    out := [.listen allNodes, .join allNodes] }
  installAddress s {
    address := linkLocalAddress s, autoconfigured := true,
    hardwareDerived := config.hardwareDerivedId, prefixLength := 64 } c false

/-- RFC 4861 sections 5 through 8 external events. Address installation
covers manual and DHCP addresses as well as SLAAC; there is no bypass of DAD. -/
inductive Action where
  | tick
  | send4 (packet : Packet4)
  | arp (packet : ArpPacket)
  | send6 (packet : Packet6)
  | nd (ip : IpFields) (message : NdMessage) (authenticated : Bool)
  | install (address : LocalAddress)
  | withdraw (address : Ip6)
  /-- RFC 4861 section 7.3.1 trusted evidence of recent successful delivery
  through this actual first hop, rather than an ACK reinterpreted using a
  destination mapping which might since have changed. -/
  | progress (nextHop : Ip6)
  | linkFailure (neighbor : Ip6)
  | collectNeighbor (neighbor : Ip6)
  | collectDestination (destination : Ip6)
  | arpFailure (destination : Bytes)
  | reinitialize
  | linkAddressChanged (mac : Mac)
  | drain
  deriving DecidableEq, Repr

/-- RFC 4861 section 7.2.6 a genuine link-address change permits zero through
three unsolicited advertisements per assigned address. Independent timestamps
prevent a later link-address change from defeating the announcement rate limit. -/
def linkAddressChanged (s : State) (mac : Mac) (c : Choices) : State :=
  if s.config.mac == mac || mac[0].toNat % 2 != 0 then s else
  let config := { s.config with mac }
  let announcements := (s.addresses.filter (fun a => assigned s a.address)).map fun a =>
    { target := a.address, override := (c.sample (16 * addressNumber a.address + 4) 1).val == 1,
      limit := (c.sample (16 * addressNumber a.address + 5) 3).val,
      due := s.now + (c.sample (16 * addressNumber a.address + 6) 1000).val : Announcement }
  let out := s.out.map fun o => match o with
    | .ipv6 destination packet =>
      .ipv6 destination (currentLinkAddress { s with config } packet)
    | other => other
  { s with config, announcements, out }

/-- RFC 4861 sections 6.3.7 and 7.2.1 reinitialization restarts discovery and
membership. RFC 4862 sections 5.4 and 5.7 retained addresses retain absolute
lifetimes and undergo DAD again before assignment on the reinitialized link. -/
def reinitialize (s : State) (c : Choices) : State :=
  let retained := s.addresses.filter fun a => alive s.now a.validUntil
  let s := s.neighbors.foldl (fun acc n => failNeighbor acc n.address) s
  let s := s.addresses.foldl (fun acc a => emit acc (.invalidated a.address)) s
  let s := { s with
    ipv6Enabled := true, rsSent := 0, rsStopped := false, sawRa := false,
    reportedNoRouters := false, rsDue := s.now + (c.sample 1 1000).val,
    addresses := [], neighbors := [], destinations := [], prefixes := [], routers := [],
    out := s.out.filter (fun o => !o.isNd),
    routerCursor := 0, routerTried := [],
    arp := [], arpPending := [], delayed := [], announcements := [] }
  let s := emit (emit s (.listen allNodes)) (.join allNodes)
  let s := retained.foldl (fun acc a => installAddress acc a c false) s
  installAddress s {
    address := linkLocalAddress s, autoconfigured := true,
    hardwareDerived := s.config.hardwareDerivedId, prefixLength := 64 } c false

/-- RFC 4861 sections 5 through 8 and RFC 4862 section 5 total runnable
transition function. Drain removes exactly the oldest output. -/
def rawEffects (s : State) (a : Action) (c : Choices) : Option Output × State :=
  match a with
  | .tick => (none, tick s c)
  | .send4 p => (none, send4 s p)
  | .arp p => (none, receiveArp s p)
  | .send6 p => (none, send6 s p)
  | .nd ip m authenticated => (none, receiveNd s ip m authenticated c)
  | .install address => (none, if s.ipv6Enabled then
      installAddress s { address with hardwareDerived := false, autoconfigured := false } c false else s)
  | .withdraw address => (none, if s.addresses.any (fun a => a.address == address) then
      emit (removeAddress s address) (.invalidated address) else s)
  | .progress destination => (none, if s.ipv6Enabled then confirm s destination else s)
  | .linkFailure address => (none, failNeighbor s address)
  | .collectNeighbor address => (none, collectNeighbor s address)
  | .collectDestination address => (none, collectDestination s address)
  | .arpFailure destination => (none, failArp s destination)
  | .reinitialize => (none, reinitialize s c)
  | .linkAddressChanged mac => (none, linkAddressChanged s mac c)
  | .drain => match s.out with
    | [] => (none, s)
    | output :: rest => (some output, { s with out := rest })

/-- Collect only when the complete action would otherwise exceed the work
budget. A finite table scan stops at the first sufficient collection;
mandatory action effects are then recomputed together from that state. -/
def collectFor : Nat → State → Action → Choices → State
  | 0, s, _, _ => s
  | fuel + 1, s, a, c =>
    let next := (rawEffects s a c).2
    if workReserve next ≤ next.config.workCapacity
    then s else collectFor fuel (collectOne s) a c

/-- Optional RFC cache collection is internal to admission. Timers and
draining keep their reserved transitions; incoming frames and sends can
reclaim idle cache storage before refusing the complete action. -/
def effects (s : State) (a : Action) (c : Choices) : Option Output × State :=
  match a with
  | .arp _ | .nd .. | .send4 _ | .send6 _ =>
    rawEffects (collectFor (s.neighbors.length + s.arp.length + s.destinations.length) s a c) a c
  | _ => rawEffects s a c

/-- Exact output admission for the current action API. This observes the
complete action; the item-independent Source/Room migration is separate. -/
def roomOut (s : State) (a : Action) (c : Choices) : Prop :=
  (effects s a c).2.out.length ≤ (effects s a c).2.config.outputCapacity

/-- Exact runtime storage admission after permitted cache collection. -/
def roomRows (s : State) (a : Action) (c : Choices) : Prop :=
  workReserve (effects s a c).2 ≤ (effects s a c).2.config.workCapacity

/-- Whether the raw action introduces a cache key. Updating a known key
does not need a new row, even if the same action retires another key. -/
def needsRow (s : State) (a : Action) (c : Choices) : Bool :=
  let next := (rawEffects s a c).2
  next.arp.any (fun e => !(s.arp.any fun old => old.spa == e.spa)) ||
    next.neighbors.any (fun n => !(s.neighbors.any fun old => old.address == n.address)) ||
    next.destinations.any (fun d => !(s.destinations.any fun old => old.address == d.address))

theorem collectFor_eq (fuel : Nat) (s : State) (a : Action) (c : Choices)
    (fits : workReserve (rawEffects s a c).2 ≤ (rawEffects s a c).2.config.workCapacity) :
    collectFor fuel s a c = s := by
  cases fuel <;> simp only [collectFor, ite_eq_left fits]

theorem effects_eq_raw (s : State) (a : Action) (c : Choices)
    (fits : workReserve (rawEffects s a c).2 ≤ (rawEffects s a c).2.config.workCapacity) :
    effects s a c = rawEffects s a c := by
  cases a <;> simp only [effects, collectFor_eq _ _ _ _ fits]

/-- Trusted runtime requests can be refused to the caller. Frames and clock
events instead remain unconsumed at admission (RFC 826 Packet Reception;
RFC 4861 sections 7.2.2 and 7.2.4). This is not a peer-visible error packet. -/
def Action.trusted : Action → Bool
  | .arp _ | .nd _ _ _ | .tick => false
  | _ => true

/-- All mandatory effects are admitted together; none are truncated or
silently discarded after consuming an input. Output draining is always
available. The runtime budget is configurable with no fixed upper bound;
trusted configuration lists are outside it. A wire ND message has at
most 8191 options by RFC 8200 section 3 and RFC 4861 section 4.6, and each
option can require at most four address events. The configured output
reserve covers that burst in addition to admitted live timer work.
Arbitrary semantic actions remain representable: an oversized attempt
waits unconsumed instead of claiming to be a valid received frame. -/
def step (s : State) (a : Action) (c : Choices) : Option Output × State :=
  let next := effects s a c
  match a with
  | .drain => next
  | _ =>
    if workReserve next.2 ≤ next.2.config.workCapacity ∧
        next.2.out.length ≤ next.2.config.outputCapacity then next
    else (some (if a.trusted then .busy else
      if next.2.out.length ≤ next.2.config.outputCapacity then .full else .blocked), s)

/-- RFC 4861 host behavior is exactly the computed result for the premise.
Bounded choices select permitted timing, repeated link-address options,
router retention and optional announcements; admitted mandatory effects remain
fixed. Busy, blocked and full observations leave the attempt unconsumed. -/
def Transition (s : State) (a : Action) (output : Option Output) (s' : State) : Prop :=
  ∃ c : Choices, step s a c = (output, s')

/-- RFC 1122 section 2.3.2.1 and RFC 4861 sections 6.3 and 7.2.2 valid
initial states enforce positive timers and queue sizes; conformance runs start
here, rather than from arbitrary records with disabled requirements. -/
def Initial (s : State) : Prop :=
  ∃ config c, config.Valid ∧ config.IdentifierDerived ∧ s = initial config c

/-- RFC 4861 sections 5 through 8 finite executions over attempted actions.
A blocked, full or busy observation leaves its action with the caller; it is not
a consumed packet, clock event or trusted request. -/
abbrev Run : State → List Action → List (Option Output) → State → Prop :=
  Admission.Run Transition

/-! ## Standard examples and rejected runs -/

namespace Examples

def choices : Choices := ⟨fun _ _ => ⟨0, by omega⟩⟩

/-- The identifier is RFC 2464 section 4's, derived from the station's
address 02-00-00-00-00-01: the U/L bit complemented, FFFE in the middle. -/
def config : Config := {
  mac := Link.Examples.xMac, ipv4 := [Link.Examples.xIp],
  interfaceId := Link.Nd.interfaceIdentifier Link.Examples.xMac }

example : config.interfaceId = #v[0, 0, 0, 0xFF, 0xFE, 0, 0, 1] := by decide

example : config.Valid := by
  simp [Config.Valid, config, Link.Examples.xMac, Link.Examples.xIp]

theorem config_identifier : config.IdentifierDerived := fun _ => rfl

/-- RFC 2464 section 4: a configuration that claims a hardware-derived
identifier with any other value is not one a conformance run starts from;
the same identifier is accepted when it is not claimed to be derived. -/
example : ¬ ({ config with interfaceId := #v[0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE] }
    : Config).IdentifierDerived := by decide
example : ({ config with interfaceId := #v[0x36, 0x56, 0x78, 0xFF, 0xFE, 0x9A, 0xBC, 0xDE],
                         hardwareDerivedId := false } : Config).IdentifierDerived := by decide

def start : State := initial config choices

example : Initial start := ⟨config, choices, by
  simp [Config.Valid, config, Link.Examples.xMac, Link.Examples.xIp], config_identifier, rfl⟩

example : linkLocalAddress start =
    #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xFF, 0xFE, 0, 0, 1] := by decide

/-- RFC 894 and RFC 2464 section 2: a 1500-octet IPv4 datagram is taken and
a 1501-octet one refused; an MTU option of 1280 lowers the IPv6 limit. -/
example (bytes : Bytes) (large : bytes.length = 1501) :
    send4 start ⟨Link.Examples.xIp, Link.Examples.yIp, bytes⟩ =
      emit start (.packetTooLarge false 1501 1500) := by
  have refused := send4_oversize start ⟨Link.Examples.xIp, Link.Examples.yIp, bytes⟩
    (by show ipv4Mtu < bytes.length; rw [large]; decide)
  rw [refused]
  show emit start (.packetTooLarge false bytes.length ipv4Mtu) = _
  rw [large]
  rfl
example (bytes : Bytes) (fits : bytes.length ≤ 1500) :
    send4 start ⟨[0, 0, 0, 0], [255, 255, 255, 255], bytes⟩ =
      emit start (.ipv4 (List.replicate 6 255) ⟨[0, 0, 0, 0], [255, 255, 255, 255], bytes⟩) :=
  send4_initializing_broadcast start bytes fits
example : (raOption start (.mtu 1280) false false choices).linkMtu = 1280 := by decide

/-- RFC 826's An Example, with RFC 1122 section 2.3.2.2 retaining the
unresolved data packet instead of discarding it. -/
def data4 : Packet4 := ⟨Link.Examples.xIp, Link.Examples.yIp, [0x45, 0, 0, 20]⟩
def request : ArpPacket := ⟨1, 0x0800, 1, config.mac.toList,
  Link.Examples.xIp, List.replicate 6 0, Link.Examples.yIp⟩
def reply : ArpPacket := ⟨1, 0x0800, 2, Link.Examples.yMac.toList,
  Link.Examples.yIp, config.mac.toList, Link.Examples.xIp⟩
def requested : State := { start with
  arpPending := [data4], lastArp := [(Link.Examples.yIp, 0)],
  out := start.out ++ [.arp (List.replicate 6 255) request] }
def resolved : State := { requested with
  arp := [⟨Link.Examples.yIp, Link.Examples.yMac.toList, 60000, 0⟩],
  arpPending := [], out := requested.out ++ [.ipv4 Link.Examples.yMac.toList data4] }

example : send4 start data4 = requested := by decide
example : receiveArp requested reply = resolved := by decide
example : send4 resolved data4 =
    { resolved with out := resolved.out ++ [.ipv4 Link.Examples.yMac.toList data4] } := by decide

/-- One named execution starts from a valid initial state, requests a
translation, learns the reply and releases the saved data packet. -/
example : Run start [.send4 data4, .arp reply] [none, none] resolved := by
  apply Admission.Run.cons (s' := requested)
  · exact ⟨choices, by decide⟩
  · apply Admission.Run.cons (s' := resolved)
    · exact ⟨choices, by decide⟩
    · exact Admission.Run.nil resolved

/-- The same inputs cannot end in the unresolved state; ARP has no
nondeterministic choice permitting the receiver to forget the reply. -/
example : ¬ Run start [.send4 data4, .arp reply] [none, none] requested := by
  intro run
  cases run with
  | cons first rest =>
    obtain ⟨c, first⟩ := first
    have h : step start (.send4 data4) c = (none, requested) := by
      change step start (.send4 data4) choices = (none, requested)
      decide
    have same := (h.symm.trans first)
    cases Prod.mk.inj same with
    | intro _ stateEq =>
      subst stateEq
      cases rest with
      | cons second last =>
        obtain ⟨c, second⟩ := second
        have h : step requested (.arp reply) c = (none, resolved) := by
          change step requested (.arp reply) choices = (none, resolved)
          decide
        have same := h.symm.trans second
        cases Prod.mk.inj same with
        | intro _ stateEq =>
          subst stateEq
          cases last

/-- RFC 1122 section 2.3.2.1 throttle history survives cache invalidation. -/
example : serviceArp requested data4 = requested := by decide
/-- RFC 1122 section 2.3.2.1: failure advice returns the waiting packet to IP
and keeps the flood-limit history. -/
example : (failArp requested data4.destination).arpPending = [] ∧
    (failArp requested data4.destination).out = requested.out ++ [.unresolved4 data4] ∧
    (failArp requested data4.destination).lastArp = requested.lastArp := by decide
example : arpAllowed { requested with now := 999, arp := [] } Link.Examples.yIp = false ∧
    arpAllowed { requested with now := 1000, arp := [] } Link.Examples.yIp = true := by decide
example : receiveArp requested { reply with hrd := 2 } = requested := by decide
/-- RFC 826 Packet Reception: a station with no IPv4 address does not speak
the protocol in ar$pro, so it discards a packet from a sender it knows. -/
example : receiveArp { resolved with config := { resolved.config with ipv4 := [] } } reply =
    { resolved with config := { resolved.config with ipv4 := [] } } := by decide

/-! RFC 826's An Example on the station model (`Arp`): X resolves Y, Y
learns X and replies, X learns Y. -/
section
open Link.Examples (xMac yMac xIp yIp arpRequest arpReply)

def xStation : Arp.Station := ⟨1, xMac.toList, [(0x0800, xIp)]⟩
def yStation : Arp.Station := ⟨1, yMac.toList, [(0x0800, yIp)]⟩

example : Arp.Resolves xStation [] 0x0800 yIp (.inr arpRequest) := by
  refine ⟨by decide, ⟨xIp, by decide⟩, ?_⟩
  unfold Link.Arp.WellFormed
  decide

example : Arp.receive yStation ⟨true, true⟩ [] arpRequest =
    ([⟨0x0800, xIp, xMac.toList⟩], some ⟨xMac.toList, arpReply⟩) := by decide

example : Arp.receive xStation ⟨true, true⟩ [] arpReply =
    ([⟨0x0800, yIp, yMac.toList⟩], none) := by decide

example : Arp.Resolves xStation [⟨0x0800, yIp, yMac.toList⟩]
    0x0800 yIp (.inl yMac.toList) := by
  exact ⟨⟨0x0800, yIp, yMac.toList⟩, by decide, rfl, rfl, rfl⟩

example : Arp.Resolves yStation [⟨0x0800, xIp, xMac.toList⟩]
    0x0800 xIp (.inl xMac.toList) := by
  exact ⟨⟨0x0800, xIp, xMac.toList⟩, by decide, rfl, rfl, rfl⟩

/-- RFC 826 Packet Reception merges an existing sender before checking opcode. -/
example : Arp.receive yStation ⟨true, true⟩ [⟨0x0800, xIp, yMac.toList⟩]
    { arpRequest with op := 99, tpa := [192, 0, 2, 3] } =
    ([⟨0x0800, xIp, xMac.toList⟩], none) := by decide


example : Arp.receive yStation ⟨true, true⟩ []
    { arpRequest with pro := 0x86DD } = ([], none) := by decide
example : Arp.receive yStation ⟨true, true⟩ []
    { arpRequest with sha := [2] } = ([], none) := by decide

end

/-- RFC 4861 Appendix C's concrete NUD cases: INCOMPLETE becomes REACHABLE
on a solicited advertisement, and REACHABLE ages to STALE. -/
def peer : Ip6 := #v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
def localAddress : Ip6 := linkLocalAddress start
def incomplete : State := { start with
  neighbors := [{ address := peer, source := localAddress }] }
def advertisement : NdMessage := {
  body := .na false true true peer,
  options := [.targetLinkAddr Link.Examples.yMac.toList] }
def reachable : State := { incomplete with neighbors := [{
  address := peer, source := localAddress, mac := some Link.Examples.yMac,
  nud := .reachable, due := incomplete.reachableTime }] }

example : receiveNa incomplete advertisement false true true peer choices = reachable := by decide
example : (neighbor (serviceNeighbor { reachable with now := reachable.reachableTime } peer)
    peer).map (·.nud) = some .stale := by decide
example : (neighbor (receiveNa reachable { advertisement with body := .na false false true peer }
    false false true peer choices) peer).map (·.nud) = some .reachable := by decide
example : (neighbor (receiveNa reachable
    { advertisement with options := [.targetLinkAddr config.mac.toList] }
    false true false peer choices) peer).map (·.nud) = some .stale := by decide
example : (neighbor (confirm incomplete peer) peer).map (·.nud) = some .incomplete := by decide

/-- RFC 4861 Appendix C: sending through STALE enters DELAY, and expiry
enters PROBE and sends the first unicast solicitation. Section 7.2.2
reports every packet when three multicast attempts have failed. -/
def data6 : Packet6 := ⟨localAddress, peer, .data [1, 2, 3], none⟩
def stale : State := { reachable with
  neighbors := [{
    address := peer, source := localAddress, mac := some Link.Examples.yMac, nud := .stale }],
  addresses := [{ address := localAddress, status := .preferred, joined := true }] }

/-- RFC 4861 section 7.2.5 allows a solicited NA without TLLA to confirm
an existing resolved neighbor while preserving its cached link address. -/
example : (neighbor (receiveNa { stale with now := 1000 }
    { advertisement with options := [] } false true false peer choices) peer).map
    (fun n => (n.nud, n.mac, n.due, n.confirmedAt)) =
    some (.reachable, some Link.Examples.yMac, 1000 + stale.reachableTime, 1000) := by decide

/-- RFC 4861 Appendix D preserves either value of an existing IsRouter
flag for an on-link Redirect, including when a changed TLLA is supplied. -/
def redirectIp : IpFields :=
  ⟨#v[0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
   localAddress, 255, [], 0, none⟩
def beforeRedirect (isRouter : Bool) : State := { stale with
  neighbors := stale.neighbors.map (fun n => { n with isRouter }),
  destinations := [{ address := peer, nextHop := redirectIp.src, lastUsed := 0 }] }

example : ∀ isRouter : Bool,
    let s := receiveRedirect (beforeRedirect isRouter) redirectIp
      ⟨.redirect peer peer, []⟩ peer peer choices
    s.neighbors = (beforeRedirect isRouter).neighbors ∧
    s.destinations = [{ address := peer, nextHop := peer, lastUsed := s.now }] := by decide

example : ∀ isRouter : Bool,
    let s := receiveRedirect (beforeRedirect isRouter) redirectIp
      ⟨.redirect peer peer, [.targetLinkAddr config.mac.toList]⟩ peer peer choices
    (neighbor s peer).map (fun n => (n.isRouter, n.mac, n.nud)) =
      some (isRouter, some config.mac, .stale) ∧
    s.destinations = [{ address := peer, nextHop := peer, lastUsed := s.now }] := by decide

/-- RFC 4862 section 5.5.4: once its valid lifetime ends, an address is no
longer a unicast destination, so a Redirect sent to it changes nothing; a
deprecated address still receives it. -/
def expiring : State := { beforeRedirect false with
  now := 5
  addresses := [{ address := localAddress, status := .preferred, joined := true
                  validUntil := some 5 }] }
def invalidated : State := expireAddress expiring localAddress
def deprecatedLocal : State := { beforeRedirect false with
  addresses := [{ address := localAddress, status := .deprecated, joined := true }] }

example : invalidated.addresses = [] ∧
    receiveNd invalidated redirectIp ⟨.redirect peer peer, []⟩ false choices = invalidated ∧
    receiveNd expiring redirectIp ⟨.redirect peer peer, []⟩ false choices = expiring := by decide

example : (receiveNd deprecatedLocal redirectIp ⟨.redirect peer peer, []⟩ false choices).destinations =
    [{ address := peer, nextHop := peer, lastUsed := deprecatedLocal.now }] := by decide

def delayed : State := sendToHop stale data6 peer
def failedResolution : State := { incomplete with
  neighbors := [{
    address := peer, source := localAddress, probes := 3,
    queue := [data6, { data6 with content := .data [4] }] }] }

example : (neighbor delayed peer).map (·.nud) = some .delay ∧
    delayed.out = stale.out ++ [.ipv6 Link.Examples.yMac data6] := by decide
example : (neighbor (serviceNeighbor { delayed with now := 5000 } peer) peer).map
    (fun n => (n.nud, n.probes, n.due)) = some (.probe, 1, 6000) := by decide
example : (serviceNeighbor failedResolution peer).neighbors = [] ∧
    (serviceNeighbor failedResolution peer).out = incomplete.out ++
      [.addressUnreachable data6 3,
       .addressUnreachable { data6 with content := .data [4] } 3] := by decide

/-- RFC 4861 section 12's renumbering example shortens an on-link lifetime
from two months to a week, then withdraws it with lifetime zero. Durations
are seconds in the option and absolute milliseconds in the state. -/
def prefixInfo : PrefixInfo := {
  prefixLength := 64, onLink := true, autonomous := false,
  validLifetime := .seconds 60, preferredLifetime := .seconds 30,
  prefixAddr := #v[0x20, 1, 0x0D, 0xB8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }
def oldPrefix : State := { start with
  now := 0, prefixes := [⟨prefixInfo.prefixAddr, 64, some (61 * 86400 * 1000)⟩] }

example : (onLinkPrefix oldPrefix { prefixInfo with validLifetime := .seconds (7 * 86400) }).prefixes =
    [⟨prefixInfo.prefixAddr, 64, some (7 * 86400 * 1000)⟩] := by decide
example : (onLinkPrefix oldPrefix { prefixInfo with validLifetime := .seconds 0 }).prefixes = [] := by decide
example : onLinkPrefix oldPrefix { prefixInfo with onLink := false, validLifetime := .seconds 0 } =
    oldPrefix := by decide

/-- RFC 4862 section 5.5.3's two-hour lifetime protection, including the
authenticated exception, and section 5.4.3's tentative-address rejection. -/
example : updatedValid 0 (some 10000000) (.seconds 0) false = some 7200000 ∧
    updatedValid 0 (some 3600000) (.seconds 0) false = some 3600000 ∧
    updatedValid 0 (some 3600000) (.seconds 0) true = some 0 := by decide
example : assigned start localAddress = false := by decide
example : dadPacket localAddress =
    ⟨unspecified, solicitedNode localAddress, .nd ⟨.ns localAddress, []⟩, none⟩ := by decide

/-- RFC 4862 sections 5.4.3 and 5.4.5: another node's DAD solicitation
for our tentative address removes it and never transmits an NA response. -/
def dadIp : IpFields := ⟨unspecified, solicitedNode localAddress, 255, [], 0, none⟩
def dadCollision : State := receiveNs start dadIp ⟨.ns localAddress, []⟩ localAddress choices

example : dadCollision.addresses = [] ∧
    dadCollision.out = start.out ++
      [.leave (solicitedNode localAddress), .duplicate localAddress, .ipv6Disabled] := by decide

end Examples

/-! ## Interface in Lean

The INTERFACE section at the top, as predicates. The engine API is the
existing transition function:

* Configuration: `Config`, with `Config.Valid`. Randomness: a `Choices`
  source for every call.
* Inputs: `Action`. Outputs: `Output`; a drain returns the oldest one.

Between the Ethernet link and the engine sits an adapter, part of the
engine implementation. It uses the protocol's codec (`Link.Interface`) and
the actual IPv6 routing and security providers (`Link.Nd.Ipv6Layer`).

* Receive: a frame becomes an `Action.arp` or an `Action.nd`. An ARP packet
  is the one the frame carries (`ArpFrame`). An ND message is one the
  protocol lets this host accept from the frame (`NdDelivers`): the
  outcome `Link.Nd.Outcome.accept`, which keeps the fixed part and the used
  options, less those a host must ignore (RFC 4861 section 6.3.4, RFC 2464
  section 2; RFC 4862 section 5.5.3 b)) and any it may ignore (RFC 4861
  section 4.6.2). The receiver
  view comes from the state (`receiverOf`). The authenticated flag is set
  exactly when the security provider opened AH or ESP protection in that
  packet (`Opened`; RFC 4861 section 11.2). RFC 4862 section 5.5.3 lets
  an authenticated advertisement shorten a lifetime. Frames addressed to the station (`Addressed`) that every permitted
  decoder accepts are delivered when they carry ARP or a valid ND message
  whose used options are all usable on Ethernet: none malformed, and each
  link-layer address six octets (`Link.Nd.Receives` then allows no
  discard). Other frames carry data for IP and are not this engine's.
* Send: a drained `Output.arp`, `Output.ipv4` or `Output.ipv6` becomes an
  untagged Ethernet frame from the station's address (`OutputFrame`). An
  ND message is encoded by `Link.Nd.EncodesInEthernet` for the sender view
  of the state (`senderOf`) and the event that caused it
  (`Link.Nd.Cause`). An `Output` does not name that event, so the caller
  of `transmit` supplies it: for a solicited Neighbor Advertisement it
  keeps the Neighbor Solicitation that `receiveNs` answered. The other
  outputs go to IP and MLD (`Output.onWire`). Every output queued for the
  wire has such a frame (`SendsConform`), and the adapter sends each one
  (`Obligations.transmitTotal`).

`Obligations`, at the end, is what an implementation proves. -/

namespace Interface

open Link.Nd (Receiver Sender Cause Ipv6Layer RawOption)

/-- Addresses under Duplicate Address Detection that are still valid
(RFC 4862 sections 5.4 and 5.5.4), as `receiveNs` finds them. -/
def tentative (s : State) (a : Ip6) : Bool :=
  s.addresses.any fun x => x.address == a && x.status == .tentative && alive s.now x.validUntil

/-- The groups the interface listens to: all-nodes (RFC 4861 section 7.2.1)
and the solicited-node group of every address it holds, tentative ones
included (RFC 4862 section 5.4.2). `initial`, `installAddress` and
`removeAddress` request exactly these. -/
def listening (s : State) (g : Ip6) : Bool :=
  g == allNodes || s.addresses.any fun a => solicitedNode a.address == g

/-- A frame addressed to this station: its own address, broadcast, or the
mapped address of a group it listens to (IEEE 802.3 clause 3.2.3; RFC
2464 section 7). -/
def Addressed (s : State) (f : Link.Eth.Frame) : Prop :=
  f.dst = s.config.mac ∨ f.dst = Link.Eth.broadcast
    ∨ ∃ g, listening s g = true ∧ f.dst = multicastMac g

/-- The protocol's receiver view of the state (`Link.Nd.Receiver`): a host
(this instance is always one), the current first hop of `currentHop` (RFC
4861 section 8.1), the assigned addresses as valid, no proxied addresses,
the tentative ones, and the manually configured MTU (RFC 2464 section 2). -/
def receiverOf (s : State) : Receiver where
  role := .host
  firstHop := currentHop s
  valid := assigned s
  proxied := fun _ => false
  tentative := tentative s
  configuredMtu := s.config.manualMtu

/-- The protocol's sender view of the state (`Link.Nd.Sender`): a host,
the assigned addresses, the current MAC address (RFC 2464 section 6), the
link MTU, the tentative addresses as those under Duplicate Address
Detection, no proxied addresses, and advertisements disabled (RFC 4861
section 6.2.4). MaxRtrAdvInterval and MinRtrAdvInterval are the section
6.2.1 defaults, 600 seconds and 0.33 times that; only a Router Advertisement
uses them, and a host sends none. -/
def senderOf (s : State) : Sender where
  role := .host
  assigned := fun a => assigned s a = true
  mac := s.config.mac
  linkMtu := s.linkMtu
  maxRtrAdvInterval := 600
  minRtrAdvInterval := 198
  dadInProgress := fun a => tentative s a = true
  proxied := fun _ => False
  advertisements := .disabled

/-- Every permitted decoder accepts `wire` as `f`, whatever capacity and
size enforcement it uses (IEEE 802.3 clauses 3.2.7 and 4.2.4.2.1). -/
def Accepted (wire : Bytes) (f : Link.Eth.Frame) : Prop :=
  ∀ limit enforce, Link.Eth.decodeFor limit enforce wire = .ok f

/-- `wire` is a frame a permitted decoder reads as `f`, which carries the
ARP packet `p` (RFC 826 Packet format). -/
def ArpFrame (wire : Bytes) (f : Link.Eth.Frame) (p : ArpPacket) : Prop :=
  Link.Eth.Receives wire (.ok f) ∧ Link.Arp.ofFrame f = some (.ok p)

/-- Authentication belongs to the actual Next Header chain, including
protection nested inside ESP (RFC 8200 section 4; RFC 4302 section 3.4;
RFC 4303 section 3.4). A provider's answer for an unrelated suffix cannot
authenticate an advertisement (RFC 4862 section 5.5.3). -/
inductive Opened {layer : Ipv6Layer} {packet icmp : Bytes} {sending : Bool} :
    {first : Bool} → {next : Nat} → {wire headers : Bytes} → {extra : Nat} →
    {route : Option Ip6} →
    Link.Nd.ExtensionChain layer packet icmp sending first next wire headers extra route → Prop where
  | security (chain : Link.Nd.ExtensionChain layer packet icmp sending
      first next wire headers extra route) (securityHeader : next = 50 ∨ next = 51) : Opened chain
  | options (first kind h rest headers extra route kindOk hopFirst size)
      (tail : Link.Nd.ExtensionChain layer packet icmp sending false
        (Link.byteAt h 0) rest headers extra route) (opened : Opened tail) :
      Opened (.options first kind h rest headers extra route kindOk hopFirst size tail)
  | routing (first h rest headers extra route here size destination)
      (tail : Link.Nd.ExtensionChain layer packet icmp sending false
        (Link.byteAt h 0) rest headers extra route) (opened : Opened tail) :
      Opened (.routing first h rest headers extra route here size destination tail)

/-- `wire` carries an IPv6 packet whose ND message, with IP fields `ip`,
the receiver `rx` may accept as `m` (`Link.Nd.ReceivesInEthernet` with
the outcome exposed), marked authenticated exactly when the provider
opened protection in it. -/
def NdDelivers (rx : Receiver) (layer : Ipv6Layer) (wire : Bytes) (ip : IpFields)
    (m : NdMessage) (authenticated : Bool) : Prop :=
  ∃ f data icmp h payload route,
    Link.Eth.Receives wire (.ok f) ∧ f.payload = .typed Link.Eth.etherTypeIPv6 data
    ∧ data.take (40 + Link.be16At data 4) = h ++ payload ∧ h.length = 40
    ∧ Link.byteAt h 0 / 16 = 6 ∧ Link.be16At h 4 = payload.length
    ∧ Link.byteAt h 7 = ip.hopLimit ∧ Link.Nd.ip6At h 8 = ip.src
    ∧ Link.Nd.ip6At h 24 = ip.dst
    ∧ ∃ chain : Link.Nd.ExtensionChain layer (data.take (40 + Link.be16At data 4)) icmp
        false true (Link.byteAt h 6) payload ip.extensionHeaders ip.securityOverhead route,
      payload.length = ip.extensionHeaders.length + ip.securityOverhead + icmp.length
      ∧ ip.checksumDestination = none
      ∧ Link.Nd.Receives rx ip icmp (.accept m.body m.options)
      ∧ (authenticated = true ↔ Opened chain)

/-- What the adapter delivers is an outcome the protocol allows for the
frame. -/
theorem NdDelivers.receivesInEthernet {rx : Receiver} {layer : Ipv6Layer} {wire : Bytes}
    {ip : IpFields} {m : NdMessage} {authenticated : Bool}
    (h : NdDelivers rx layer wire ip m authenticated) :
    Link.Nd.ReceivesInEthernet rx wire (.accept m.body m.options) layer := by
  obtain ⟨f, data, icmp, header, payload, route, he, hp, hb, hl, hv,
    hlen, hhop, hsrc, hdst, chain, hsize, hroute, hr, _⟩ := h
  exact ⟨f, data, he, hp, Or.inl ⟨ip, icmp,
    ⟨header, payload, route, hb, hl, hv, hlen, hhop, hsrc, hdst,
      chain, hsize, hroute⟩, hr⟩⟩

/-- Plain ICMPv6 is unauthenticated regardless of what the provider would
return if called on bytes outside the actual Next Header chain. -/
theorem Opened.next_ne_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool}
    {next : Nat} {wire headers : Bytes} {extra : Nat} {route : Option Ip6}
    {chain : Link.Nd.ExtensionChain layer packet icmp sending first next wire headers extra route}
    (opened : Opened chain) : next ≠ 58 := by
  cases opened with
  | security _ securityHeader => omega
  | options _ _ _ _ _ _ _ kindOk _ _ _ _ => rcases kindOk with h | h <;> omega
  | routing => decide

theorem Opened.not_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool} :
    ¬ Opened (Link.Nd.ExtensionChain.upper (layer := layer) (packet := packet)
      (icmp := icmp) (sending := sending) first) := by
  intro h
  exact h.next_ne_upper rfl

namespace AuthenticationExamples

/-- The former suffix test accepts an unrelated successful provider call
on an unprotected packet. RFC 8200 section 4 follows Next Header instead. -/
def unrelatedProvider : Ipv6Layer where
  openSecurity := fun _ _ _ => some (58, [])

example : ∃ proto suffix result, (proto = 50 ∨ proto = 51) ∧ suffix <:+ ([58] : Bytes)
    ∧ unrelatedProvider.openSecurity [58] proto suffix = some result := by
  exact ⟨50, [], (58, []), Or.inl rfl, List.nil_suffix, rfl⟩

example : ¬ Opened (Link.Nd.ExtensionChain.upper (layer := unrelatedProvider)
    (packet := [58]) (icmp := [58]) (sending := false) true) := Opened.not_upper

/-- AH is accepted only with the actual authenticated header and suffix
(RFC 4302 sections 2.2 and 3.4). -/
def ahHeader : Bytes := [58, 2] ++ List.replicate 14 0

def ahProvider : Ipv6Layer where
  openSecurity := fun _ next wire =>
    if next = 51 ∧ wire = ahHeader then some (58, []) else none

theorem ahTail (packet : Bytes) (first : Bool) :
    Link.Nd.ExtensionChain ahProvider packet [] false first 51 ahHeader
    ahHeader 0 none :=
  .authentication first ahHeader [] [] 0 none (by decide) (by decide) (by decide)
    (by simp) (by rfl) (.upper false)

theorem ahChain : Link.Nd.ExtensionChain ahProvider ahHeader [] false true 51 ahHeader
    ahHeader 0 none := ahTail ahHeader true

example : Opened ahChain := .security ahChain (Or.inr rfl)

/-- A failed verification cannot build the actual AH chain (RFC 4302
section 3.4.4); recognizing the Next Header number alone is insufficient. -/
example {packet icmp wire headers : Bytes} {sending first : Bool} {extra : Nat}
    {route : Option Ip6} :
    ¬ Link.Nd.ExtensionChain ({} : Ipv6Layer) packet icmp sending first 51
      wire headers extra route := by
  intro chain
  cases chain <;> simp_all

/-- ESP may contain another extension before ICMPv6. Authentication follows
the actual opened bytes, including nested protection (RFC 4303 section 3.4). -/
def espWire : Bytes := List.replicate 26 0

def nestedProvider : Ipv6Layer where
  openSecurity := fun _ next wire =>
    if next = 50 ∧ wire = espWire then some (51, ahHeader)
    else if next = 51 ∧ wire = ahHeader then some (58, []) else none

theorem nestedChain : Link.Nd.ExtensionChain nestedProvider espWire [] false true 50
    espWire ahHeader 10 none :=
  .esp true espWire ahHeader ahHeader 51 0 none (by decide) (by decide) (by decide)
    (.authentication false ahHeader [] [] 0 none (by decide) (by decide) (by decide)
      (by simp) (by decide) (.upper false))

example : Opened nestedChain := .security nestedChain (Or.inl rfl)

/-- A Destination Options header before AH must not hide its authentication
(RFC 8200 section 4.1). -/
def optionsHeader : Bytes := [51, 0, 0, 0, 0, 0, 0, 0]

theorem optionsChain : Link.Nd.ExtensionChain ahProvider (optionsHeader ++ ahHeader) []
    false true 60 (optionsHeader ++ ahHeader) (optionsHeader ++ ahHeader) 0 none :=
  .options true 60 optionsHeader ahHeader ahHeader 0 none (Or.inr rfl)
    (by decide) (by decide)
    (ahTail (optionsHeader ++ ahHeader) false)

example : Opened optionsChain :=
  .options true 60 optionsHeader ahHeader ahHeader 0 none (Or.inr rfl)
    (by decide) (by decide) (ahTail (optionsHeader ++ ahHeader) false)
    (.security _ (Or.inr rfl))

/-- Routing headers are traversed as well (RFC 8200 section 4.4). -/
theorem routingChain : Link.Nd.ExtensionChain ahProvider (optionsHeader ++ ahHeader) []
    false true 43 (optionsHeader ++ ahHeader) (optionsHeader ++ ahHeader) 0 none :=
  .routing true optionsHeader ahHeader ahHeader 0 none none (by decide) (by decide)
    (ahTail (optionsHeader ++ ahHeader) false)

example : Opened routingChain :=
  .routing true optionsHeader ahHeader ahHeader 0 none none (by decide) (by decide)
    (ahTail (optionsHeader ++ ahHeader) false) (.security _ (Or.inr rfl))

/-- Authentication changes only the short remaining lifetime branch of
RFC 4862 section 5.5.3 paragraph e. It never bypasses the other branches. -/
example : updatedValid 0 (some 3600000) (.seconds 0) true = some 0 ∧
    updatedValid 0 (some 3600000) (.seconds 0) false = some 3600000 ∧
    updatedValid 0 (some 10000000) (.seconds 0) true = some 7200000 ∧
    updatedValid 0 none (.seconds 0) true = some 7200000 := by decide

end AuthenticationExamples

#print axioms NdDelivers.receivesInEthernet
#print axioms Opened.next_ne_upper
#print axioms AuthenticationExamples.ahChain
#print axioms AuthenticationExamples.nestedChain

/-- The outputs that go on the wire. The rest go to IP and MLD. -/
def Output.onWire : Output → Bool
  | .arp .. | .ipv4 .. | .ipv6 .. => true
  | _ => false

/-- The station's frames. Each is untagged and carries no encapsulation, so
it is a basic frame: at most 1500 octets of client data (IEEE 802.3 clause
3.2.7; `Link.Eth.EncodesFor`). IEEE 802.3 clause 3.2.8 leaves the pad
octets to the sender, and RFC 894 has an IP datagram "padded (with octets of
zero)"; the station pads every frame with zeros (`Link.Eth.ZeroPadded`). -/
def StationFrame (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  r.tag = none ∧ Link.Eth.EncodesFor .basic r wire ∧ Link.Eth.ZeroPadded r wire

/-- The frames the adapter may send for output `o` from state `s`, with the
providers `layer` and, for an ND message, the event `cause` that caused it.
Every frame is a `StationFrame` from the station's address. An ARP
packet is well formed and framed as RFC 826 says (`Link.Arp.EthFrameFor`).
An IPv4 datagram of at most 1500 octets goes in a zero-padded frame of type
0x0800 (RFC 894, `Link.Eth.Ipv4Encodes`) and IPv6 data of at most 1500
octets in one of type 0x86DD (RFC 2464 sections 2, 3 and 7,
`Link.Nd.Ipv6Encodes`), to the output's address. `send4` and `send6` admit
a packet only within the MTU at its send event (`send4_fits`, `send6_fits`).
An ND message is encoded with options that read back as the engine's, from
the packet's source to its destination (`Link.Nd.EncodesInEthernet`). -/
def OutputFrame (s : State) (layer : Ipv6Layer) (cause : Cause) (o : Output)
    (wire : Bytes) : Prop :=
  match o with
  | .arp dst p => ∃ r : Link.Eth.Request, Link.Arp.WellFormed p
      ∧ Link.Arp.EthFrameFor s.config.mac.toList p (some dst) r ∧ StationFrame r wire
  | .ipv4 dst p => ∃ r : Link.Eth.Request, r.src = s.config.mac ∧ r.dst.toList = dst
      ∧ r.body = .typed Link.Eth.etherTypeIPv4 p.bytes
      ∧ Link.Eth.Ipv4Encodes r.dst r.src none p.bytes wire ∧ StationFrame r wire
  | .ipv6 dst p =>
    match p.content with
    | .data bytes => ∃ r : Link.Eth.Request, r.src = s.config.mac ∧ r.dst = dst
        ∧ Link.Nd.Ipv6Encodes Link.Nd.maxEthernetMtu p.destination bytes r wire
        ∧ StationFrame r wire
    | .nd m => ∃ (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Link.Eth.Request),
        opts.map Link.Nd.interpret = m.options ∧ ip.src = p.source ∧ ip.dst = p.destination
        ∧ r.dst = dst ∧ StationFrame r wire
        ∧ Link.Nd.EncodesInEthernet (senderOf s) cause m.body opts ip icmp r wire layer
  | _ => False

/-- A frame carries output `o` from state `s`, for some event that caused
it. -/
def Sendable (layer : Ipv6Layer) (s : State) (o : Output) : Prop :=
  ∃ cause wire, OutputFrame s layer cause o wire

/-- The engine's sends are the protocol's. In every state a run reaches
from a valid start, each output queued for the wire has a frame
`OutputFrame` allows: an ARP packet RFC 826 frames, an IP packet within the
MTU, or a Neighbor Discovery message `Link.Nd.EncodesInEthernet` lets this
host send for the event that caused it, from the state it is sent in (RFC
4861 section 4; RFC 2464 sections 3, 6 and 7). Outputs wait in the queue
while the state changes; `removeAddress`, `reportAssigned`,
`duplicateAddress`, `reinitialize` and `linkAddressChanged` withdraw or
rewrite the queued messages a change would make unsendable. This is the
engine's refinement of the protocol on send, for every reachable state. -/
def SendsConform (layer : Ipv6Layer) : Prop :=
  ∀ (s t : State) (actions : List Action) (outputs : List (Option Output)),
    Initial s → Run s actions outputs t →
    ∀ o ∈ t.out, Output.onWire o = true → Sendable layer t o

/-- An implementation over its own state `σ`. `view` is the spec state it
stands for. Rust: the engine's constructor and `step` over the actions,
and the adapter's `receive` (a frame, as an action) and `transmit` (a
drained output, as a frame). -/
structure Engine (σ : Type) where
  start : Config → Choices → σ
  step : σ → Action → Choices → Option Output × σ
  view : σ → State
  receive : σ → Bytes → Option Action
  transmit : σ → Cause → Output → Option Bytes

/-- The states reached from a start with `config`. -/
inductive Engine.Reachable {σ : Type} (impl : Engine σ) (config : Config) : σ → Prop where
  | start (c : Choices) : Engine.Reachable impl config (impl.start config c)
  | step {st : σ} (a : Action) (c : Choices) : Engine.Reachable impl config st →
      Engine.Reachable impl config (impl.step st a c).2

/-- The implementation's run over actions, each with its choices. -/
def Engine.run {σ : Type} (impl : Engine σ) : σ → List (Action × Choices) → List (Option Output) × σ
  | st, [] => ([], st)
  | st, (a, c) :: rest =>
    let next := impl.step st a c
    let tail := impl.run next.2 rest
    (next.1 :: tail.1, tail.2)

/-- An implementation whose steps compute the spec's `step` from reachable
states runs as the spec's `Run` from every reachable state. -/
theorem run_refines {σ : Type} {impl : Engine σ} {config : Config}
    (hstep : ∀ st a c, impl.Reachable config st →
      ((impl.step st a c).1, impl.view (impl.step st a c).2) = step (impl.view st) a c)
    {st : σ} (hr : impl.Reachable config st) (acts : List (Action × Choices)) :
    Run (impl.view st) (acts.map (·.1)) (impl.run st acts).1 (impl.view (impl.run st acts).2) := by
  induction acts generalizing st with
  | nil => exact .nil _
  | cons ac rest ih =>
    obtain ⟨a, c⟩ := ac
    exact .cons ⟨c, (hstep st a c hr).symm⟩ (ih (.step a c hr))

/-- An implementation that starts in the initial state and computes the
spec's step from reachable states starts in a valid initial state and runs
as the spec's `Run` over every list of actions. With `Obligations` these
are its `start` and `refines` fields. -/
theorem start_run {σ : Type} {impl : Engine σ} {config : Config} (hv : config.Valid)
    (hid : config.IdentifierDerived)
    (hstart : ∀ c, impl.view (impl.start config c) = initial config c)
    (hstep : ∀ st a c, impl.Reachable config st →
      ((impl.step st a c).1, impl.view (impl.step st a c).2) = step (impl.view st) a c)
    (c : Choices) (acts : List (Action × Choices)) :
    Initial (impl.view (impl.start config c))
    ∧ Run (impl.view (impl.start config c)) (acts.map (·.1))
        (impl.run (impl.start config c) acts).1
        (impl.view (impl.run (impl.start config c) acts).2) :=
  ⟨⟨config, c, hv, hid, hstart c⟩, run_refines hstep (.start c) acts⟩

/-! ### Checks

The example host's start state (`Examples.start`): it listens to
all-nodes and to its link-local address's solicited-node group, and that
address is tentative, not yet valid, until Duplicate Address Detection
ends. -/

example : listening Examples.start allNodes = true
    ∧ listening Examples.start (solicitedNode Examples.localAddress) = true := by decide

example : (receiverOf Examples.start).tentative Examples.localAddress = true
    ∧ (receiverOf Examples.start).valid Examples.localAddress = false := by decide

/-! ### Obligations -/

/-- What an implementation proves, with the actual IPv6 providers `layer`. -/
structure Obligations {σ : Type} (layer : Ipv6Layer) (impl : Engine σ) : Prop where
  /-- With a valid configuration it starts in the initial state. -/
  start : ∀ config c, config.Valid → config.IdentifierDerived →
    impl.view (impl.start config c) = initial config c
  /-- At every reachable state each action computes the spec's step, with
  the same choices. Busy, blocked and full are immediate results: the caller
  retains the request or input, and receive decoding alone consumes no frame. -/
  refines : ∀ config st a c, config.Valid → impl.Reachable config st →
    ((impl.step st a c).1, impl.view (impl.step st a c).2) = LinkEngineSpec.step (impl.view st) a c
  /-- A frame is received as an ARP packet it carries, or as an ND message
  the protocol lets this host accept from it. -/
  receiveSound : ∀ config st wire a, impl.Reachable config st → impl.receive st wire = some a →
    (∃ f p, a = .arp p ∧ ArpFrame wire f p)
    ∨ ∃ ip m authenticated, a = .nd ip m authenticated
      ∧ NdDelivers (receiverOf (impl.view st)) layer wire ip m authenticated
  /-- An addressed frame that every decoder accepts and that carries an ARP
  packet is received as that packet. -/
  receiveArp : ∀ config st wire f p, impl.Reachable config st → Accepted wire f →
    Addressed (impl.view st) f → Link.Arp.ofFrame f = some (.ok p) →
    impl.receive st wire = some (.arp p)
  /-- An addressed frame that every decoder accepts and that carries a
  valid ND message whose used options are all usable on Ethernet is
  received as an ND message. -/
  receiveNd : ∀ config st wire f data ip icmp m, impl.Reachable config st → Accepted wire f →
    Addressed (impl.view st) f → f.payload = .typed Link.Eth.etherTypeIPv6 data →
    Link.Nd.Ipv6PacketMatches layer false ip icmp (data.take (40 + Link.be16At data 4)) →
    Link.Nd.Valid (receiverOf (impl.view st)) ip icmp m →
    (Link.Nd.usedOptions m).any Link.Nd.unusableOnEthernet = false →
    ∃ ip' m' authenticated, impl.receive st wire = some (.nd ip' m' authenticated)
  /-- A frame sent for an output is one `OutputFrame` allows. -/
  transmitSound : ∀ config st cause o wire, impl.Reachable config st →
    impl.transmit st cause o = some wire → OutputFrame (impl.view st) layer cause o wire
  /-- An output that some frame carries is sent. -/
  transmitComplete : ∀ config st cause o, impl.Reachable config st →
    (∃ wire, OutputFrame (impl.view st) layer cause o wire) →
    ∃ wire, impl.transmit st cause o = some wire
  /-- Every output queued for the wire is sent: from a valid start, each has
  a causing event for which the adapter gives a frame (`SendsConform`).
  None is skipped. -/
  transmitTotal : ∀ config st o, config.Valid → config.IdentifierDerived →
    impl.Reachable config st → o ∈ (impl.view st).out → Output.onWire o = true →
    ∃ cause wire, impl.transmit st cause o = some wire

end Interface

end LinkEngineSpec
