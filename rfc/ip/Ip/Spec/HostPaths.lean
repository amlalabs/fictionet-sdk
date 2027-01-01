import Ip.Spec.SendPolicy
import Ip.Spec.HostPaths.RfcQuotes1
import Ip.Spec.HostPaths.RfcQuotes2

/-!
# Routing, Path MTU and the transport interface at a host

The rules RFC 1122, RFC 1191 and RFC 8201 give for what an IPv4 host or IPv6
node keeps in order to send:

* its route cache and default gateways, and how it picks a first hop (RFC 1122
  3.3.1.1-3.3.1.6; RFC 4861 5.2 for the IPv6 next hop);
* what changes them: Redirects (RFC 1122 3.2.2.2, 3.3.1.2), advice from other
  layers (RFC 1122 3.3.1.4, 3.4), and not Destination Unreachable codes 0, 1
  and 5 (RFC 1122 3.2.2.1);
* its Path MTU estimates and when they may fall or rise (RFC 1191 3, 6.2, 6.3;
  RFC 8201 1, 3, 4, 5.2, 5.3, 5.4);
* what a transport's SEND puts on the wire (RFC 1122 3.2.1.6, 3.2.1.7, 3.2.1.8,
  3.3.3, 3.4; RFC 1191 3.1), what GET_MAXSIZES reports (RFC 1122 3.3.2, 3.3.3,
  3.4) and the configurable TTL (RFC 1122 3.2.1.7).

Each rule relates the host's state before an event to its state after it. The
state is the conceptual model RFC 1122 3.3.1 and RFC 1191 6.2 describe: route
cache entries, the gateways found to have failed, the gateways with a positive
indication, and per-path PMTU estimates with the times of the last Too Big
message and the last increase. Times are in milliseconds. The state is a model
for stating the rules, not a data structure a host must use.
-/

namespace FictionetSpec.Ip.Host

open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation Ipv4HostMaySend Ipv4Option Ipv4OriginatedOptions frameIpv4Options interpretAll)

/-! ## Paths and the route cache (RFC 1122 3.3.1.2, 3.3.1.3; RFC 1191 6.2; RFC 8201 5.2) -/

/-- A route cache entry: the path and its next-hop gateway (RFC 1122 3.3.1.3
field (4)). An entry that a Redirect made has the gateway the path's own route
had then, in whose place it stands. -/
structure RouteEntry where
  key : PathKey
  gateway : List UInt8
  insteadOf : Option (List UInt8) := none
  deriving DecidableEq

/-- A path's PMTU estimate, with the time a Too Big message was last received
for it and the time the estimate was last raised (`none`: never). RFC 1191 3
times increase attempts from both. The IPv4 floor lock records a report
below the floor, distinct from a report of exactly 552. -/
structure PathEntry where
  key : PathKey
  pmtu : Nat
  tooBigAt : Option Nat
  increasedAt : Option Nat
  floorHeld : Bool
  deriving DecidableEq

/-- What a host keeps for sending: the route cache (RFC 1122 3.3.1.2), the
gateways it has found to have failed (RFC 1122 3.3.1.4), the gateways with a
positive indication that they are functioning (RFC 1122 3.3.1.4), and its Path
MTU estimates (RFC 1191 6.2; RFC 8201 5.2). The default gateways are part of
the configuration (`HostConfig.gateways4`, `HostConfig.gateways6`). -/
structure HostPaths where
  routes : List RouteEntry
  failed : List (List UInt8)
  positive : List (List UInt8)
  paths : List PathEntry

/-- A host that has not sent yet: no route cache entries, no gateway known to
have failed or to work, and no PMTU learned. -/
def HostPaths.Initial (st : HostPaths) : Prop :=
  st.routes = [] ∧ st.failed = [] ∧ st.positive = [] ∧ st.paths = []

/-- The route cache entry for a path. -/
def HostPaths.route (st : HostPaths) (k : PathKey) : Option RouteEntry :=
  st.routes.find? (fun e => decide (e.key = k))

/-- The PMTU record for a path. -/
def HostPaths.pathOf (st : HostPaths) (k : PathKey) : Option PathEntry :=
  st.paths.find? (fun e => decide (e.key = k))

def HostPaths.floorHeld (st : HostPaths) (k : PathKey) : Bool :=
  ((st.pathOf k).map PathEntry.floorHeld).getD false

/-- The key a path's PMTU record is kept under: for IPv6 the local
representation of the path the host chose (`HostConfig.pmtuPath6`, RFC 8201
5.2), for IPv4 the path itself (RFC 1191 6.2). -/
def pmtuKey (cfg : HostConfig) (k : PathKey) : PathKey :=
  if k.ipv6 then cfg.pmtuPath6 k else k

/-- The PMTU record of a path, kept under `pmtuKey`. -/
def HostPaths.pmtuOf (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Option PathEntry :=
  st.pathOf (pmtuKey cfg k)

/-- The MTU of the first-hop link: one interface per family (`HostConfig`). -/
def firstHopMtu (cfg : HostConfig) (ipv6 : Bool) : Nat := if ipv6 then cfg.mtu6 else cfg.mtu4

def discovers (cfg : HostConfig) (ipv6 : Bool) : Bool :=
  if ipv6 then cfg.discover6 else cfg.discover4

/-- The default gateways of a family: RFC 1122 3.3.1.2 for IPv4, the Default
Router List of RFC 4861 5.2 for IPv6. -/
def defaultGateways (cfg : HostConfig) (ipv6 : Bool) : List (List UInt8) :=
  if ipv6 then cfg.gateways6 else cfg.gateways4

/-- The PMTU estimate of a path: the one learned under its key (`pmtuOf`),
else the first-hop MTU (RFC 1191 6.2; RFC 8201 3, 5.2; `Ipv6InitialPmtu`). -/
def HostPaths.estimate (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Nat :=
  match st.pmtuOf cfg k with
  | some e => e.pmtu
  | none => firstHopMtu cfg k.ipv6

/-- EMTU_S for a path: the largest packet that may go on the wire for it.
With Path MTU Discovery it is the PMTU estimate. Without it, an IPv4 host
sends at most the interface MTU (RFC 1122 3.3.3; the SHOULD of 576 octets off
the connected network is `Ipv4OffNetSizeRecommended`), and an IPv6 node at
most 1280 octets (RFC 8201 1). -/
def HostPaths.sendLimit (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Nat :=
  if discovers cfg k.ipv6 then st.estimate cfg k else if k.ipv6 then 1280 else cfg.mtu4

/-- A lower packet-size refusal advertises a transport payload limit after
removing the IP header selected for the refused datagram, including its
options or extension headers (RFC 1122 §3.3.3, RFC 8201 §5.4). -/
def RefusedPayloadLimit (packetLimit headerSize transportLimit : Nat) : Prop :=
  transportLimit = packetLimit - headerSize

/-! ## The first hop (RFC 1122 3.3.1.1-3.3.1.5; RFC 4861 5.2) -/

/-- An IPv4 gateway the host must stop using: it has been found to have failed
and a default gateway not found to have failed is known (RFC 1122 3.3.1.4,
3.3.1.5). For IPv6 the reachability of routers is Neighbor Discovery's (RFC
4861 6.3.6, 7.3), which keeps the Default Router List. -/
def Replaceable (cfg : HostConfig) (st : HostPaths) (ipv6 : Bool) (g : List UInt8) : Prop :=
  ipv6 = false ∧ g ∈ st.failed ∧ ∃ d ∈ cfg.gateways4, d ∉ st.failed

/-- A first hop the link sends a datagram to at its link-layer broadcast
address: an IPv4 limited broadcast, the broadcast
address of the Link-Local prefix (`linkLocalBroadcast4`), or the directed broadcast of
a connected network (RFC 1122 3.3.6). IPv6 has no broadcast. -/
def linkBroadcastHop (cfg : HostConfig) (ipv6 : Bool) (hop : List UInt8) : Bool :=
  !ipv6 && (limited4 hop || linkLocalBroadcast4 hop || cfg.broadcast4 hop)

/-- RFC 1122 3.3.6 for a datagram on path `k` to first hop `hop`: "When a host
sends a datagram to a link-layer broadcast address, the IP destination address
MUST be a legal IP broadcast or IP multicast address". A hop that isn't the
destination is a router, and a broadcast address is no router: Linux takes none
as the gateway of a route (`fib_check_nh_v4_gw`, net/ipv4/fib_semantics.c). So
the link sends the datagram to its broadcast address only where the destination
itself is the hop. -/
def linkBroadcastLegal (cfg : HostConfig) (k : PathKey) (hop : List UInt8) : Bool :=
  !linkBroadcastHop cfg k.ipv6 hop || hop == k.destination

/-- `linkBroadcastLegal` as a proposition. -/
abbrev LinkBroadcastLegal (cfg : HostConfig) (k : PathKey) (hop : List UInt8) : Prop :=
  linkBroadcastLegal cfg k hop = true

/-- The entry stands: the gateway in whose place a Redirect put it is still one
that the path's own route gives. A Redirect counts only from "the current
first-hop gateway for the specified destination" (RFC 1122 3.2.2.2), so it goes
with the route it was taken for: when the program takes that away, and when its
lifetime is over. No RFC speaks of a route with a lifetime. Linux keeps a
Redirect in the next hop of its route, and frees it with that. -/
def RouteEntry.Stands (cfg : HostConfig) (e : RouteEntry) : Prop :=
  ∀ g, e.insteadOf = some g → g ∈ defaultGateways cfg e.key.ipv6

/-- The first hops a host may send a datagram on path `k` to.

* A destination on a connected network (`direct`, RFC 1122 3.3.1.1; RFC 4861
  5.2) is its own first hop, with or without gateways (RFC 1122 3.3.1.1: the IP
  layer "MUST operate correctly ... when there are no gateways").
* Otherwise the gateway of the path's route cache entry (RFC 1122 3.3.1.2), if
  the entry stands (`RouteEntry.Stands`), unless that gateway has failed and a working default is known (RFC 1122
  3.3.1.4, 3.3.1.5).
* Otherwise a default gateway (RFC 1122 3.3.1.2: “MUST pick a gateway from its
  list of "default" gateways”, RFC 1122 3.3.1.2; RFC 4861 5.2: "selects a router from the Default
  Router List"), one that has not failed when a working one is known (RFC 1122
  3.3.1.5). Which one is the host's choice (RFC 1122 3.3.1.5 IMPLEMENTATION:
  round robin or priority order).

With no entry and no default gateway, a destination off the connected networks
has no first hop.

A gateway is a first hop only as RFC 1122 3.3.6 allows (`LinkBroadcastLegal`):
the link sends a datagram for a gateway that is a broadcast address to its
link-layer broadcast address, so a datagram whose destination is no IP
broadcast or multicast address does not go through one. -/
inductive FirstHop (cfg : HostConfig) (st : HostPaths) (k : PathKey) : List UInt8 → Prop where
  | onLink (here : direct cfg k.ipv6 k.source k.destination = true) :
      FirstHop cfg st k k.destination
  | cached (e : RouteEntry) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (found : st.route k = some e) (stands : e.Stands cfg) (usable : ¬ Replaceable cfg st k.ipv6 e.gateway)
      (legal : LinkBroadcastLegal cfg k e.gateway) :
      FirstHop cfg st k e.gateway
  | byDefault (g : List UInt8) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → e.Stands cfg → Replaceable cfg st k.ipv6 e.gateway)
      (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g)
      (legal : LinkBroadcastLegal cfg k g) :
      FirstHop cfg st k g

/-- The route cache after a datagram on path `k` went to first hop `hop`: a
destination off the connected networks has an entry for the path with that
gateway (RFC 1122 3.3.1.2 (a): "It also builds a corresponding Route Cache
entry" (RFC 1122 3.3.1.2); RFC 1122 3.3.1.5: the new default is selected "for the failed route"). Entries
may be replaced (RFC 1122 3.3.1.3 IMPLEMENTATION), so the cache after holds
only entries it held before and this one. An entry that names `hop` already
stays as it is, a Redirect's too. Nothing else changes. -/
def CacheAfterSend (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8)
    (st' : HostPaths) : Prop :=
  st'.failed = st.failed ∧ st'.positive = st.positive ∧ st'.paths = st.paths ∧
  (∀ e ∈ st'.routes, e ∈ st.routes ∨ e = ⟨k, hop, none⟩) ∧
  (direct cfg k.ipv6 k.source k.destination = false → st'.route k = some (((st.route k).filter (decide <| ·.gateway = hop)).getD ⟨k, hop, none⟩))

/-! ## Redirects, advice and Destination Unreachable (RFC 1122 3.2.2.1, 3.2.2.2, 3.3.1.4) -/

/-- The conditions under which RFC 1122 3.2.2.2 does not ask an IPv4 host to
discard a Redirect from `sender` naming gateway `g` for the datagram whose
header it quotes (path `k`): `g` is on a connected (sub-)net of the host (one
interface, so the one the Redirect arrived through), and `sender` is a current
first-hop gateway for the destination. A Redirect naming a gateway the path's
datagrams may not go to under RFC 1122 3.3.6 (`LinkBroadcastLegal`: a
broadcast address, for a destination that is no IP broadcast or multicast) is
not acceptable: the host could not use the gateway it names. Nor is one
naming an address in 0.0.0.0/8, which is only ever a source (RFC 1122 3.2.1.3
(a), (b)), or a multicast address, which names no one gateway. Nor is one that
corrects no route of this host: one quoting a datagram from an address that is
not the host's own, one naming an address of the host itself, or one naming
its own sender (Linux's `ip_rt_redirect` drops all of these, but reads a quoted
source of 0.0.0.0 as any source of this host and moves the whole destination;
a path here has one source). -/
def RedirectAcceptable4 (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey)
    (g : List UInt8) : Prop :=
  k.ipv6 = false ∧ cfg.onNet4 g = true ∧
    direct cfg false k.source k.destination = false ∧ FirstHop cfg st k sender ∧
    LinkBroadcastLegal cfg k g ∧ (g.headD 0).toNat ≠ 0 ∧ (g.headD 0).toNat / 16 ≠ 14 ∧
    cfg.local4 k.source = true ∧ cfg.local4 g = false ∧ g ≠ sender

/-- `own` is the gateway of the path's own route in whose place a Redirect from
`sender` puts its entry: the sender, or, where the path went to the sender by an
earlier Redirect that stands, the gateway in whose place that one stood. -/
def MarkedFor (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey) (own : List UInt8) : Prop :=
  let earlier := fun g => ∃ e, st.route k = some e ∧ e.Stands cfg ∧ e.gateway = sender ∧ e.insteadOf = some g
  earlier own ∨ ((¬ ∃ g, earlier g) ∧ own = sender)

/-- A Redirect from `sender` processed: the route cache entry of the quoted
datagram's path `k` names the new gateway `g`, created if there was none (RFC
1122 3.3.1.2 (c)); the entry is for the destination host, whether the Redirect
was a Host or a Network Redirect (3.3.1.2). Other entries may be replaced
(3.3.1.3 IMPLEMENTATION). The entry is marked with the gateway in whose place it
stands (`MarkedFor`). The Redirect may count as positive advice about its
sender (3.3.1.4 DISCUSSION). Failures and PMTU estimates do not change. -/
def Redirected (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey) (g : List UInt8)
    (st' : HostPaths) : Prop :=
  (∃ own, MarkedFor cfg st sender k own ∧
    st'.route k = some ⟨k, g, some own⟩ ∧ ∀ e ∈ st'.routes, e ∈ st.routes ∨ e = ⟨k, g, some own⟩) ∧
    st'.failed = st.failed ∧ st'.paths = st.paths ∧
    (st'.positive = st.positive ∨ st'.positive = sender :: st.positive)

/-- The routing state after an IPv4 host receives a Redirect (code 0 to 3,
Host or Network) from `sender`, naming gateway `g`, for the datagram whose
header it quotes (path `k`). An acceptable Redirect "MUST update its routing
information" (RFC 1122 3.2.2.2). Another "SHOULD be silently discarded", and is:
it changes nothing (`RedirectDiscardsUnacceptable`). The message itself is
`Icmp4AllowedAction`'s `.updateRoute` or `.discard`. -/
def RedirectReceived4 (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey)
    (g : List UInt8) (st' : HostPaths) : Prop :=
  (RedirectAcceptable4 cfg st sender k g → Redirected cfg st sender k g st') ∧
  (¬ RedirectAcceptable4 cfg st sender k g → st' = st)

/-- RFC 1122 3.2.2.2, the SHOULD: a Redirect that is not acceptable changes
nothing. -/
def RedirectDiscardsUnacceptable (cfg : HostConfig) (st : HostPaths) (sender : List UInt8)
    (k : PathKey) (g : List UInt8) (st' : HostPaths) : Prop :=
  ¬ RedirectAcceptable4 cfg st sender k g → st' = st

/-- The sense of ADVISE_DELIVPROB (RFC 1122 3.4). -/
inductive Advice where
  | positive
  | negative
  deriving DecidableEq

/-- Advice about IPv4 gateway `g`: negative advice ("gateway dead") marks it
as failed and takes away its positive indication; positive advice ("gateway
OK") marks it as functioning and no longer failed (RFC 1122 3.3.1.4). Advice is
how the host detects a failed gateway, which RFC 1122 3.3.1.4 requires ("MUST
be able to detect") and calls "the preferred approach to dead gateway
detection". -/
def GatewayAdvice (st : HostPaths) (sense : Advice) (g : List UInt8) (st' : HostPaths) : Prop :=
  st'.routes = st.routes ∧ st'.paths = st.paths ∧
  match sense with
  | .negative => st'.failed = g :: st.failed ∧ st'.positive = st.positive.filter (· != g)
  | .positive => st'.failed = st.failed.filter (· != g) ∧ st'.positive = g :: st.positive

/-- ADVISE_DELIVPROB(sense, local, remote, TOS) on path `k` (RFC 1122 3.4): the
advice is about the gateway of the path's route cache entry. For a destination
on a connected network, or a path with no entry, no gateway is concerned and
nothing changes. IPv6 router reachability is Neighbor Discovery's (RFC 4861
7.3), so IPv6 advice changes nothing here either. -/
def AdviceReceived (cfg : HostConfig) (st : HostPaths) (sense : Advice) (k : PathKey)
    (st' : HostPaths) : Prop :=
  match k.ipv6, direct cfg false k.source k.destination, st.route k with
  | false, false, some e => GatewayAdvice st sense e.gateway st'
  | _, _, _ => st' = st

/-- A transmission through next hop `f.nextHop` failed at the link (RFC 1122
3.3.1.4 DISCUSSION): when that hop is an IPv4 gateway (not the destination
itself), it may be taken as negative advice about it. -/
def LinkFailureReceived (st : HostPaths) (f : StackBoundary.LinkFailure) (st' : HostPaths) : Prop :=
  st' = st ∨ (f.ipv6 = false ∧ f.nextHop ≠ f.destination ∧ GatewayAdvice st .negative f.nextHop st')

/-- The link gave up next hop `g`: no address resolution for it succeeded. RFC
1122 3.3.1.4: "The IP layer MUST be able to detect the failure of a "next-hop"
gateway that is listed in its route cache and to choose an alternate gateway".
The host forgets the IPv4 route cache entries through `g`, or takes it as
negative advice about `g`. For IPv6 this is Neighbor Discovery's (RFC 4861
7.3.3). -/
def NextHopUnresolved (st : HostPaths) (g : List UInt8) (st' : HostPaths) : Prop :=
  st' = { st with routes := st.routes.filter (fun e => e.key.ipv6 || decide (e.gateway ≠ g)) } ∨
    (g.length = 4 ∧ GatewayAdvice st .negative g st')

/-- RFC 1122 3.3.1.4: the IP layer may send an Echo Request of its own to
first-hop gateway `g` only while it is sending traffic to `g`
(`sendingTo`) and has no positive indication that `g` is functioning. -/
def GatewayPingAllowed (st : HostPaths) (g : List UInt8) (sendingTo : Bool) : Prop :=
  sendingTo = true ∧ g ∉ st.positive

/-- The routing state after an IPv4 Destination Unreachable with `code`
arrives. Code 4 (fragmentation needed and DF set) is a Datagram Too Big
(`TooBigReceived4`). Every other code leaves the routing state as it is: the
message is reported to the transport (RFC 1122 3.2.2.1; `Icmp4AllowedAction`),
which may give advice (`AdviceReceived`), and codes 0, 1 and 5 are "only a
hint, not proof" and "MUST NOT be used as proof of a dead gateway". The route
cache changes only by sending (RFC 1122 3.3.1.2 (a)), Redirects (3.3.1.2 (c)),
advice and a next hop the link gave up (3.3.1.4). -/
def UnreachableReceived4 (code : Nat) (st st' : HostPaths) : Prop :=
  code ≠ 4 → st' = st

/-! ## Path MTU estimates (RFC 1191 3, 6.2, 6.3; RFC 8201 4, 5.2, 5.3) -/

/-- The time of the last Datagram Too Big received for any IPv4 path to
`destination` (RFC 1191 3 counts "for the given destination"). -/
def HostPaths.lastTooBig4 (st : HostPaths) (destination : List UInt8) : Option Nat :=
  (st.paths.filterMap (fun e =>
    if !e.key.ipv6 && e.key.destination == destination && st.pathOf e.key == some e then
      e.tooBigAt
    else none)).max?

/-- Whether path `k` may try a larger PMTU at time `now`: RFC 1191 3 for IPv4
(`Ipv4PmtuIncreaseAllowed`), RFC 8201 4 for IPv6 (`Ipv6PmtuIncreaseAllowed`).
A raised estimate is a successful increase; a probe that is answered by a Too
Big restarts the five-minute wait. -/
def IncreaseAllowed (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey) : Prop :=
  if k.ipv6 then Ipv6PmtuIncreaseAllowed now ((st.pmtuOf cfg k).bind PathEntry.tooBigAt)
  else Ipv4PmtuIncreaseAllowed now (st.lastTooBig4 k.destination)
    ((st.pathOf k).bind PathEntry.increasedAt)

/-- The state after path `e.key`'s record becomes `e`: every other path, the
route cache, the failures and the positive indications are as before. -/
def PathUpdated (st : HostPaths) (e : PathEntry) (st' : HostPaths) : Prop :=
  st'.pathOf e.key = some e ∧ (∀ k, k ≠ e.key → st'.pathOf k = st.pathOf k) ∧
    st'.routes = st.routes ∧ st'.failed = st.failed ∧ st'.positive = st.positive

/-- The state after an IPv4 host with Path MTU Discovery receives, at `now`, a
Datagram Too Big (Destination Unreachable code 4) with Next-Hop MTU
`reported`, quoting a datagram of path `k` with Total Length `quotedTotal` and
header length `quotedHeader` octets. A zero Next-Hop MTU selects the host's
search before applying the floor. The record carries the lock for this path
and the time of the error for the five-minute rule. A host without discovery
keeps its state. -/
def TooBigReceived4 (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (reported quotedTotal quotedHeader : Nat) (st' : HostPaths) : Prop :=
  if k.ipv6 = false ∧ cfg.discover4 = true then
    ∃ after held, Ipv4PmtuAfterTooBig (st.estimate cfg k)
      (ipv4MtuHint cfg (st.estimate cfg k) reported quotedTotal quotedHeader)
      after (st.floorHeld k) held ∧
      (reported = 0 → after = min (st.estimate cfg k)
        (max 552 (cfg.oldMtu (st.estimate cfg k) quotedTotal quotedHeader))) ∧
      PathUpdated st ⟨k, after, some now, (st.pathOf k).bind PathEntry.increasedAt, held⟩ st'
  else st' = st

/-- The state after an IPv6 node with Path MTU Discovery receives, at `now`, a
Packet Too Big reporting MTU `reported` about a packet of path `k`. A report
below 1280 octets is discarded (RFC 8201 4). Otherwise the path's estimate
becomes one `Ipv6PmtuAfterTooBig` allows (reduced, never raised, never below
1280) and the time is recorded. A message whose quote matches no packet this
node sent (`sentByThisNode = false`) may be discarded, as the SHOULD to
validate allows. A node without discovery keeps its state. -/
def TooBigReceived6 (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (reported : Nat) (sentByThisNode : Bool) (st' : HostPaths) : Prop :=
  if k.ipv6 = true ∧ cfg.discover6 = true ∧ 1280 ≤ reported then
    (sentByThisNode = false ∧ st' = st) ∨
      ∃ after, Ipv6PmtuAfterTooBig (st.estimate cfg k) reported after ∧
        PathUpdated st ⟨pmtuKey cfg k, after, some now,
          (st.pmtuOf cfg k).bind PathEntry.increasedAt, false⟩ st'
  else st' = st

/-- The state after path `k`'s estimate is raised to `pmtu` at `now` (aging,
RFC 1191 6.3, RFC 8201 5.3, or a successful probe): only with discovery, only
when `IncreaseAllowed` (RFC 1191 3; RFC 8201 4), and never past the first-hop
MTU. The time is recorded for the one-minute rule. -/
def PmtuRaised (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey) (pmtu : Nat)
    (st' : HostPaths) : Prop :=
  discovers cfg k.ipv6 = true ∧ IncreaseAllowed cfg st now k ∧ st.estimate cfg k < pmtu ∧
    pmtu ≤ firstHopMtu cfg k.ipv6 ∧
    PathUpdated st ⟨pmtuKey cfg k, pmtu, (st.pmtuOf cfg k).bind PathEntry.tooBigAt, some now, false⟩ st'

/-- The state after path `k`'s record is dropped at `now` (RFC 1191 6.3). Its
estimate returns to the first-hop MTU, an increase, so only when
`IncreaseAllowed`. -/
def PathForgotten (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (st' : HostPaths) : Prop :=
  IncreaseAllowed cfg st now k ∧ st'.pmtuOf cfg k = none ∧
    (∀ k', k' ≠ pmtuKey cfg k → st'.pathOf k' = st.pathOf k') ∧
    st'.routes = st.routes ∧ st'.failed = st.failed ∧ st'.positive = st.positive

/-! ## SEND, GET_MAXSIZES and the default TTL (RFC 1122 3.2.1.6-3.2.1.8, 3.3.2, 3.3.3, 3.4) -/

/-- The path of a SEND request. -/
def sendKey (req : Send) : PathKey := ⟨req.ipv6, req.source, req.destination, req.tos⟩

/-- The IPv4 options a transport supplies, as octets of an options area, read
with the protocol spec's framing and sender rules; `none` when they do not
frame or break a sender rule, or when the octets behind End of Option List
are not zero (RFC 791 3.1: "The padding is zero"). -/
def requestOptions4 (o : List UInt8) : Option (List Ipv4Option) :=
  let f := frameIpv4Options 20 o
  match f.error, interpretAll f.items true with
  | none, .ok opts => if ∀ o ∈ f.padding, o = 0 then some (opts.map Prod.snd) else none
  | _, _ => none

/-- The IPv4 datagram a host builds for SEND request `req`, before any
fragmentation: the source, destination and protocol asked for, the TOS octet
the transport set (RFC 1122 3.2.1.6), its TTL or else the configured default
(3.2.1.7), its DF bit (RFC 1191 6.1), its options with the originating host's
timestamp step (3.2.1.8; `Ipv4OriginatedOptions`), in as many octets as the
transport supplied, and its data, whole (offset zero, no More Fragments). The datagram encodes (`Ipv4Encodes`) and obeys the
host send rules (`Ipv4HostMaySend`: TTL not zero, an allowed source, no loopback
address leaving the host). Whether the link sends it to its broadcast address
is a matter of its first hop, so RFC 1122 3.3.6 is `FirstHop`'s rule
(`LinkBroadcastLegal`), not this one's. The Identification is the host's
choice, under `Ipv4IdentificationUnique`. -/
def Ipv4Built (cfg : HostConfig) (clockMs : Nat) (req : Send) (d : Ipv4Datagram)
    (floorHeld : Bool := false) : Prop :=
  req.ipv6 = false ∧ req.source.length = 4 ∧ req.destination.length = 4 ∧
    d.header.src = addr4 req.source ∧ d.header.dst = addr4 req.destination ∧
    d.header.protocol.toNat = req.protocol ∧ d.header.tos.toNat = req.tos ∧
    d.header.ttl.toNat = req.hopLimit.getD cfg.defaultTtl ∧
    d.header.df = req.df4 floorHeld ∧
    d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
    d.payload = req.payload ∧
    (∃ supplied time, requestOptions4 req.options = some supplied ∧
      Ipv4OriginatedOptions (addr4 req.source) clockMs time supplied d.header.options) ∧
    d.header.totalLength.toNat = 20 + req.options.length + req.payload.length ∧
    (∃ b, Ipv4Encodes d b) ∧
    Ipv4HostMaySend (hostAddresses cfg) req.initializing true false d

/-- Datagram `d` built for `req` can go to first hop `hop`, leaving routing
state `st'`: it is `Ipv4Built`, `hop` is a `FirstHop` of its path and the route
cache records it (`CacheAfterSend`), and with Path MTU Discovery it is at most
576 octets unless the receiver allows more (`Send.receiverLimit`; RFC 1191
3.1). -/
def Ipv4Sendable (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send)
    (hop : List UInt8) (d : Ipv4Datagram) (st' : HostPaths)
    (floorHeld : Bool := st.floorHeld (sendKey req)) : Prop :=
  Ipv4Built cfg clockMs req d (floorHeld := floorHeld) ∧
    FirstHop cfg st (sendKey req) hop ∧
    CacheAfterSend cfg st (sendKey req) hop st' ∧
    (cfg.discover4 = true → d.header.totalLength.toNat ≤ req.receiverLimit.getD 576)

/-- The result of SEND: datagrams on the wire to a first hop, a refusal, or a
local network error: the host could not hand the datagram to the link (RFC 791
3.3, "Error = error in arguments or local network error"). -/
inductive Ipv4SendResult where
  | sent (hop : List UInt8) (wire : List Ipv4Datagram)
  | refused
  | localError

/-- An IPv4 host's answer at `now` to SEND request `req`, and its routing
state after.

* Sent whole: the datagram fits EMTU_S for its path (`HostPaths.sendLimit`).
* Sent whole and larger, with DF set: an attempt to detect a PMTU increase,
  only with discovery, within the link MTU and when `IncreaseAllowed` (RFC 1191
  3).
* Fragmented locally (RFC 1122 3.3.3, a MAY): DF clear and every fragment fits
  EMTU_S (`Ipv4Fragmentation`).
* Refused, with nothing changed, only when no datagram for the request could be
  sent whole: the request breaks a send rule, has no first hop, or is larger
  than EMTU_S (with DF set, or at a host that does not fragment). -/
def Ipv4SendAtLimit (cfg : HostConfig) (st : HostPaths) (now clockMs : Nat) (req : Send) (mtu : Nat)
    (floorHeld : Bool := st.floorHeld (sendKey req)) : Ipv4SendResult → HostPaths → Prop
  | .sent hop wire, st' => ∃ d, Ipv4Sendable cfg st clockMs req hop d st' floorHeld ∧
      ((d.header.totalLength.toNat ≤ mtu ∧ wire = [d]) ∨
       (cfg.discover4 = true ∧ d.header.df = true ∧
         mtu < d.header.totalLength.toNat ∧
         d.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg st now (sendKey req) ∧
         wire = [d]) ∨
       (mtu < d.header.totalLength.toNat ∧
         Ipv4Fragmentation (mtu) d wire))
  | .refused, st' => st' = st ∧
      ¬ ∃ hop d st'', Ipv4Sendable cfg st clockMs req hop d st'' floorHeld ∧
        d.header.totalLength.toNat ≤ mtu
  | .localError, st' => st' = st

/-- IPv4 SEND with the path limit supplied by the route and discovery state. -/
def Ipv4Send (cfg : HostConfig) (st : HostPaths) (now clockMs : Nat) (req : Send) :
    Ipv4SendResult → HostPaths → Prop :=
  Ipv4SendAtLimit cfg st now clockMs req (st.sendLimit cfg (sendKey req))

/-- The frames IP hands the link for the result of a SEND: the shared boundary
record `StackBoundary.Frame`, one for each datagram on the wire and in its
order, each to the chosen first hop, with the datagram's octets, no longer
than the link MTU (RFC 791 3.2), and with `tos` the Type of Service octet of
the datagram's own header, which holds RFC 1122's 5-bit TOS field (RFC 1122
2.4, 3.2.1.6). A refusal hands the link nothing. -/
def HandsLink4 (cfg : HostConfig) : Ipv4SendResult → List StackBoundary.Frame → Prop
  | .sent hop wire, frames => frames.length = wire.length ∧
      ∀ p ∈ wire.zip frames, p.2.nextHop = hop ∧ Ipv4Encodes p.1 p.2.bytes ∧
        p.2.bytes.length ≤ cfg.mtu4 ∧ p.2.tos = p.1.header.tos.toNat
  | .refused, frames => frames = []
  | .localError, frames => frames = []

/-- The result IP hands back to the transport for an IPv4 SEND whose outcome is
`r` (the shared boundary record `StackBoundary.SendResult`): `sent` for datagrams
on the wire, and for a refusal one of its reasons, each true of the request.
* `arguments`: no datagram for the request meets the send rules (`Ipv4Built`).
* `noRoute`: its path has no first hop (`FirstHop`).
* `tooLarge`: a datagram meets the send rules and the path has a first hop, so
  the refusal is the size: larger than EMTU_S, with DF set or at a host that
  does not fragment, or over 576 octets without the receiver's permission
  (`Ipv4Sendable`).
* `localNetwork`: a local network error, nothing handed to the link (RFC 791
  3.3, "Error = error in arguments or local network error"). -/
def SendResultUp4 (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send) :
    Ipv4SendResult → StackBoundary.SendResult → Prop
  | .sent .., u => u = .sent
  | .refused, u =>
    (u = .refused .arguments ∧
      ¬ ∃ d, Ipv4Built cfg clockMs req d (floorHeld := st.floorHeld (sendKey req))) ∨
    (u = .refused .noRoute ∧ ¬ ∃ hop, FirstHop cfg st (sendKey req) hop) ∨
    (u = .refused .tooLarge ∧
      ((∃ d, Ipv4Built cfg clockMs req d (floorHeld := st.floorHeld (sendKey req))) ∨
        (20 + req.options.length + req.payload.length > 65535 ∧ ∃ d, Ipv4Built cfg clockMs { req with payload := [] } d
          (floorHeld := st.floorHeld (sendKey req)))) ∧
      ∃ hop, FirstHop cfg st (sendKey req) hop)
  | .localError, u => u = .refused .localNetwork

/-- An IPv6 packet of `size` octets that a node sends on path `k` at `now`
fits EMTU_S (`HostPaths.sendLimit`: the PMTU estimate, or 1280 without
discovery, RFC 8201 1), or is a probe for a larger PMTU: with discovery, within
the link MTU, unfragmented and when `IncreaseAllowed` (RFC 8201 4, 5.4). -/
def Ipv6PacketSizeAllowed (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (size : Nat) : Prop :=
  size ≤ st.sendLimit cfg k ∨
    (cfg.discover6 = true ∧ size ≤ cfg.mtu6 ∧ IncreaseAllowed cfg st now k)

/-- An IPv6 packet the node sends at `now`, as the frame `f` IP hands the link
(the shared boundary record `StackBoundary.Frame`), leaving routing state `st'`:
`f.bytes` is the packet, `f.nextHop` a first hop of its path (`FirstHop`; RFC
4861 5.2), the route cache records it (`CacheAfterSend`), its size is one the
path allows (`Ipv6PacketSizeAllowed`; RFC 8201 1, 4, 5.4), and `f.tos` is the
Traffic Class of the packet's own header. IPv6 has no TOS field; RFC 1122 2.4's
"5-bit TOS field" carries over as the Traffic Class, "used by the network for
traffic management" (RFC 8200 7). The path is keyed, as `sendKey` keys a SEND,
by the packet's source, destination and Traffic Class. This is the IPv6
counterpart of `HandsLink4`. -/
def HandsLink6 (cfg : HostConfig) (st : HostPaths) (now : Nat) (f : StackBoundary.Frame)
    (st' : HostPaths) : Prop :=
  let k : PathKey := ⟨true, source6 f.bytes, destination6 f.bytes, trafficClass6 f.bytes⟩
  FirstHop cfg st k f.nextHop ∧ CacheAfterSend cfg st k f.nextHop st' ∧
    Ipv6PacketSizeAllowed cfg st now k f.bytes.length ∧ f.bytes.length ≤ cfg.mtu6 ∧
    f.tos = trafficClass6 f.bytes

/-- An IPv6 SEND `req` that asks IP not to fragment (`Send.dontFragment`, the DF
of RFC 1122 3.4's SEND) is sent as packets with no Fragment header, or, when
refused (bad arguments, no route, too large to send whole, or a local network
error, RFC 791 3.3), refused with nothing handed to the link. Only the source
fragments in IPv6 (RFC 8200 4.5), so the request is to IP itself. `frames` are
the frames IP hands the link for it and `u` the result it hands back. -/
def Ipv6DontFragmentHonored (req : Send) (frames : List StackBoundary.Frame)
    (u : StackBoundary.SendResult) : Prop :=
  req.ipv6 = true → req.dontFragment = true →
    (u = .sent ∧ frames ≠ [] ∧ ∀ f ∈ frames,
      FictionetSpec.Ip.chainHasFragment (FictionetSpec.Ip.v6NextHeader f.bytes)
        (FictionetSpec.Ip.v6Payload f.bytes) = false) ∨
    (u = .refused .arguments ∧ frames = []) ∨
    (u = .refused .noRoute ∧ frames = []) ∨
    (u = .refused .tooLarge ∧ frames = []) ∨
    (u = .refused .localNetwork ∧ frames = [])

/-- The solicited-node multicast group `FF02:0:0:0:0:1:FFXX:XXXX` (RFC 4291
2.7.1). -/
def solicitedNode6 (a : List UInt8) : Bool :=
  a.length == 16 && a.take 13 == [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0xff]

/-- The all-routers multicast address `FF02::2` (RFC 4291 2.7.1). -/
def allRouters6 : List UInt8 := [0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x02]

/-- A send that may go from the unspecified source `::` while the host
initializes its address, the datagram itself saying which: an initializing
ICMPv6 datagram with Hop Limit 255 to a solicited-node group (Duplicate
Address Detection's Neighbor Solicitation, RFC 4862 5.4.2) or to the
all-routers group (a Router Solicitation, RFC 4861 6.3.7 and 4.1). The
initialization flag alone is not enough. -/
def Initialization6Send (req : Send) : Bool :=
  req.initializing && req.protocol == 58 && req.hopLimit == some 255 &&
    (solicitedNode6 req.destination || req.destination == allRouters6)

/-- An IPv6 packet a host builds for SEND request `req`, meeting the wire
encoding rules (`Ipv6Encodes`), extension-header fidelity (`slice f.bytes 40
(off - 40) = req.options`, so supplied extension headers are neither dropped
nor forged), and node send address rules (`Ipv6NodeMaySend`, RFC 4291 2.5.2,
2.5.3, 2.7; the unspecified source `::` is allowed only for a send of address
initialization, `Initialization6Send`). -/
def Ipv6Built (cfg : HostConfig) (req : Send) (f : StackBoundary.Frame) : Prop :=
  req.ipv6 = true ∧ req.source.length = 16 ∧ req.destination.length = 16 ∧
  (unspecified6 req.source = true → Initialization6Send req = true) ∧
  ∃ pk off, FictionetSpec.Ip.Ipv6Encodes (protocolConfig6 cfg) pk f.bytes ∧
    FictionetSpec.Ip.Ipv6NodeMaySend (nodeAddresses cfg) true pk.header ∧
    pk.tail = .upper req.protocol off ∧
    slice f.bytes 40 (off - 40) = req.options ∧
    (req.options = [] → pk.exts = [] ∧ off = 40) ∧
    pk.header.src = addr6 req.source ∧ pk.header.dst = addr6 req.destination ∧
    pk.header.trafficClass.toNat = req.tos ∧
    pk.header.hopLimit.toNat = req.hopLimit.getD cfg.defaultHopLimit ∧
    pk.body = req.payload ∧ f.tos = req.tos

/-- RFC 6980 section 5: Neighbor Discovery and SEND messages (types 133-137,
148; `neighborMessage6`) MUST NOT be fragmented when sent. -/
def Ipv6NdNoFragment (req : Send) (frames : List StackBoundary.Frame) : Prop :=
  req.ipv6 = true → neighborMessage6 req = true →
    ∀ f ∈ frames, FictionetSpec.Ip.chainHasFragment (FictionetSpec.Ip.v6NextHeader f.bytes)
      (FictionetSpec.Ip.v6Payload f.bytes) = false

/-- The result IP hands back to the transport for an IPv6 SEND `req` for which
it handed the link `frames` (the shared boundary record
`StackBoundary.SendResult`, one per SEND, RFC 791 3.3): `sent` exactly when a
packet went to the link, and otherwise a refusal whose reason is true of the
request:
* `arguments`: no packet for `req` meets `Ipv6Built` (RFC 4291 / RFC 8200);
* `noRoute`: the path has no first hop (`FirstHop`);
* `tooLarge`: a valid packet and first hop exist, and every built packet exceeds
  `min cfg.mtu6 (st.sendLimit cfg (sendKey req))` (the effective link/path
  limit);
* `localNetwork`: a local network error from the link below. -/
def SendResultUp6 (cfg : HostConfig) (st : HostPaths) (req : Send)
    (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult) : Prop :=
  (frames ≠ [] ∧ u = .sent) ∨
  (frames = [] ∧
    ((u = .refused .arguments ∧ ¬ ∃ f, Ipv6Built cfg req f) ∨
     (u = .refused .noRoute ∧ ¬ ∃ hop, FirstHop cfg st (sendKey req) hop) ∨
     (u = .refused .tooLarge ∧
       (((∃ f, Ipv6Built cfg req f) ∧
         ∀ f, Ipv6Built cfg req f → min cfg.mtu6 (st.sendLimit cfg (sendKey req)) < f.bytes.length) ∨
        (req.payload.length > 65535 ∧ ∃ f, Ipv6Built cfg { req with payload := [] } f)) ∧
       ∃ hop, FirstHop cfg st (sendKey req) hop) ∨
     u = .refused .localNetwork))

/-- GET_MAXSIZES(local, remote, TOS) for IPv4 path `k` answers `mmsR` and
`mmsS`: MMS_R = EMTU_R - 20 (RFC 1122 3.3.2), and MMS_S = EMTU_S - 20 (RFC 1122
3.3.3; with discovery EMTU_S is the PMTU estimate, RFC 1191 6.1) at a host
that does not fragment locally. A host that does (`localFragmentation`) may
report more, up to the largest datagram, 65535 octets. -/
def MaxSizes4 (cfg : HostConfig) (st : HostPaths) (k : PathKey) (localFragmentation : Bool)
    (mmsR mmsS : Nat) : Prop :=
  k.ipv6 = false ∧ mmsR + 20 = cfg.emtu4 ∧
    if localFragmentation then st.sendLimit cfg k ≤ mmsS + 20 ∧ mmsS + 20 ≤ 65535
    else mmsS + 20 = st.sendLimit cfg k

end FictionetSpec.Ip.Host
