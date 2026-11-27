import IpHostRules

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

open FictionetSpec.Ip (Ipv4Datagram Ipv4Encodes Ipv4Fragmentation Ipv4HostMaySend Ipv4Option
  Ipv4OriginatedOptions frameIpv4Options interpretAll)

/-! ## Paths and the route cache (RFC 1122 3.3.1.2, 3.3.1.3; RFC 1191 6.2; RFC 8201 5.2) -/

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  To efficiently route a series of datagrams to the same
  destination, the source host MUST keep a "route cache" of
  mappings to next-hop gateways.

RFC 1122 3.3.1.3:
  (4)  Next-hop gateway IP address
-/
/-- A route cache entry: the path and its next-hop gateway (RFC 1122 3.3.1.3
field (4)). -/
structure RouteEntry where
  key : PathKey
  gateway : List UInt8
  deriving DecidableEq

/- RFC text (verbatim):
RFC 1191 6.3:
  One approach to implementing PMTU aging is to add a timestamp field
  to the routing table entry.  This field is initialized to a
  "reserved" value, indicating that the PMTU has never been changed.
  Whenever the PMTU is decreased in response to a Datagram Too Big
  message, the timestamp is set to the current time.

RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.
-/
/-- A path's PMTU estimate, with the time a Too Big message was last received
for it and the time the estimate was last raised (`none`: never). RFC 1191 3
times increase attempts from both. -/
structure PathEntry where
  key : PathKey
  pmtu : Nat
  tooBigAt : Option Nat
  increasedAt : Option Nat
  deriving DecidableEq

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  The IP layer MUST be able to detect the failure of a "next-
  hop" gateway that is listed in its route cache and to choose
  an alternate gateway (see Section 3.3.1.5).

RFC 1122 3.3.1.4:
  *    Even when it is the only effective way to verify a
       gateway's status, pinging MUST be used only when
       traffic is being sent to the gateway and when there is
       no other positive indication to suggest that the
       gateway is functioning.
-/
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

/- RFC text (verbatim):
RFC 1191 6.3:
  This field is initialized to a
  "reserved" value, indicating that the PMTU has never been changed.
-/
/-- A host that has not sent yet: no route cache entries, no gateway known to
have failed or to work, and no PMTU learned. -/
def HostPaths.Initial (st : HostPaths) : Prop :=
  st.routes = [] ∧ st.failed = [] ∧ st.positive = [] ∧ st.paths = []

/- RFC text (verbatim):
  None: this definition states no RFC rule (lookup of a route cache entry, no RFC rule).
-/
/-- The route cache entry for a path. -/
def HostPaths.route (st : HostPaths) (k : PathKey) : Option RouteEntry :=
  st.routes.find? (fun e => decide (e.key = k))

/- RFC text (verbatim):
  None: this definition states no RFC rule (lookup of a path entry, no RFC rule).
-/
/-- The PMTU record for a path. -/
def HostPaths.pathOf (st : HostPaths) (k : PathKey) : Option PathEntry :=
  st.paths.find? (fun e => decide (e.key = k))

/- RFC text (verbatim):
RFC 8201 5.2:
  Rather, a node must associate a PMTU value with some local
  representation of a path.  It is left to the implementation to select
  the local representation of a path.

RFC 1191 6.2:
  In general, the IP layer should associate each PMTU value that it has
  learned with a specific path.  A path is identified by a source
  address, a destination address and an IP type-of-service.
-/
/-- The key a path's PMTU record is kept under: for IPv6 the local
representation of the path the host chose (`HostConfig.pmtuPath6`, RFC 8201
5.2), for IPv4 the path itself (RFC 1191 6.2). -/
def pmtuKey (cfg : HostConfig) (k : PathKey) : PathKey :=
  if k.ipv6 then cfg.pmtuPath6 k else k

/- RFC text (verbatim):
  None: this definition states no RFC rule (lookup of a path's PMTU record under its key, no RFC rule).
-/
/-- The PMTU record of a path, kept under `pmtuKey`. -/
def HostPaths.pmtuOf (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Option PathEntry :=
  st.pathOf (pmtuKey cfg k)

/-- An IPv4 path keeps its PMTU record under itself. -/
theorem pmtuKey_v4 {cfg : HostConfig} {k : PathKey} (v4 : k.ipv6 = false) : pmtuKey cfg k = k := by
  simp [pmtuKey, v4]

/-- With the default representation every path keeps its record under itself. -/
theorem pmtuKey_self {cfg : HostConfig} (self : cfg.pmtuPath6 = id) (k : PathKey) :
    pmtuKey cfg k = k := by
  unfold pmtuKey; split <;> simp [self]

/-- An IPv6 path keeps its PMTU record under a key of an IPv6 path when the
representation keeps the family. -/
theorem pmtuKey_ipv6 {cfg : HostConfig} (fam : ∀ k, (cfg.pmtuPath6 k).ipv6 = k.ipv6)
    (k : PathKey) : (pmtuKey cfg k).ipv6 = k.ipv6 := by
  unfold pmtuKey; split <;> simp [fam]

/- RFC text (verbatim):
RFC 1191 6.2:
  The PMTU fields in these route
  entries should be initialized to be the MTU of the associated
  first-hop data link, and must never be changed by the PMTU Discovery
  process.

RFC 8201 5.2:
  Initially, the PMTU value for a path is assumed to be the (known) MTU
  of the first-hop link.
-/
/-- The MTU of the first-hop link: one interface per family (`HostConfig`). -/
def firstHopMtu (cfg : HostConfig) (ipv6 : Bool) : Nat := if ipv6 then cfg.mtu6 else cfg.mtu4

/- RFC text (verbatim):
  None: this definition states no RFC rule (whether the family does Path MTU Discovery, a configuration lookup).
-/
def discovers (cfg : HostConfig) (ipv6 : Bool) : Bool :=
  if ipv6 then cfg.discover6 else cfg.discover4

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  When there is no route cache entry for the destination host
  address (and the destination is not on the connected
  network), the IP layer MUST pick a gateway from its list of
  "default" gateways.  The IP layer MUST support multiple
  default gateways.

RFC 4861 5.2:
  Next-hop determination for a given unicast destination operates as
  follows.  The sender performs a longest prefix match against the
  Prefix List to determine whether the packet's destination is on- or
  off-link.  If the destination is on-link, the next-hop address is the
  same as the packet's destination address.  Otherwise, the sender
  selects a router from the Default Router List (following the rules
  described in Section 6.3.6).
-/
/-- The default gateways of a family: RFC 1122 3.3.1.2 for IPv4, the Default
Router List of RFC 4861 5.2 for IPv6. -/
def defaultGateways (cfg : HostConfig) (ipv6 : Bool) : List (List UInt8) :=
  if ipv6 then cfg.gateways6 else cfg.gateways4

/- RFC text (verbatim):
RFC 1191 6.2:
  Until a Datagram Too Big message is received, the
  PMTU associated with the initially-chosen route is presumed to be
  accurate.

RFC 8201 3:
  The basic idea is that a source node initially assumes that
  the PMTU of a path is the (known) MTU of the first hop in the path.
-/
/-- The PMTU estimate of a path: the one learned under its key (`pmtuOf`),
else the first-hop MTU (RFC 1191 6.2; RFC 8201 3, 5.2; `Ipv6InitialPmtu`). -/
def HostPaths.estimate (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Nat :=
  match st.pmtuOf cfg k with
  | some e => e.pmtu
  | none => firstHopMtu cfg k.ipv6

/- RFC text (verbatim):
RFC 1122 3.3.3:
  We designate by EMTU_S ("Effective MTU for sending") the
  maximum IP datagram size that may be sent, for a particular
  combination of IP source and destination addresses and perhaps
  TOS.

RFC 1122 3.3.3:
  If no local fragmentation
  is performed, the value of MMS_S will be:

     MMS_S = EMTU_S - <IP header size>

  and EMTU_S must be less than or equal to the MTU of the
  network interface corresponding to the source address of the
  datagram.

RFC 8201 1:
  Nodes not implementing Path MTU Discovery must use the IPv6 minimum
  link MTU defined in [RFC8200] as the maximum packet size.

RFC 8201 5.4:
  A packetization layer (e.g., TCP) must use the PMTU for the path(s)
  in use by a connection; it should not send segments that would result
  in packets larger than the PMTU, except to probe during PMTU
  Discovery (this probe packet must not be fragmented to the PMTU).
-/
/-- EMTU_S for a path: the largest packet that may go on the wire for it.
With Path MTU Discovery it is the PMTU estimate. Without it, an IPv4 host
sends at most the interface MTU (RFC 1122 3.3.3; the SHOULD of 576 octets off
the connected network is `Ipv4OffNetSizeRecommended`), and an IPv6 node at
most 1280 octets (RFC 8201 1). -/
def HostPaths.sendLimit (cfg : HostConfig) (st : HostPaths) (k : PathKey) : Nat :=
  if discovers cfg k.ipv6 then st.estimate cfg k else if k.ipv6 then 1280 else cfg.mtu4

/- RFC text (verbatim):
RFC 1122 3.3.3:
  In the absence of actual knowledge of the
  minimum MTU along the path, the IP layer SHOULD use
  EMTU_S <= 576 whenever the destination address is not on a
  connected network, and otherwise use the connected network's
  MTU.
-/
/-- RFC 1122 3.3.3, a SHOULD for a host without Path MTU Discovery: a datagram
of `size` octets to a destination off the connected networks is at most 576
octets. -/
def Ipv4OffNetSizeRecommended (cfg : HostConfig) (source destination : List UInt8)
    (size : Nat) : Prop :=
  cfg.discover4 = false → connected4 cfg source destination = false → size ≤ 576

/-! ## The first hop (RFC 1122 3.3.1.1-3.3.1.5; RFC 4861 5.2) -/

/- RFC text (verbatim):
RFC 1122 3.3.1.5:
  If the failed gateway is not the current default, the IP
  layer can immediately switch to a default gateway.  If it is
  the current default that failed, the IP layer MUST select a
  different default gateway (assuming more than one default is
  known) for the failed route and for establishing new routes.
-/
/-- An IPv4 gateway the host must stop using: it has been found to have failed
and a default gateway not found to have failed is known (RFC 1122 3.3.1.4,
3.3.1.5). For IPv6 the reachability of routers is Neighbor Discovery's (RFC
4861 6.3.6, 7.3), which keeps the Default Router List. -/
def Replaceable (cfg : HostConfig) (st : HostPaths) (ipv6 : Bool) (g : List UInt8) : Prop :=
  ipv6 = false ∧ g ∈ st.failed ∧ ∃ d ∈ cfg.gateways4, d ∉ st.failed

/- RFC text (verbatim):
RFC 1122 3.3.1:
  The IP layer chooses the correct next hop for each datagram it
  sends.  If the destination is on a connected network, the
  datagram is sent directly to the destination host; otherwise,
  it has to be routed to a gateway on a connected network.

RFC 1122 3.3.1.1:
  (c)  If not, then the destination is accessible only through
       a gateway.  Selection of a gateway is described below
       (3.3.1.2).

RFC 1122 3.3.1.1:
  The host IP layer MUST operate correctly in a minimal
  network environment, and in particular, when there are no
  gateways.  For example, if the IP layer of a host insists on
  finding at least one gateway to initialize, the host will be
  unable to operate on a single isolated broadcast net.

RFC 1122 3.3.1.2:
  (a)  If the route cache contains no information for a
       particular destination, the host chooses a "default"
       gateway and sends the datagram to it.  It also builds a
       corresponding Route Cache entry.

RFC 1122 3.3.1.2:
  When there is no route cache entry for the destination host
  address (and the destination is not on the connected
  network), the IP layer MUST pick a gateway from its list of
  "default" gateways.  The IP layer MUST support multiple
  default gateways.

RFC 1122 3.3.1.4:
  The IP layer MUST be able to detect the failure of a "next-
  hop" gateway that is listed in its route cache and to choose
  an alternate gateway (see Section 3.3.1.5).

RFC 1122 3.3.1.5:
  If the failed gateway is not the current default, the IP
  layer can immediately switch to a default gateway.  If it is
  the current default that failed, the IP layer MUST select a
  different default gateway (assuming more than one default is
  known) for the failed route and for establishing new routes.

RFC 4861 5.2:
  Next-hop determination for a given unicast destination operates as
  follows.  The sender performs a longest prefix match against the
  Prefix List to determine whether the packet's destination is on- or
  off-link.  If the destination is on-link, the next-hop address is the
  same as the packet's destination address.  Otherwise, the sender
  selects a router from the Default Router List (following the rules
  described in Section 6.3.6).
-/
/-- The first hops a host may send a datagram on path `k` to.

* A destination on a connected network (`direct`, RFC 1122 3.3.1.1; RFC 4861
  5.2) is its own first hop, with or without gateways (RFC 1122 3.3.1.1: the IP
  layer "MUST operate correctly ... when there are no gateways").
* Otherwise the gateway of the path's route cache entry (RFC 1122 3.3.1.2),
  unless that gateway has failed and a working default is known (RFC 1122
  3.3.1.4, 3.3.1.5).
* Otherwise a default gateway (RFC 1122 3.3.1.2: “MUST pick a gateway from its
  list of "default" gateways”, RFC 1122 3.3.1.2; RFC 4861 5.2: "selects a router from the Default
  Router List"), one that has not failed when a working one is known (RFC 1122
  3.3.1.5). Which one is the host's choice (RFC 1122 3.3.1.5 IMPLEMENTATION:
  round robin or priority order).

With no entry and no default gateway, a destination off the connected networks
has no first hop. -/
inductive FirstHop (cfg : HostConfig) (st : HostPaths) (k : PathKey) : List UInt8 → Prop where
  | onLink (here : direct cfg k.ipv6 k.source k.destination = true) :
      FirstHop cfg st k k.destination
  | cached (e : RouteEntry) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (found : st.route k = some e) (usable : ¬ Replaceable cfg st k.ipv6 e.gateway) :
      FirstHop cfg st k e.gateway
  | byDefault (g : List UInt8) (remote : direct cfg k.ipv6 k.source k.destination = false)
      (noEntry : ∀ e, st.route k = some e → Replaceable cfg st k.ipv6 e.gateway)
      (listed : g ∈ defaultGateways cfg k.ipv6) (usable : ¬ Replaceable cfg st k.ipv6 g) :
      FirstHop cfg st k g

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  (a)  If the route cache contains no information for a
       particular destination, the host chooses a "default"
       gateway and sends the datagram to it.  It also builds a
       corresponding Route Cache entry.

RFC 1122 3.3.1.5:
  If it is
  the current default that failed, the IP layer MUST select a
  different default gateway (assuming more than one default is
  known) for the failed route and for establishing new routes.

RFC 1122 3.3.1.3:
  A route cache entry may also include control
  information used to choose an entry for replacement.
-/
/-- The route cache after a datagram on path `k` went to first hop `hop`: a
destination off the connected networks has an entry for the path with that
gateway (RFC 1122 3.3.1.2 (a): "It also builds a corresponding Route Cache
entry" (RFC 1122 3.3.1.2); RFC 1122 3.3.1.5: the new default is selected "for the failed route"). Entries
may be replaced (RFC 1122 3.3.1.3 IMPLEMENTATION), so the cache after holds
only entries it held before and this one. Nothing else changes. -/
def CacheAfterSend (cfg : HostConfig) (st : HostPaths) (k : PathKey) (hop : List UInt8)
    (st' : HostPaths) : Prop :=
  st'.failed = st.failed ∧ st'.positive = st.positive ∧ st'.paths = st.paths ∧
  (∀ e ∈ st'.routes, e ∈ st.routes ∨ e = ⟨k, hop⟩) ∧
  (direct cfg k.ipv6 k.source k.destination = false → st'.route k = some ⟨k, hop⟩)

/-! ## Redirects, advice and Destination Unreachable (RFC 1122 3.2.2.1, 3.2.2.2, 3.3.1.4) -/

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).
-/
/-- The conditions under which RFC 1122 3.2.2.2 does not ask an IPv4 host to
discard a Redirect from `sender` naming gateway `g` for the datagram whose
header it quotes (path `k`): `g` is on a connected (sub-)net of the host (one
interface, so the one the Redirect arrived through), and `sender` is a current
first-hop gateway for the destination. -/
def RedirectAcceptable4 (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey)
    (g : List UInt8) : Prop :=
  k.ipv6 = false ∧ (∃ a, cfg.local4 a = true ∧ sameNet4 cfg a g = true) ∧
    direct cfg false k.source k.destination = false ∧ FirstHop cfg st k sender

/- RFC text (verbatim):
RFC 1122 3.3.1.2:
  (c)  When it receives a Redirect, the host updates the
       next-hop gateway in the appropriate route cache entry,
       so later datagrams to the same destination will go
       directly to the best gateway.

RFC 1122 3.3.1.2:
  Since the subnet mask appropriate to the destination address
  is generally not known, a Network Redirect message SHOULD be
  treated identically to a Host Redirect message; i.e., the
  cache entry for the destination host (only) would be updated
  (or created, if an entry for that host did not exist) for
  the new gateway.

RFC 1122 3.3.1.4:
  o    An ICMP Redirect message from a particular gateway
       should be used as positive advice about that gateway.
-/
/-- A Redirect from `sender` processed: the route cache entry of the quoted
datagram's path `k` names the new gateway `g`, created if there was none (RFC
1122 3.3.1.2 (c)); the entry is for the destination host, whether the Redirect
was a Host or a Network Redirect (3.3.1.2). Other entries may be replaced
(3.3.1.3 IMPLEMENTATION). The Redirect may count as positive advice about its
sender (3.3.1.4 DISCUSSION). Failures and PMTU estimates do not change. -/
def Redirected (st : HostPaths) (sender : List UInt8) (k : PathKey) (g : List UInt8)
    (st' : HostPaths) : Prop :=
  st'.route k = some ⟨k, g⟩ ∧ (∀ e ∈ st'.routes, e ∈ st.routes ∨ e = ⟨k, g⟩) ∧
    st'.failed = st.failed ∧ st'.paths = st.paths ∧
    (st'.positive = st.positive ∨ st'.positive = sender :: st.positive)

/- RFC text (verbatim):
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
-/
/-- The routing state after an IPv4 host receives a Redirect (code 0 to 3,
Host or Network) from `sender`, naming gateway `g`, for the datagram whose
header it quotes (path `k`). An acceptable Redirect "MUST update its routing
information" (RFC 1122 3.2.2.2). Another "SHOULD be silently discarded": it is
discarded, or processed as the SHOULD allows (`RedirectDiscardsUnacceptable`
is the SHOULD). The message itself is `Icmp4AllowedAction`'s `.updateRoute`
or `.discard`. -/
def RedirectReceived4 (cfg : HostConfig) (st : HostPaths) (sender : List UInt8) (k : PathKey)
    (g : List UInt8) (st' : HostPaths) : Prop :=
  (RedirectAcceptable4 cfg st sender k g → Redirected st sender k g st') ∧
  (¬ RedirectAcceptable4 cfg st sender k g → st' = st ∨ Redirected st sender k g st')

/- RFC text (verbatim):
RFC 1122 3.2.2.2:
  A Redirect message SHOULD be silently discarded if the new
  gateway address it specifies is not on the same connected
  (sub-) net through which the Redirect arrived [INTRO:2,
  Appendix A], or if the source of the Redirect is not the
  current first-hop gateway for the specified destination (see
  Section 3.3.1).
-/
/-- RFC 1122 3.2.2.2, the SHOULD: a Redirect that is not acceptable changes
nothing. -/
def RedirectDiscardsUnacceptable (cfg : HostConfig) (st : HostPaths) (sender : List UInt8)
    (k : PathKey) (g : List UInt8) (st' : HostPaths) : Prop :=
  ¬ RedirectAcceptable4 cfg st sender k g → st' = st

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Advice on Delivery Success

            ADVISE_DELIVPROB(sense, local, remote, TOS)

       Here the parameter sense is a 1-bit flag indicating whether
       positive or negative advice is being given; see the
       discussion in Section 3.3.1.4. The other parameters were
       defined earlier.
-/
/-- The sense of ADVISE_DELIVPROB (RFC 1122 3.4). -/
inductive Advice where
  | positive
  | negative
  deriving DecidableEq

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  *    To avoid pinging, the layers above and/or below the
       Internet layer SHOULD be able to give "advice" on the
       status of route cache entries when either positive
       (gateway OK) or negative (gateway dead) information is
       available.

RFC 1122 3.3.1.4:
  The IP layer MUST be able to detect the failure of a "next-
  hop" gateway that is listed in its route cache and to choose
  an alternate gateway (see Section 3.3.1.5).
-/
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

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Advice on Delivery Success

            ADVISE_DELIVPROB(sense, local, remote, TOS)

       Here the parameter sense is a 1-bit flag indicating whether
       positive or negative advice is being given; see the
       discussion in Section 3.3.1.4. The other parameters were
       defined earlier.

RFC 1122 3.3.1.4:
  *    To avoid pinging, the layers above and/or below the
       Internet layer SHOULD be able to give "advice" on the
       status of route cache entries when either positive
       (gateway OK) or negative (gateway dead) information is
       available.
-/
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

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  o    Link-layer information that reliably detects and
       reports host failures (e.g., ARPANET Destination
       Dead messages) should be used as negative advice.

  o    Failure to ARP or to re-validate ARP mappings may
       be used as negative advice for the corresponding
       IP address.
-/
/-- A transmission through next hop `f.nextHop` failed at the link (RFC 1122
3.3.1.4 DISCUSSION): when that hop is an IPv4 gateway (not the destination
itself), it may be taken as negative advice about it. -/
def LinkFailureReceived (st : HostPaths) (f : StackBoundary.LinkFailure) (st' : HostPaths) :
    Prop :=
  st' = st ∨ (f.ipv6 = false ∧ f.nextHop ≠ f.destination ∧ GatewayAdvice st .negative f.nextHop st')

/- RFC text (verbatim):
RFC 1122 3.3.1.4:
  *    Active probes such as "pinging" (i.e., using an ICMP
       Echo Request/Reply exchange) are expensive and scale
       poorly.  In particular, hosts MUST NOT actively check
       the status of a first-hop gateway by simply pinging the
       gateway continuously.

  *    Even when it is the only effective way to verify a
       gateway's status, pinging MUST be used only when
       traffic is being sent to the gateway and when there is
       no other positive indication to suggest that the
       gateway is functioning.
-/
/-- RFC 1122 3.3.1.4: the IP layer may send an Echo Request of its own to
first-hop gateway `g` only while it is sending traffic to `g`
(`sendingTo`) and has no positive indication that `g` is functioning. -/
def GatewayPingAllowed (st : HostPaths) (g : List UInt8) (sendingTo : Bool) : Prop :=
  sendingTo = true ∧ g ∉ st.positive

/- RFC text (verbatim):
RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received with code
  0 (Net), 1 (Host), or 5 (Bad Source Route) may result from a
  routing transient and MUST therefore be interpreted as only
  a hint, not proof, that the specified destination is
  unreachable [IP:11].  For example, it MUST NOT be used as
  proof of a dead gateway (see Section 3.3.1).

RFC 1122 3.2.2.1:
  A Destination Unreachable message that is received MUST be
  reported to the transport layer.  The transport layer SHOULD
  use the information appropriately; for example, see Sections
  4.1.3.3, 4.2.3.9, and 4.2.4 below.
-/
/-- The routing state after an IPv4 Destination Unreachable with `code`
arrives. Code 4 (fragmentation needed and DF set) is a Datagram Too Big
(`TooBigReceived4`). Every other code leaves the routing state as it is: the
message is reported to the transport (RFC 1122 3.2.2.1; `Icmp4AllowedAction`),
which may give advice (`AdviceReceived`), and codes 0, 1 and 5 are "only a
hint, not proof" and "MUST NOT be used as proof of a dead gateway". The route
cache changes only by sending (RFC 1122 3.3.1.2 (a)), Redirects (3.3.1.2 (c))
and advice (3.3.1.4). -/
def UnreachableReceived4 (code : Nat) (st st' : HostPaths) : Prop :=
  code ≠ 4 → st' = st

/-! ## Path MTU estimates (RFC 1191 3, 6.2, 6.3; RFC 8201 4, 5.2, 5.3) -/

/- RFC text (verbatim):
RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.
-/
/-- The time of the last Datagram Too Big received for any IPv4 path to
`destination` (RFC 1191 3 counts "for the given destination"). -/
def HostPaths.lastTooBig4 (st : HostPaths) (destination : List UInt8) : Option Nat :=
  (st.paths.filterMap (fun e =>
    if !e.key.ipv6 && e.key.destination == destination && st.pathOf e.key == some e then
      e.tooBigAt
    else none)).max?

/- RFC text (verbatim):
RFC 1191 3:
  Hosts MAY detect increases in Path MTU, but because
  doing so requires sending datagrams larger than the current estimated
  PMTU, and because the likelihood is that the PMTU will not have
  increased, this MUST be done at infrequent intervals.  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.

RFC 8201 4:
  Nodes may detect increases in PMTU, but because doing so requires
  sending packets larger than the current estimated PMTU, and because
  the likelihood is that the PMTU will not have increased, this must be
  done at infrequent intervals.  An attempt to detect an increase (by
  sending a packet larger than the current estimate) must not be done
  less than 5 minutes after a Packet Too Big message has been received
  for the given path.
-/
/-- Whether path `k` may try a larger PMTU at time `now`: RFC 1191 3 for IPv4
(`Ipv4PmtuIncreaseAllowed`), RFC 8201 4 for IPv6 (`Ipv6PmtuIncreaseAllowed`).
A raised estimate is a successful increase; a probe that is answered by a Too
Big restarts the five-minute wait. -/
def IncreaseAllowed (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey) : Prop :=
  if k.ipv6 then Ipv6PmtuIncreaseAllowed now ((st.pmtuOf cfg k).bind PathEntry.tooBigAt)
  else Ipv4PmtuIncreaseAllowed now (st.lastTooBig4 k.destination)
    ((st.pathOf k).bind PathEntry.increasedAt)

/- RFC text (verbatim):
  None: this definition states no RFC rule (one path's record replaced, everything else kept).
-/
/-- The state after path `e.key`'s record becomes `e`: every other path, the
route cache, the failures and the positive indications are as before. -/
def PathUpdated (st : HostPaths) (e : PathEntry) (st' : HostPaths) : Prop :=
  st'.pathOf e.key = some e ∧ (∀ k, k ≠ e.key → st'.pathOf k = st.pathOf k) ∧
    st'.routes = st.routes ∧ st'.failed = st.failed ∧ st'.positive = st.positive

/- RFC text (verbatim):
RFC 1191 3:
  When a host receives a Datagram Too Big message, it MUST reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  Next-Hop MTU field in the message (see section 4).

RFC 1191 3:
  Hosts MUST be able to deal with Datagram Too Big messages that do not
  include the next-hop MTU, since it is not feasible to upgrade all the
  routers in the Internet in any finite time.  A Datagram Too Big
  message from an unmodified router can be recognized by the presence
  of a zero in the (newly-defined) Next-Hop MTU field.

RFC 1191 6.2:
  When a Datagram Too Big message is received, the ICMP layer
  determines a new estimate for the Path MTU (either from a non-zero
  Next-Hop MTU value in the packet, or using the method described in
  section 5).

RFC 1191 6.3:
  Whenever the PMTU is decreased in response to a Datagram Too Big
  message, the timestamp is set to the current time.
-/
/-- The state after an IPv4 host with Path MTU Discovery receives, at `now`, a
Datagram Too Big (Destination Unreachable code 4) with Next-Hop MTU
`reported`, quoting a datagram of path `k` with Total Length `quotedTotal` and
header length `quotedHeader` octets. The path's estimate becomes one that
`Ipv4PmtuAfterTooBig` allows (reduced, never raised, never below 68), and with
no Next-Hop MTU (zero) the one the host's search gives (`HostConfig.oldMtu`,
RFC 1191 5). The time is recorded for the five-minute rule. A host without
discovery keeps its state. -/
def TooBigReceived4 (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (reported quotedTotal quotedHeader : Nat) (st' : HostPaths) : Prop :=
  if k.ipv6 = false ∧ cfg.discover4 = true then
    ∃ after, Ipv4PmtuAfterTooBig (st.estimate cfg k) reported after ∧
      (reported = 0 → after = cfg.oldMtu (st.estimate cfg k) quotedTotal quotedHeader) ∧
      PathUpdated st ⟨k, after, some now, (st.pathOf k).bind PathEntry.increasedAt⟩ st'
  else st' = st

/- RFC text (verbatim):
RFC 8201 4:
  If a node receives a Packet Too Big message reporting a next-hop MTU
  that is less than the IPv6 minimum link MTU, it must discard it.  A
  node must not reduce its estimate of the Path MTU below the IPv6
  minimum link MTU on receipt of a Packet Too Big message.

RFC 8201 4:
  When a node receives a Packet Too Big message, it must reduce its
  estimate of the PMTU for the relevant path, based on the value of the
  MTU field in the message.

RFC 8201 4:
  Nodes should appropriately validate the payload of ICMPv6 PTB
  messages to ensure these are received in response to transmitted
  traffic (i.e., a reported error condition that corresponds to an IPv6
  packet actually sent by the application) per [ICMPv6].

RFC 8201 5.2:
  The node then uses the value in the MTU field in the Packet Too Big
  message as a tentative PMTU value or the IPv6 minimum link MTU if
  that is larger, and compares the tentative PMTU to the existing PMTU.
  If the tentative PMTU is less than the existing PMTU estimate, the
  tentative PMTU replaces the existing PMTU as the PMTU value for the
  path.
-/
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
          (st.pmtuOf cfg k).bind PathEntry.increasedAt⟩ st'
  else st' = st

/-- RFC 1191 3: "A host MUST not increase its estimate of the Path MTU in
response to the contents of a Datagram Too Big message." -/
theorem tooBigReceived4_not_raised {cfg : HostConfig} {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported total header : Nat}
    (h : TooBigReceived4 cfg st now k reported total header st') :
    st'.estimate cfg k ≤ st.estimate cfg k := by
  unfold TooBigReceived4 at h
  split at h
  · rename_i c
    obtain ⟨after, rule, _, updated, _⟩ := h
    have : st'.estimate cfg k = after := by
      simp only [HostPaths.estimate, HostPaths.pmtuOf, pmtuKey_v4 c.1, updated]
    rw [this]
    exact rule.1
  · rw [h]

/-- RFC 8201 4: "A node must not increase its estimate of the Path MTU in
response to the contents of a Packet Too Big message." -/
theorem tooBigReceived6_not_raised {cfg : HostConfig} {st st' : HostPaths} {now : Nat}
    {k : PathKey} {reported : Nat} {sent : Bool}
    (h : TooBigReceived6 cfg st now k reported sent st') :
    st'.estimate cfg k ≤ st.estimate cfg k := by
  unfold TooBigReceived6 at h
  split at h
  · rename_i c
    rcases h with ⟨_, same⟩ | ⟨after, rule, updated, _⟩
    · rw [same]
    · simp only [HostPaths.estimate, HostPaths.pmtuOf, updated]
      unfold Ipv6PmtuAfterTooBig at rule
      simp only [Nat.not_lt.mpr c.2.2, ↓reduceIte] at rule
      exact rule.1
  · rw [h]

/-- RFC 1122 3.3.1.1: the IP layer "MUST operate correctly ... when there are
no gateways": a destination on a connected network has a first hop whatever
the route cache and the default gateways. -/
theorem firstHop_onLink {cfg : HostConfig} {st : HostPaths} {k : PathKey}
    (here : direct cfg k.ipv6 k.source k.destination = true) :
    FirstHop cfg st k k.destination :=
  .onLink here

/- RFC text (verbatim):
RFC 1191 6.3:
  No
  such mechanism exists for realizing that a stale PMTU value is too
  small, so an implementation should "age" cached values.  When a PMTU
  value has not been decreased for a while (on the order of 10
  minutes), the PMTU estimate should be set to the first-hop data-link
  MTU, and the packetization layers should be notified of the change.
  This will cause the complete PMTU Discovery process to take place
  again.

RFC 8201 5.3:
  No such mechanism exists for realizing that a stale PMTU value is too
  small, so an implementation should "age" cached values.  When a PMTU
  value has not been decreased for a while (on the order of 10
  minutes), it should probe to find if a larger PMTU is supported.

RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.
-/
/-- The state after path `k`'s estimate is raised to `pmtu` at `now` (aging,
RFC 1191 6.3, RFC 8201 5.3, or a successful probe): only with discovery, only
when `IncreaseAllowed` (RFC 1191 3; RFC 8201 4), and never past the first-hop
MTU. The time is recorded for the one-minute rule. -/
def PmtuRaised (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey) (pmtu : Nat)
    (st' : HostPaths) : Prop :=
  discovers cfg k.ipv6 = true ∧ IncreaseAllowed cfg st now k ∧ st.estimate cfg k < pmtu ∧
    pmtu ≤ firstHopMtu cfg k.ipv6 ∧
    PathUpdated st ⟨pmtuKey cfg k, pmtu, (st.pmtuOf cfg k).bind PathEntry.tooBigAt, some now⟩ st'

/- RFC text (verbatim):
RFC 1191 6.3:
  PMTU estimates may disappear from the routing table if the per-host
  routes are removed; this can happen in response to an ICMP Redirect
  message, or because certain routing-table daemons delete old routes
  after several minutes.
-/
/-- The state after path `k`'s record is dropped at `now` (RFC 1191 6.3). Its
estimate returns to the first-hop MTU, an increase, so only when
`IncreaseAllowed`. -/
def PathForgotten (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (st' : HostPaths) : Prop :=
  IncreaseAllowed cfg st now k ∧ st'.pmtuOf cfg k = none ∧
    (∀ k', k' ≠ pmtuKey cfg k → st'.pathOf k' = st.pathOf k') ∧
    st'.routes = st.routes ∧ st'.failed = st.failed ∧ st'.positive = st.positive

/-! ## SEND, GET_MAXSIZES and the default TTL (RFC 1122 3.2.1.6-3.2.1.8, 3.3.2, 3.3.3, 3.4) -/

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Send Datagram

            SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
                 => result )

       where the parameters are defined in RFC-791.  Passing an Id
       parameter is optional; see Section 3.2.1.5.
-/
/-- The path of a SEND request. -/
def sendKey (req : Send) : PathKey := ⟨req.ipv6, req.source, req.destination, req.tos⟩

/- RFC text (verbatim):
RFC 1122 3.2.1.8:
  There MUST be a means for the transport layer to specify IP
  options to be included in transmitted IP datagrams (see
  Section 3.4).
-/
/-- The IPv4 options a transport supplies, as octets of an options area, read
with the protocol spec's framing and sender rules; `none` when they do not
frame or break a sender rule. -/
def requestOptions4 (o : List UInt8) : Option (List Ipv4Option) :=
  let f := frameIpv4Options 20 o
  match f.error, interpretAll f.items true with
  | none, .ok opts => some (opts.map Prod.snd)
  | _, _ => none

/- RFC text (verbatim):
RFC 1122 3.2.1.6:
  The IP layer MUST provide a means for the transport layer to
  set the TOS field of every datagram that is sent; the
  default is all zero bits.

RFC 1122 3.2.1.7:
  The IP layer MUST provide a means for the transport layer to
  set the TTL field of every datagram that is sent.  When a
  fixed TTL value is used, it MUST be configurable.

RFC 1122 3.2.1.8:
  There MUST be a means for the transport layer to specify IP
  options to be included in transmitted IP datagrams (see
  Section 3.4).

RFC 1122 3.4:
  The interface between the IP layer and the transport layer MUST
  provide full access to all the mechanisms of the IP layer,
  including options, Type-of-Service, and Time-to-Live.

RFC 1191 6.1:
  The packetization layers must still be able to respond to
  changes in the Path MTU, by changing the size of the datagrams they
  send, and must also be able to specify that datagrams are sent with
  the DF bit set.
-/
/-- The IPv4 datagram a host builds for SEND request `req`, before any
fragmentation: the source, destination and protocol asked for, the TOS octet
the transport set (RFC 1122 3.2.1.6), its TTL or else the configured default
(3.2.1.7), its DF bit (RFC 1191 6.1), its options with the originating host's
timestamp step (3.2.1.8; `Ipv4OriginatedOptions`) and its data, whole (offset
zero, no More Fragments). The datagram encodes (`Ipv4Encodes`) and obeys the
host send rules (`Ipv4HostMaySend`: TTL not zero, an allowed source, no loopback
address leaving the host). The Identification is the host's choice, under
`Ipv4IdentificationUnique`. -/
/- RFC text (verbatim):
RFC 6864 4.1:
  >> All devices that examine IPv4 headers MUST ignore the IPv4 ID
     field of atomic datagrams.

RFC 6864 4.1:
  >> Originating sources MAY set the IPv4 ID field of atomic datagrams
     to any value.

RFC 1122 3.3.6:
  When a host sends a datagram to a link-layer broadcast address,
  the IP destination address MUST be a legal IP broadcast or IP
  multicast address.
-/
def Ipv4Built (cfg : HostConfig) (clockMs : Nat) (req : Send) (d : Ipv4Datagram)
    (toLinkBroadcast : Bool := req.toLinkBroadcast) : Prop :=
  req.ipv6 = false ∧ req.source.length = 4 ∧ req.destination.length = 4 ∧
    d.header.src = addr4 req.source ∧ d.header.dst = addr4 req.destination ∧
    d.header.protocol.toNat = req.protocol ∧ d.header.tos.toNat = req.tos ∧
    d.header.ttl.toNat = req.hopLimit.getD cfg.defaultTtl ∧
    (req.dontFragment = true → d.header.df = true) ∧
    d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
    d.payload = req.payload ∧
    (∃ supplied time, requestOptions4 req.options = some supplied ∧
      Ipv4OriginatedOptions (addr4 req.source) clockMs time supplied d.header.options) ∧
    (∃ b, Ipv4Encodes d b) ∧
    Ipv4HostMaySend (hostAddresses cfg) req.initializing true
      toLinkBroadcast d

/- RFC text (verbatim):
RFC 1191 3.1:
  A host doing PMTU Discovery must obey the rule that it not send IP
  datagrams larger than 576 octets unless it has permission from the
  receiver.
-/
/-- Datagram `d` built for `req` can go to first hop `hop`, leaving routing
state `st'`: it is `Ipv4Built`, `hop` is a `FirstHop` of its path and the route
cache records it (`CacheAfterSend`), and with Path MTU Discovery it is at most
576 octets unless the receiver allows more (`Send.receiverLimit`; RFC 1191
3.1). -/
def Ipv4Sendable (cfg : HostConfig) (st : HostPaths) (clockMs : Nat) (req : Send)
    (hop : List UInt8) (d : Ipv4Datagram) (st' : HostPaths) : Prop :=
  Ipv4Built cfg clockMs req d ∧ FirstHop cfg st (sendKey req) hop ∧
    CacheAfterSend cfg st (sendKey req) hop st' ∧
    (cfg.discover4 = true → d.header.totalLength.toNat ≤ req.receiverLimit.getD 576)

/- RFC text (verbatim):
RFC 1122 3.4:
  *    Send Datagram

            SEND(src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt
                 => result )
-/
/- RFC text (verbatim):
RFC 791 3.3:
      result = response
        OK = datagram sent ok
        Error = error in arguments or local network error
-/
/-- The result of SEND: datagrams on the wire to a first hop, a refusal, or a
local network error: the host could not hand the datagram to the link (RFC 791
3.3, "Error = error in arguments or local network error"). -/
inductive Ipv4SendResult where
  | sent (hop : List UInt8) (wire : List Ipv4Datagram)
  | refused
  | localError

/- RFC text (verbatim):
RFC 1122 3.3.3:
  Optionally, the IP layer MAY implement a mechanism to fragment
  outgoing datagrams intentionally.

RFC 1122 3.3.3:
  A host that does not implement local fragmentation MUST ensure
  that the transport layer (for TCP) or the application layer
  (for UDP) obtains MMS_S from the IP layer and does not send a
  datagram exceeding MMS_S in size.

RFC 1191 3:
  We do require that after receiving a Datagram Too Big message, a host
  MUST attempt to avoid eliciting more such messages in the near
  future.  The host may either reduce the size of the datagrams it is
  sending along the path, or cease setting the Don't Fragment bit in
  the headers of those datagrams.

RFC 1191 3:
  An attempt to
  detect an increase (by sending a datagram larger than the current
  estimate) MUST NOT be done less than 5 minutes after a Datagram Too
  Big message has been received for the given destination, or less than
  1 minute after a previous, successful attempted increase.

RFC 791 3.2:
  If the Don't Fragment flag (DF) bit is set, then internet
  fragmentation of this datagram is NOT permitted, although it may be
  discarded.
-/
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
def Ipv4SendAtLimit (cfg : HostConfig) (st : HostPaths) (now clockMs : Nat) (req : Send) (mtu : Nat) :
    Ipv4SendResult → HostPaths → Prop
  | .sent hop wire, st' => ∃ d, Ipv4Sendable cfg st clockMs req hop d st' ∧
      ((d.header.totalLength.toNat ≤ mtu ∧ wire = [d]) ∨
       (cfg.discover4 = true ∧ d.header.df = true ∧
         mtu < d.header.totalLength.toNat ∧
         d.header.totalLength.toNat ≤ cfg.mtu4 ∧ IncreaseAllowed cfg st now (sendKey req) ∧
         wire = [d]) ∨
       (mtu < d.header.totalLength.toNat ∧
         Ipv4Fragmentation (mtu) d wire))
  | .refused, st' => st' = st ∧
      ¬ ∃ hop d st'', Ipv4Sendable cfg st clockMs req hop d st'' ∧
        d.header.totalLength.toNat ≤ mtu
  | .localError, st' => st' = st

/-- IPv4 SEND with the path limit supplied by the route and discovery state. -/
def Ipv4Send (cfg : HostConfig) (st : HostPaths) (now clockMs : Nat) (req : Send) :
    Ipv4SendResult → HostPaths → Prop :=
  Ipv4SendAtLimit cfg st now clockMs req (st.sendLimit cfg (sendKey req))

/- RFC text (verbatim):
RFC 1122 2.4:
  The packet send interface between the IP and link layers MUST
  include the 5-bit TOS field (see Section 3.2.1.6).

RFC 791 3.2:
  The maximum sized datagram that can be transmitted through the
  next network is called the maximum transmission unit (MTU).

  If the total length is less than or equal the maximum transmission
  unit then submit this datagram to the next step in datagram
  processing; otherwise cut the datagram into two fragments, the
  first fragment being the maximum size, and the second fragment
  being the rest of the datagram.
-/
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

/- RFC text (verbatim):
RFC 791 3.3:
  SEND (src, dst, prot, TOS, TTL, BufPTR, len, Id, DF, opt => result)

    where:

      src = source address
      dst = destination address
      prot = protocol
      TOS = type of service
      TTL = time to live
      BufPTR = buffer pointer
      len = length of buffer
      Id  = Identifier
      DF = Don't Fragment
      opt = option data
      result = response
        OK = datagram sent ok
        Error = error in arguments or local network error
-/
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
    (u = .refused .arguments ∧ ¬ ∃ d, Ipv4Built cfg clockMs req d) ∨
    (u = .refused .noRoute ∧ ¬ ∃ hop, FirstHop cfg st (sendKey req) hop) ∨
    (u = .refused .tooLarge ∧
      ((∃ d, Ipv4Built cfg clockMs req d) ∨
        (20 + req.payload.length > 65535 ∧ ∃ d, Ipv4Built cfg clockMs { req with payload := [] } d)) ∧
      ∃ hop, FirstHop cfg st (sendKey req) hop)
  | .localError, u => u = .refused .localNetwork

/- RFC text (verbatim):
RFC 8201 1:
  Nodes not implementing Path MTU Discovery must use the IPv6 minimum
  link MTU defined in [RFC8200] as the maximum packet size.

RFC 8201 5.4:
  A packetization layer (e.g., TCP) must use the PMTU for the path(s)
  in use by a connection; it should not send segments that would result
  in packets larger than the PMTU, except to probe during PMTU
  Discovery (this probe packet must not be fragmented to the PMTU).

RFC 8201 4:
  An attempt to detect an increase (by
  sending a packet larger than the current estimate) must not be done
  less than 5 minutes after a Packet Too Big message has been received
  for the given path.
-/
/-- An IPv6 packet of `size` octets that a node sends on path `k` at `now`
fits EMTU_S (`HostPaths.sendLimit`: the PMTU estimate, or 1280 without
discovery, RFC 8201 1), or is a probe for a larger PMTU: with discovery, within
the link MTU, unfragmented and when `IncreaseAllowed` (RFC 8201 4, 5.4). -/
def Ipv6PacketSizeAllowed (cfg : HostConfig) (st : HostPaths) (now : Nat) (k : PathKey)
    (size : Nat) : Prop :=
  size ≤ st.sendLimit cfg k ∨
    (cfg.discover6 = true ∧ size ≤ cfg.mtu6 ∧ IncreaseAllowed cfg st now k)

/- RFC text (verbatim):
RFC 1122 2.4:
  The packet send interface between the IP and link layers MUST
  include the 5-bit TOS field (see Section 3.2.1.6).

RFC 8200 7:
  The 8-bit Traffic Class field in the IPv6 header is used by the
  network for traffic management.

RFC 4861 5.2:
  Next-hop determination for a given unicast destination operates as
  follows.  The sender performs a longest prefix match against the
  Prefix List to determine whether the packet's destination is on- or
  off-link.  If the destination is on-link, the next-hop address is the
  same as the packet's destination address.  Otherwise, the sender
  selects a router from the Default Router List (following the rules
  described in Section 6.3.6).
-/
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

/- RFC text (verbatim):
RFC 8200 4.5:
  The Fragment header is used by an IPv6 source to send a packet larger
  than would fit in the path MTU to its destination.  (Note: unlike
  IPv4, fragmentation in IPv6 is performed only by source nodes, not by
  routers along a packet's delivery path -- see Section 5.)

RFC 3542 11.2:
  In order to provide for easy porting of existing UDP and raw socket
  applications IPv6 implementations will, when originating packets,
  automatically insert a fragment header in the packet if the packet is
  too big for the path MTU.

RFC 3542 11.2:
  This specification defines a mechanism to turn off the automatic
  inserting of a fragment header for UDP and raw sockets.

RFC 3542 11.2:
  When the data size is larger than the MTU of the outgoing interface,
  the packet will be discarded.

RFC 791 3.3:
      result = response
        OK = datagram sent ok
        Error = error in arguments or local network error
-/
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

/- RFC text (verbatim):
RFC 4291 2.5.2:
  The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
  must never be assigned to any node.  It indicates the absence of an
  address.  One example of its use is in the Source Address field of
  any IPv6 packets sent by an initializing host before it has learned
  its own address.

RFC 4291 2.5.3:
  The loopback address must not be used as the source address in IPv6
  packets that are sent outside of a single node.  An IPv6 packet with
  a destination address of loopback must never be sent outside of a
  single node and must never be forwarded by an IPv6 router.

RFC 4291 2.7:
  Multicast addresses must not be used as source addresses in IPv6
  packets or appear in any Routing header.

RFC 4291 2.7:
  Nodes must not originate a packet to a multicast address whose scop
  field contains the reserved value 0; if such a packet is received, it
  must be silently dropped.

RFC 8200 4:
  In IPv6, optional internet-layer information is encoded in separate
  headers that may be placed between the IPv6 header and the upper-
  layer header in a packet.
-/
/- RFC text (verbatim):
RFC 4862 5.4.2:
  The Neighbor Solicitation's IP Source Address is set to the unspecified
  address.

RFC 4862 5.4.2:
  The solicitation's IP destination address is set to the solicited-node
  multicast address of the target address.

RFC 4861 6.3.7:
  The IP source address is set to the unspecified address if no address is
  yet assigned to the sending interface.

RFC 4861 4.1:
  Destination Address
                 Typically the all-routers multicast address.

RFC 4861 4.1:
  Hop Limit      255
-/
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

/- RFC text (verbatim):
RFC 6980 5:
  Nodes MUST NOT employ IPv6 fragmentation for sending any of the
  following Neighbor Discovery and SEcure Neighbor Discovery messages:

  o  Neighbor Solicitation

  o  Neighbor Advertisement

  o  Router Solicitation

  o  Router Advertisement

  o  Redirect

  o  Certification Path Solicitation
-/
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

/- RFC text (verbatim):
RFC 1122 3.3.2:
  There MUST be a mechanism by which the transport layer can
  learn MMS_R, the maximum message size that can be received and
  reassembled in an IP datagram (see GET_MAXSIZES calls in
  Section 3.4).  If EMTU_R is not indefinite, then the value of
  MMS_R is given by:

     MMS_R = EMTU_R - 20

  since 20 is the minimum size of an IP header.

RFC 1122 3.3.3:
  A host MUST implement a mechanism to allow the transport layer
  to learn MMS_S, the maximum transport-layer message size that
  may be sent for a given {source, destination, TOS} triplet (see
  GET_MAXSIZES call in Section 3.4).  If no local fragmentation
  is performed, the value of MMS_S will be:

     MMS_S = EMTU_S - <IP header size>

  and EMTU_S must be less than or equal to the MTU of the
  network interface corresponding to the source address of the
  datagram.

RFC 1122 3.4:
  *    Find Maximum Datagram Sizes

            GET_MAXSIZES(local, remote, TOS) -> MMS_R, MMS_S

            MMS_R = maximum receive transport-message size.
            MMS_S = maximum send transport-message size.
           (local, remote, TOS defined above)

       See Sections 3.3.2 and 3.3.3.

RFC 1191 6.1:
  To support this layering, packetization layers require an extension
  of the IP service interface defined in [1]:

     A way to learn of changes in the value of MMS_S, the "maximum
     send transport-message size", which is derived from the Path
     MTU by subtracting the minimum IP header size.
-/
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

/- RFC text (verbatim):
RFC 1122 3.2.1.7:
  The IP layer MUST provide a means for the transport layer to
  set the TTL field of every datagram that is sent.  When a
  fixed TTL value is used, it MUST be configurable.  The
  current suggested value will be published in the "Assigned
  Numbers" RFC.

RFC 1122 3.2.1.7:
  A host MUST NOT send a datagram with a Time-to-Live (TTL)
  value of zero.
-/
/-- Configuring the fixed TTL a SEND without its own TTL uses (RFC 1122
3.2.1.7): any value from 1 to 255 is taken; zero, which no datagram may carry,
and values that do not fit the 8-bit field leave the configuration as it was. -/
def DefaultTtlSet (cfg : HostConfig) (ttl : Nat) (cfg' : HostConfig) : Prop :=
  if 0 < ttl ∧ ttl ≤ 255 then cfg' = { cfg with defaultTtl := ttl } else cfg' = cfg

end FictionetSpec.Ip.Host
