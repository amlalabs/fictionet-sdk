import LinkHostRules

/-
# Link layer: a host's Neighbor Discovery, autoconfiguration and ARP duties

Written from the standards' text alone, with no reference to any
implementation. Each rule is stated over the RFC's own conceptual model and
has the RFC's text beside it, copied verbatim.

* RFC 4861 section 5.1's data structures: the Neighbor Cache (an entry per
  neighbor, with its reachability state, link-layer address and IsRouter
  flag), the Destination Cache, the Prefix List and the Default Router List,
  and section 6.3.2's host variables.
* RFC 4862 section 5.4's state of each address under Duplicate Address
  Detection, and section 5.5's autoconfigured addresses with their
  lifetimes.
* RFC 826's translation table with RFC 1122 section 2.3.2's validation and
  flood rules.

An event's effect on one Neighbor Cache entry is a function of the entry
(`none` when there is no entry) and the message; what is sent is returned
with it. Timing rules are predicates over the times at which the node sends
and receives. Where the RFC says SHOULD, the rule states the recommended
behaviour; where it says MAY, the rule leaves the choice open. Times are in
milliseconds. Names are relative to `Link.Nd.Host`, except the ARP rules,
in `Link.Arp`.

| Standard section | Obligation | Definition |
| --- | --- | --- |
| RFC 4861 10 | Protocol constants | `maxRtrSolicitationDelay`, `rtrSolicitationInterval`, `maxRtrSolicitations`, `maxMulticastSolicit`, `maxUnicastSolicit`, `maxAnycastDelayTime`, `maxNeighborAdvertisement`, `reachableTimeDefault`, `retransTimerDefault`, `delayFirstProbeTime` |
| RFC 4861 5.1, 7.3.2 | The five reachability states; an entry's link-layer address and IsRouter flag | `Reach`, `Entry` |
| RFC 4861 6.3.2, 6.3.4 | ReachableTime is between 0.5 and 1.5 times BaseReachableTime, recomputed when it changes; unspecified RA values keep the current value | `ReachableTimeOk`, `Variables`, `raVariables` |
| RFC 4861 6.3.4, 2464 2 | The MTU option is copied into LinkMTU when within 1280 and the link maximum | `raVariables` |
| RFC 4861 6.3.4, 6.3.5 | Default Router List: create, refresh, time out; retain at least two; removal makes dependent destinations redo next-hop determination | `routerUpdate`, `RouterRetention`, `DestinationCache.dropRouter` |
| RFC 4861 6.3.4, 7.2, 7.3.3 | An RA's source link-layer address is recorded with IsRouter TRUE; a new or changed entry is STALE; without the option only IsRouter changes | `raLearn` |
| RFC 4861 6.3.6 | Prefer routers not INCOMPLETE; otherwise round-robin | `SelectsRouter`, `RoundRobin` |
| RFC 4861 6.3.7 | Up to three RS, a random initial delay of at most one second, at least four seconds apart, none after an RA with nonzero lifetime answers one | `RsTimes` |
| RFC 4861 7.2.1; RFC 4862 5.4.2 | Join all-nodes and every assigned or tentative address's solicited-node group; never leave a group still used | `Memberships` |
| RFC 4861 7.2.2 | Address resolution creates an INCOMPLETE entry, keeps a queue of at least one packet replacing the oldest, retransmits at most once per RetransTimer, and after MAX_MULTICAST_SOLICIT reports code 3 for every queued packet | `nudStep`, `enqueue`, `QueueCapacity`, `NsSpacing`, `solicitationSource` |
| RFC 4861 7.2.3 | NS from a specified source with SLLA creates a STALE entry or updates a changed address to STALE; IsRouter FALSE when created and never modified; an unspecified source changes nothing | `nsLearn` |
| RFC 4861 7.2.3, 7.2.4 | A valid NS for an assigned, non-tentative target is answered by the NA `naReply`, after any cache update | `naReply`, `Answers` |
| RFC 4861 7.2.5, 7.3.3 | NA receipt: the per-state update of section 7.2.5; a router that becomes a host is removed | `naUpdate` |
| RFC 4861 7.2.6 | At most MAX_NEIGHBOR_ADVERTISEMENT unsolicited NAs, separated by at least RetransTimer seconds | `UnsolicitedNaTimes` |
| RFC 4861 6.2.6, 10 | A Router Advertisement answering solicitations is delayed by a random time up to MAX_RA_DELAY_TIME after the first; multicast RAs at least MIN_DELAY_BETWEEN_RAS apart; unsolicited multicast RAs no more frequent than MinRtrAdvInterval | `SolicitedRaDelay`, `MulticastRaSpacing`, `UnsolicitedRaSpacing` |
| RFC 4861 7.2.4 | (SHOULD) An answer for an anycast target is delayed by a random time up to MAX_ANYCAST_DELAY_TIME | `AnycastNaDelayRecommended` |
| RFC 4861 7.3.1, 7.3.3 | Reachability confirmation; REACHABLE to STALE, STALE to DELAY, DELAY to PROBE, probing and deletion; link-specific information never confirms | `nudStep` |
| RFC 4861 7.3.1 | Upper-layer reachability advice crosses as `StackBoundary.Confirm` and is the event `upperConfirm` | `Confirm.event` |
| RFC 4861 8.3 | A valid Redirect updates the Destination Cache and the target's entry; Target equal to Destination is on-link, otherwise IsRouter TRUE | `redirectLearn`, `DestinationCache.redirect` |
| RFC 4862 5.4 | DAD on every unicast address before assignment, never on anycast, none when DupAddrDetectTransmits is zero | `NeedsDad` |
| RFC 4862 5.4.2 | DupAddrDetectTransmits NS separated by RetransTimer, after joining the groups | `DadTimes` |
| RFC 4862 5.4.3, 5.4.4 | The tests that find a tentative address duplicate; never respond to an NS for a tentative address | `dadOnNs`, `dadOnNa` |
| RFC 4862 5.4, 5.4.5 | Unique once RetransTimer passes after the last NS with no duplicate; a duplicate is never assigned | `dadDone`, `DadVerdict` |
| RFC 4862 5.4, 5.4.5 | The link reports a unique address to IP as assigned and a duplicate as a duplicate (`StackBoundary.AddressReport`) | `DadVerdict.report` |
| RFC 4862 2, 5.4, 5.4.5 | An address IP installs is tested before it is assigned, except an anycast address or when DupAddrDetectTransmits is zero; a withdrawn address leaves the interface; a unique one is assigned, a duplicate leaves it unassigned | `AddressRequestAllowed`, `TestEnds` |
| RFC 4862 2, 5.5.4 | An installed address's lifetimes run from its install; at preferred expiry it is reported deprecated, at valid expiry it leaves the interface and is reported invalid | `AddressRequestAllowed`, `age`, `Ages` |
| RFC 4861 6.3.2, 6.3.4 | LinkMTU and CurHopLimit cross up to IP (`StackBoundary.LinkParameters`) | `Variables.parameters` |
| RFC 1112 7.3; RFC 4861 7.2.1 | The link delivers every group IP asked it to join (`StackBoundary.Membership`), and joins Neighbor Discovery's own groups itself | `IpWants`, `JoinsIpGroups`, `Memberships` |
| RFC 4862 5.5, 5.5.3 | Autoconfiguration enabled by default; the prefix option rules a) to e) | `autoconfigureDefault`, `slaac` |
| RFC 4862 2, 5.5.4 | Preferred, deprecated and invalid addresses; deprecated stays valid as source and destination; invalid is neither | `addressState`, `AddressState.valid` |
| RFC 4862 2, 5.5.4 | The link reports an address's state to IP (`StackBoundary.AddressReport`) | `AddressState.report` |
| RFC 1122 2.3.2.1 | A mechanism that flushes out-of-date ARP entries; a configurable timeout; ARP flood prevention | `Link.Arp.Flush`, `Link.Arp.RequestSpacing` |
| RFC 1122 2.3.2.2 | Keep at least the latest packet for an unresolved address | `Link.Arp.saveLatest` |

Satisfiability and liveness checks are at the end (`Checks`).
-/

namespace Link

namespace Nd

namespace Host

/-! ## Protocol constants (RFC 4861 section 10) -/

/-
RFC 4861, verbatim:

   Host constants:

            MAX_RTR_SOLICITATION_DELAY        1 second

            RTR_SOLICITATION_INTERVAL         4 seconds

            MAX_RTR_SOLICITATIONS             3 transmissions

   Node constants:

            MAX_MULTICAST_SOLICIT             3 transmissions

            MAX_UNICAST_SOLICIT               3 transmissions

            MAX_ANYCAST_DELAY_TIME            1 second

            MAX_NEIGHBOR_ADVERTISEMENT        3 transmissions

            REACHABLE_TIME               30,000 milliseconds

            RETRANS_TIMER                 1,000 milliseconds

            DELAY_FIRST_PROBE_TIME            5 seconds

            MIN_RANDOM_FACTOR                 .5

            MAX_RANDOM_FACTOR                 1.5
-/

/-- MAX_RTR_SOLICITATION_DELAY, 1 second. -/
def maxRtrSolicitationDelay : Nat := 1000
/-- RTR_SOLICITATION_INTERVAL, 4 seconds. -/
def rtrSolicitationInterval : Nat := 4000
/-- MAX_RTR_SOLICITATIONS, 3 transmissions. -/
def maxRtrSolicitations : Nat := 3
/-- MAX_MULTICAST_SOLICIT, 3 transmissions. -/
def maxMulticastSolicit : Nat := 3
/-- MAX_UNICAST_SOLICIT, 3 transmissions. -/
def maxUnicastSolicit : Nat := 3
/-- MAX_ANYCAST_DELAY_TIME, 1 second. -/
def maxAnycastDelayTime : Nat := 1000
/-- MAX_NEIGHBOR_ADVERTISEMENT, 3 transmissions. -/
def maxNeighborAdvertisement : Nat := 3
/-- REACHABLE_TIME, 30,000 milliseconds. -/
def reachableTimeDefault : Nat := 30000
/-- RETRANS_TIMER, 1,000 milliseconds. -/
def retransTimerDefault : Nat := 1000
/-- DELAY_FIRST_PROBE_TIME, 5 seconds. -/
def delayFirstProbeTime : Nat := 5000

/-- Two hours, the floor of RFC 4862 section 5.5.3 e). -/
def twoHours : Nat := 7200000

/-! ## The Neighbor Cache (RFC 4861 sections 5.1 and 7.3.2) -/

/-
RFC 4861, verbatim:

7.3.2.  Neighbor Cache Entry States

   A Neighbor Cache entry can be in one of five states:

      INCOMPLETE  Address resolution is being performed on the entry.
                  Specifically, a Neighbor Solicitation has been sent to
                  the solicited-node multicast address of the target,
                  but the corresponding Neighbor Advertisement has not
                  yet been received.

      REACHABLE   Positive confirmation was received within the last
                  ReachableTime milliseconds that the forward path to
                  the neighbor was functioning properly.  While
                  REACHABLE, no special action takes place as packets
                  are sent.

      STALE       More than ReachableTime milliseconds have elapsed
                  since the last positive confirmation was received that
                  the forward path was functioning properly.  While
                  stale, no action takes place until a packet is sent.

                  The STALE state is entered upon receiving an
                  unsolicited Neighbor Discovery message that updates
                  the cached link-layer address.  Receipt of such a
                  message does not confirm reachability, and entering
                  the STALE state ensures reachability is verified
                  quickly if the entry is actually being used.  However,
                  reachability is not actually verified until the entry
                  is actually used.

      DELAY       More than ReachableTime milliseconds have elapsed
                  since the last positive confirmation was received that
                  the forward path was functioning properly, and a
                  packet was sent within the last DELAY_FIRST_PROBE_TIME
                  seconds.  If no reachability confirmation is received
                  within DELAY_FIRST_PROBE_TIME seconds of entering the
                  DELAY state, send a Neighbor Solicitation and change
                  the state to PROBE.

                  The DELAY state is an optimization that gives upper-
                  layer protocols additional time to provide
                  reachability confirmation in those cases where
                  ReachableTime milliseconds have passed since the last
                  confirmation due to lack of recent traffic.  Without
                  this optimization, the opening of a TCP connection
                  after a traffic lull would initiate probes even though
                  the subsequent three-way handshake would provide a
                  reachability confirmation almost immediately.

      PROBE       A reachability confirmation is actively sought by
                  retransmitting Neighbor Solicitations every
                  RetransTimer milliseconds until a reachability
                  confirmation is received.
-/

/-- The five reachability states of a Neighbor Cache entry. -/
inductive Reach where
  | incomplete | reachable | stale | delay | probe
  deriving DecidableEq, Repr

/-- A Neighbor Cache entry: its reachability state, its link-layer address
(none only while INCOMPLETE) and its IsRouter flag (RFC 4861 section 5.1). -/
structure Entry where
  reach : Reach
  linkAddr : Option Eth.Mac
  isRouter : Bool
  deriving DecidableEq, Repr

/-- What an event makes the node do for the entry's neighbor. -/
inductive Action where
  /-- Send a Neighbor Solicitation to the target's solicited-node address
  (RFC 4861 section 7.2.2). -/
  | multicastNs
  /-- Send a unicast Neighbor Solicitation to the cached link-layer address
  (section 7.3.3). -/
  | unicastNs
  /-- Send the packets queued for the neighbor (sections 7.2.5 and 7.3.3). -/
  | sendQueued
  /-- Return ICMP destination unreachable, code 3, for each queued packet
  (section 7.2.2): each goes back to IP as the shared boundary record
  `StackBoundary.AddressUnreachable`. -/
  | addressUnreachable
  /-- Remove the neighbor from the Default Router List and make the
  Destination Cache entries using it redo next-hop determination (sections
  7.2.5 and 7.3.3). -/
  | removeRouter
  deriving DecidableEq, Repr

/-! ## The state machine summary (RFC 4861 Appendix C) -/

/-
RFC 4861, verbatim:

Appendix C: State Machine for the Reachability State

   This appendix contains a summary of the rules specified in Sections
   7.2 and 7.3.  This document does not mandate that implementations
   adhere to this model as long as their external behavior is consistent
   with that described in this document.

   When performing address resolution and Neighbor Unreachability
   Detection the following state transitions apply using the conceptual
   model:

   State           Event                   Action             New state

   -               Packet to send.        Create entry.       INCOMPLETE
                                          Send multicast NS.
                                          Start retransmit timer

   INCOMPLETE      Retransmit timeout,    Retransmit NS       INCOMPLETE
                   less than N            Start retransmit
                   retransmissions.       timer

   INCOMPLETE      Retransmit timeout,    Discard entry          -
                   N or more              Send ICMP error
                   retransmissions.

   INCOMPLETE      NA, Solicited=0,       Record link-layer      STALE
                   Override=any           address. Send queued
                                          packets.

   INCOMPLETE      NA, Solicited=1,       Record link-layer    REACHABLE
                   Override=any           address. Send queued
                                          packets.

   INCOMPLETE      NA, Solicited=any,     Update content of    unchanged
                   Override=any, No       IsRouter flag
                   Link-layer address

    -              NS, RS, Redirect             -                 -
                   No link-layer address

   !INCOMPLETE     NA, Solicited=1,        -                   REACHABLE
                   Override=0
                   Same link-layer
                   address as cached.

   !INCOMPLETE     NA, Solicited=any,     Update content of    unchanged
                   Override=any, No       IsRouter flag.
                   link-layer address

   REACHABLE       NA, Solicited=1,        -                     STALE
                   Override=0
                   Different link-layer
                   address than cached.

   STALE, PROBE    NA, Solicited=1,        -                   unchanged
   Or DELAY        Override=0
                   Different link-layer
                   address than cached.

   !INCOMPLETE     NA, Solicited=1,       Record link-layer   REACHABLE
                   Override=1             address (if
                                          different).

   !INCOMPLETE     NA, Solicited=0,        -                  unchanged
                   Override=0

   !INCOMPLETE     NA, Solicited=0,        -                  unchanged
                   Override=1
                   Same link-layer
                   address as cached.

   !INCOMPLETE     NA, Solicited=0,        Record link-layer     STALE
                   Override=1              address.
                   Different link-layer
                   address than cached.

   !INCOMPLETE     upper-layer reachability  -                 REACHABLE
                   confirmation

   REACHABLE       timeout, more than        -                   STALE
                   N seconds since
                   reachability confirm.

   STALE           Sending packet          Start delay timer     DELAY

   DELAY           Delay timeout           Send unicast NS probe PROBE
                                           Start retransmit timer

   PROBE           Retransmit timeout,     Retransmit NS         PROBE
                   less than N
                   retransmissions.

   PROBE           Retransmit timeout,     Discard entry         -
                   N or more
                   retransmissions.

   The state transitions for receiving unsolicited information other
   than Neighbor Advertisement messages apply to either the source of
   the packet (for Neighbor Solicitation, Router Solicitation, and
   Router Advertisement messages) or the target address (for Redirect
   messages) as follows:

   State           Event                   Action              New state

   -               NS, RS, RA, Redirect    Create entry.         STALE

   INCOMPLETE      NS, RS, RA, Redirect    Record link-layer     STALE
                                           address. Send queued
                                           packets.

   !INCOMPLETE     NS, RS, RA, Redirect    Update link-layer     STALE
                   Different link-layer    address
                   address than cached.

   INCOMPLETE      NS, RS No link-layer    -                   unchanged
                   address

   !INCOMPLETE     NS, RS, RA, Redirect    -                   unchanged
                   Same link-layer
                   address as cached.

Appendix D: Summary of IsRouter Rules

   This appendix presents a summary of the rules for maintaining the
   IsRouter flag as specified in this document.

   The background for these rules is that the ND messages contain,
   either implicitly or explicitly, information that indicates whether
   or not the sender (or Target Address) is a host or a router.  The
   following assumptions are used:
-/

/-- What learning a link-layer address does besides changing the entry:
an entry that was INCOMPLETE and now has a link-layer address sends its
queued packets (Appendix C: "INCOMPLETE  NS, RS, RA, Redirect  Record
link-layer address. Send queued packets."). -/
def released (before after : Option Entry) : List Action :=
  match before, after with
  | some b, some a => if b.reach = .incomplete ∧ a.linkAddr.isSome then [.sendQueued] else []
  | _, _ => []

/-! ## Receipt of Neighbor Solicitations (RFC 4861 sections 7.2 and 7.2.3) -/

/-
RFC 4861, verbatim:

   It is possible that a host may receive a solicitation, a router
   advertisement, or a Redirect message without a link-layer address
   option included.  These messages MUST NOT create or update neighbor
   cache entries, except with respect to the IsRouter flag as specified
   in Sections 6.3.4 and 7.2.5.  If a Neighbor Cache entry does not
   exist for the source of such a message, Address Resolution will be
   required before unicast communications with that address can begin.
   This is particularly relevant for unicast responses to solicitations
   where an additional packet exchange is required for advertisement
   delivery.
-/

/-
RFC 4861, verbatim:

7.2.3.  Receipt of Neighbor Solicitations

   A valid Neighbor Solicitation that does not meet any of the following
   requirements MUST be silently discarded:

    - The Target Address is a "valid" unicast or anycast address
      assigned to the receiving interface [ADDRCONF],

    - The Target Address is a unicast or anycast address for which the
      node is offering proxy service, or

    - The Target Address is a "tentative" address on which Duplicate
      Address Detection is being performed [ADDRCONF].

   If the Target Address is tentative, the Neighbor Solicitation should
   be processed as described in [ADDRCONF].  Otherwise, the following
   description applies.  If the Source Address is not the unspecified
   address and, on link layers that have addresses, the solicitation
   includes a Source Link-Layer Address option, then the recipient
   SHOULD create or update the Neighbor Cache entry for the IP Source
   Address of the solicitation.  If an entry does not already exist, the
   node SHOULD create a new one and set its reachability state to STALE
   as specified in Section 7.3.3.  If an entry already exists, and the
   cached link-layer address differs from the one in the received Source
   Link-Layer option, the cached address should be replaced by the
   received address, and the entry's reachability state MUST be set to
   STALE.

   If a Neighbor Cache entry is created, the IsRouter flag SHOULD be set
   to FALSE.  This will be the case even if the Neighbor Solicitation is
   sent by a router since the Neighbor Solicitation messages do not
   contain an indication of whether or not the sender is a router.  In
   the event that the sender is a router, subsequent Neighbor
   Advertisement or Router Advertisement messages will set the correct
   IsRouter value.  If a Neighbor Cache entry already exists, its
   IsRouter flag MUST NOT be modified.

   If the Source Address is the unspecified address, the node MUST NOT
   create or update the Neighbor Cache entry.

   After any updates to the Neighbor Cache, the node sends a Neighbor
   Advertisement response as described in the next section.
-/

/-- The effect of a valid Neighbor Solicitation from `source`, whose target
is assigned (not tentative), on the entry for `source`, with the
solicitation's Source Link-Layer Address `slla`. -/
def nsLearn (source : Ip6) (slla : Option Eth.Mac) (e : Option Entry) : Option Entry :=
  if source = unspecified then e else
  match slla, e with
  | none, e => e
  | some m, none => some ⟨.stale, some m, false⟩
  | some m, some en =>
    if en.linkAddr = some m then some en else some { en with reach := .stale, linkAddr := some m }

/-! ## Sending solicited Neighbor Advertisements (RFC 4861 section 7.2.4) -/

/-
RFC 4861, verbatim:

7.2.4.  Sending Solicited Neighbor Advertisements

   A node sends a Neighbor Advertisement in response to a valid Neighbor
   Solicitation targeting one of the node's assigned addresses.  The
   Target Address of the advertisement is copied from the Target Address
   of the solicitation.  If the solicitation's IP Destination Address is
   not a multicast address, the Target Link-Layer Address option MAY be
   omitted; the neighboring node's cached value must already be current
   in order for the solicitation to have been received.  If the
   solicitation's IP Destination Address is a multicast address, the
   Target Link-Layer option MUST be included in the advertisement.
   Furthermore, if the node is a router, it MUST set the Router flag to
   one; otherwise, it MUST set the flag to zero.

   If the Target Address is either an anycast address or a unicast
   address for which the node is providing proxy service, or the Target
   Link-Layer Address option is not included, the Override flag SHOULD
   be set to zero.  Otherwise, the Override flag SHOULD be set to one.
   Proper setting of the Override flag ensures that nodes give
   preference to non-proxy advertisements, even when received after
   proxy advertisements, and also ensures that the first advertisement
   for an anycast address "wins".

   If the source of the solicitation is the unspecified address, the
   node MUST set the Solicited flag to zero and multicast the
   advertisement to the all-nodes address.  Otherwise, the node MUST set
   the Solicited flag to one and unicast the advertisement to the Source
   Address of the solicitation.

   If the Target Address is an anycast address, the sender SHOULD delay
   sending a response for a random time between 0 and
   MAX_ANYCAST_DELAY_TIME seconds.

   Because unicast Neighbor Solicitations are not required to include a
   Source Link-Layer Address, it is possible that a node sending a
   solicited Neighbor Advertisement does not have a corresponding link-
   layer address for its neighbor in its Neighbor Cache.  In such
   situations, a node will first have to use Neighbor Discovery to
   determine the link-layer address of its neighbor (i.e., send out a
   multicast Neighbor Solicitation).
-/

/-- The advertisement a node sends for a valid Neighbor Solicitation from
`source` to `destination` targeting `target`, by a node that is a router
or not, with link-layer address `mac`. `anycast` and `proxied` say whether
the target is an anycast address or one the node proxies for. The Target
Link-Layer Address option is included (`some mac`) when the solicitation
went to a multicast address, and may be included otherwise
(`includeTlla`). -/
structure Reply where
  destination : Ip6
  router : Bool
  solicited : Bool
  override : Bool
  target : Ip6
  tlla : Option Eth.Mac
  deriving DecidableEq, Repr

def naReply (isRouter : Bool) (mac : Eth.Mac) (source destination target : Ip6)
    (anycast proxied includeTlla : Bool) : Reply :=
  let tlla := if isMulticast destination || includeTlla then some mac else none
  { destination := if source = unspecified then allNodes else source
    router := isRouter
    solicited := !(source = unspecified)
    override := !(anycast || proxied || tlla.isNone)
    target
    tlla }

/-- A node's sends answer its received solicitations: there is an injective
pairing matching each valid Neighbor Solicitation received at time `t` whose
target is an assigned, non-tentative address to a distinct advertisement
`naReply` gives, sent at a time `t'` no earlier than `t` and, for an anycast
or proxied target, at most MAX_ANYCAST_DELAY_TIME later. `received` lists the
solicitations with their fields; `sent` the advertisements sent, with their
times. Note that `naReply` implements RFC 4861 section 7.2.4's recommended
Override flag setting (`SHOULD` be 0 for anycast/no-TLLA, 1 otherwise;
`MUST` be 0 for proxy in section 7.2.8). -/
def Answers (isRouter : Bool) (mac : Eth.Mac) (anycast proxied : Ip6 → Bool)
    (received : List (Nat × Ip6 × Ip6 × Ip6)) (sent : List (Nat × Reply)) : Prop :=
  ∃ f : Fin received.length → Fin sent.length, Function.Injective f ∧
    ∀ i : Fin received.length,
      let r := received[i]
      let s := sent[f i]
      r.1 ≤ s.1
      ∧ (anycast r.2.2.2 || proxied r.2.2.2 → s.1 ≤ r.1 + maxAnycastDelayTime)
      ∧ ∃ includeTlla, s.2 = naReply isRouter mac r.2.1 r.2.2.1 r.2.2.2
          (anycast r.2.2.2) (proxied r.2.2.2) includeTlla

/-! ## Receipt of Neighbor Advertisements (RFC 4861 sections 7.2.5 and 7.3.3) -/

/-
RFC 4861, verbatim:

7.2.5.  Receipt of Neighbor Advertisements

   When a valid Neighbor Advertisement is received (either solicited or
   unsolicited), the Neighbor Cache is searched for the target's entry.
   If no entry exists, the advertisement SHOULD be silently discarded.
   There is no need to create an entry if none exists, since the
   recipient has apparently not initiated any communication with the
   target.

   Once the appropriate Neighbor Cache entry has been located, the
   specific actions taken depend on the state of the Neighbor Cache
   entry, the flags in the advertisement, and the actual link-layer
   address supplied.

   If the target's Neighbor Cache entry is in the INCOMPLETE state when
   the advertisement is received, one of two things happens.  If the
   link layer has addresses and no Target Link-Layer Address option is
   included, the receiving node SHOULD silently discard the received
   advertisement.  Otherwise, the receiving node performs the following
   steps:

   - It records the link-layer address in the Neighbor Cache entry.

   - If the advertisement's Solicited flag is set, the state of the
     entry is set to REACHABLE; otherwise, it is set to STALE.

   - It sets the IsRouter flag in the cache entry based on the Router
     flag in the received advertisement.

   - It sends any packets queued for the neighbor awaiting address
     resolution.

   Note that the Override flag is ignored if the entry is in the
   INCOMPLETE state.

   If the target's Neighbor Cache entry is in any state other than
   INCOMPLETE when the advertisement is received, the following actions
   take place:

   I.  If the Override flag is clear and the supplied link-layer address
       differs from that in the cache, then one of two actions takes
       place:
       a. If the state of the entry is REACHABLE, set it to STALE, but
          do not update the entry in any other way.
       b. Otherwise, the received advertisement should be ignored and
          MUST NOT update the cache.

   II. If the Override flag is set, or the supplied link-layer address
       is the same as that in the cache, or no Target Link-Layer Address
       option was supplied, the received advertisement MUST update the
       Neighbor Cache entry as follows:

       - The link-layer address in the Target Link-Layer Address option
         MUST be inserted in the cache (if one is supplied and differs
         from the already recorded address).

       - If the Solicited flag is set, the state of the entry MUST be
         set to REACHABLE.  If the Solicited flag is zero and the link-
         layer address was updated with a different address, the state
         MUST be set to STALE.  Otherwise, the entry's state remains
         unchanged.

         An advertisement's Solicited flag should only be set if the
         advertisement is a response to a Neighbor Solicitation.
         Because Neighbor Unreachability Detection Solicitations are
         sent to the cached link-layer address, receipt of a solicited
         advertisement indicates that the forward path is working.
         Receipt of an unsolicited advertisement, however, may indicate
         that a neighbor has urgent information to announce (e.g., a

         changed link-layer address).  If the urgent information
         indicates a change from what a node is currently using, the
         node should verify the reachability of the (new) path when it
         sends the next packet.  There is no need to update the state
         for unsolicited advertisements that do not change the contents
         of the cache.

       - The IsRouter flag in the cache entry MUST be set based on the
         Router flag in the received advertisement.  In those cases
         where the IsRouter flag changes from TRUE to FALSE as a result
         of this update, the node MUST remove that router from the
         Default Router List and update the Destination Cache entries
         for all destinations using that neighbor as a router as
         specified in Section 7.3.3.  This is needed to detect when a
         node that is used as a router stops forwarding packets due to
         being configured as a host.

   The above rules ensure that the cache is updated either when the
   Neighbor Advertisement takes precedence (i.e., the Override flag is
   set) or when the Neighbor Advertisement refers to the same link-layer
   address that is currently recorded in the cache.  If none of the
   above apply, the advertisement prompts future Neighbor Unreachability
   Detection (if it is not already in progress) by changing the state in
   the cache entry.
-/

/-
RFC 4861, verbatim:

   To properly detect the case where a router switches from being a
   router to being a host (e.g., if its IP forwarding capability is
   turned off by system management), a node MUST compare the Router flag
   field in all received Neighbor Advertisement messages with the
   IsRouter flag recorded in the Neighbor Cache entry.  When a node
   detects that a neighbor has changed from being a router to being a
   host, the node MUST remove that router from the Default Router List
   and update the Destination Cache as described in Section 6.3.5.  Note
   that a router may not be listed in the Default Router List, even
   though a Destination Cache entry is using it (e.g., a host was
   redirected to it).  In such cases, all Destination Cache entries that
   reference the (former) router must perform next-hop determination
   again before using the entry.
-/

/-- The effect of a valid Neighbor Advertisement with flags R, S and O and
Target Link-Layer Address `tlla` on the target's entry, with what the node
then does (RFC 4861 section 7.2.5):
* If `INCOMPLETE` with no TLLA on a link layer with addresses (Ethernet),
  silently discard the advertisement without updating the entry or emitting
  actions (section 7.2.5: "SHOULD silently discard").
* Rule I (`!override && changed`): set `REACHABLE` to `STALE` and "do not
  update the entry in any other way" (I.a) / "MUST NOT update the cache"
  (I.b), so `isRouter` is not updated and `Action.removeRouter` is not emitted.
* Updating cases (`INCOMPLETE` with TLLA, and Rule II): update `isRouter` to
  `router`, and "In those cases where the IsRouter flag changes from TRUE to
  FALSE as a result of this update", emit `Action.removeRouter` (section 7.2.5
  Rule II and section 7.3.3). -/
def naUpdate (router solicited override : Bool) (tlla : Option Eth.Mac) :
    Option Entry → Option Entry × List Action
  | none => (none, [])
  | some en =>
    let demoted := if en.isRouter && !router then [Action.removeRouter] else []
    match en.reach with
    | .incomplete =>
      match tlla with
      | none => (some en, [])
      | some m =>
        (some ⟨if solicited then .reachable else .stale, some m, router⟩,
          demoted ++ [.sendQueued])
    | _ =>
      let changed := tlla.isSome && tlla != en.linkAddr
      if !override && changed then
        (some (if en.reach = .reachable then { en with reach := .stale } else en), [])
      else
        (some { reach := if solicited then .reachable else if changed then .stale else en.reach
                linkAddr := tlla.or en.linkAddr
                isRouter := router }, demoted)

/-! ## Neighbor Unreachability Detection (RFC 4861 sections 7.2.2 and 7.3) -/

/-
RFC 4861, verbatim:

7.2.2.  Sending Neighbor Solicitations

   When a node has a unicast packet to send to a neighbor, but does not
   know the neighbor's link-layer address, it performs address
   resolution.  For multicast-capable interfaces, this entails creating
   a Neighbor Cache entry in the INCOMPLETE state and transmitting a
   Neighbor Solicitation message targeted at the neighbor.  The
   solicitation is sent to the solicited-node multicast address
   corresponding to the target address.

   If the source address of the packet prompting the solicitation is the
   same as one of the addresses assigned to the outgoing interface, that
   address SHOULD be placed in the IP Source Address of the outgoing
   solicitation.  Otherwise, any one of the addresses assigned to the
   interface should be used.  Using the prompting packet's source
   address when possible ensures that the recipient of the Neighbor

   Solicitation installs in its Neighbor Cache the IP address that is
   highly likely to be used in subsequent return traffic belonging to
   the prompting packet's "connection".

   If the solicitation is being sent to a solicited-node multicast
   address, the sender MUST include its link-layer address (if it has
   one) as a Source Link-Layer Address option.  Otherwise, the sender
   SHOULD include its link-layer address (if it has one) as a Source
   Link-Layer Address option.  Including the source link-layer address
   in a multicast solicitation is required to give the target an address
   to which it can send the Neighbor Advertisement.  On unicast
   solicitations, an implementation MAY omit the Source Link-Layer
   Address option.  The assumption here is that if the sender has a
   peer's link-layer address in its cache, there is a high probability
   that the peer will also have an entry in its cache for the sender.
   Consequently, it need not be sent.

   While waiting for address resolution to complete, the sender MUST,
   for each neighbor, retain a small queue of packets waiting for
   address resolution to complete.  The queue MUST hold at least one
   packet, and MAY contain more.  However, the number of queued packets
   per neighbor SHOULD be limited to some small value.  When a queue
   overflows, the new arrival SHOULD replace the oldest entry.  Once
   address resolution completes, the node transmits any queued packets.

   While awaiting a response, the sender SHOULD retransmit Neighbor
   Solicitation messages approximately every RetransTimer milliseconds,
   even in the absence of additional traffic to the neighbor.
   Retransmissions MUST be rate-limited to at most one solicitation per
   neighbor every RetransTimer milliseconds.

   If no Neighbor Advertisement is received after MAX_MULTICAST_SOLICIT
   solicitations, address resolution has failed.  The sender MUST return
   ICMP destination unreachable indications with code 3 (Address
   Unreachable) for each packet queued awaiting address resolution.
-/

/-
RFC 4861, verbatim:

   The receipt of a solicited Neighbor Advertisement serves as
   reachability confirmation, since advertisements with the Solicited
   flag set to one are sent only in response to a Neighbor Solicitation.

   Receipt of other Neighbor Discovery messages, such as Router
   Advertisements and Neighbor Advertisement with the Solicited flag set
   to zero, MUST NOT be treated as a reachability confirmation.  Receipt
-/

/-
RFC 4861, verbatim:

7.3.3.  Node Behavior

   Neighbor Unreachability Detection operates in parallel with the
   sending of packets to a neighbor.  While reasserting a neighbor's
   reachability, a node continues sending packets to that neighbor using
   the cached link-layer address.  If no traffic is sent to a neighbor,
   no probes are sent.

   When a node needs to perform address resolution on a neighboring
   address, it creates an entry in the INCOMPLETE state and initiates
   address resolution as specified in Section 7.2.  If address
   resolution fails, the entry SHOULD be deleted, so that subsequent
   traffic to that neighbor invokes the next-hop determination procedure
   again.  Invoking next-hop determination at this point ensures that
   alternate default routers are tried.

   When a reachability confirmation is received (either through upper-
   layer advice or a solicited Neighbor Advertisement), an entry's state
   changes to REACHABLE.  The one exception is that upper-layer advice
   has no effect on entries in the INCOMPLETE state (e.g., for which no
   link-layer address is cached).

   When ReachableTime milliseconds have passed since receipt of the last
   reachability confirmation for a neighbor, the Neighbor Cache entry's
   state changes from REACHABLE to STALE.

      Note: An implementation may actually defer changing the state from
      REACHABLE to STALE until a packet is sent to the neighbor, i.e.,
      there need not be an explicit timeout event associated with the
      expiration of ReachableTime.

   The first time a node sends a packet to a neighbor whose entry is
   STALE, the sender changes the state to DELAY and sets a timer to
   expire in DELAY_FIRST_PROBE_TIME seconds.  If the entry is still in
   the DELAY state when the timer expires, the entry's state changes to
   PROBE.  If reachability confirmation is received, the entry's state
   changes to REACHABLE.

   Upon entering the PROBE state, a node sends a unicast Neighbor
   Solicitation message to the neighbor using the cached link-layer
   address.  While in the PROBE state, a node retransmits Neighbor
   Solicitation messages every RetransTimer milliseconds until
   reachability confirmation is obtained.  Probes are retransmitted even
   if no additional packets are sent to the neighbor.  If no response is
   received after waiting RetransTimer milliseconds after sending the
   MAX_UNICAST_SOLICIT solicitations, retransmissions cease and the
   entry SHOULD be deleted.  Subsequent traffic to that neighbor will
   recreate the entry and perform address resolution again.

   Note that all Neighbor Solicitations are rate-limited on a per-
   neighbor basis.  A node MUST NOT send Neighbor Solicitations to the
   same neighbor more frequently than once every RetransTimer
   milliseconds.

-/

/-
RFC 4861, verbatim:

   In some cases, link-specific information may indicate that a path to
   a neighbor has failed (e.g., the resetting of a virtual circuit).  In
   such cases, link-specific information may be used to purge Neighbor
   Cache entries before the Neighbor Unreachability Detection would do
   so.  However, link-specific information MUST NOT be used to confirm
   the reachability of a neighbor; such information does not provide
   end-to-end confirmation between neighboring IP layers.
-/

/-- The events of section 7.3.3 and Appendix C for one neighbor. `send` is
a unicast packet to send to it; `retransTimeout n` a retransmit timer that
expires after `n` solicitations have been sent. -/
inductive Event where
  /-- A unicast packet to send. `router` is the IsRouter value a created
  entry gets: what the node knows of the neighbor (the Default Router List,
  a Redirect); RFC 4861 does not fix it for an entry address resolution
  creates. -/
  | send (router : Bool)
  | upperConfirm
  | reachableTimeout
  | delayTimeout
  | retransTimeout (sent : Nat)
  | linkFailure
  deriving DecidableEq, Repr

/-- The effect of an event on the entry, with what the node does
(sections 7.2.2, 7.3.1 and 7.3.3, summarised in Appendix C). Address
resolution and probing fail after MAX_MULTICAST_SOLICIT and
MAX_UNICAST_SOLICIT solicitations: the entry is deleted. Link-specific
failure information may purge the entry and never confirms reachability. -/
def nudStep : Option Entry → Event → Option Entry × List Action
  | none, .send router => (some ⟨.incomplete, none, router⟩, [.multicastNs])
  | none, _ => (none, [])
  | some en, .send _ =>
    if en.reach = .stale then (some { en with reach := .delay }, []) else (some en, [])
  | some en, .upperConfirm =>
    if en.reach = .incomplete then (some en, []) else (some { en with reach := .reachable }, [])
  | some en, .reachableTimeout =>
    if en.reach = .reachable then (some { en with reach := .stale }, []) else (some en, [])
  | some en, .delayTimeout =>
    if en.reach = .delay then (some { en with reach := .probe }, [.unicastNs]) else (some en, [])
  | some en, .retransTimeout n =>
    match en.reach with
    | .incomplete =>
      if n < maxMulticastSolicit then (some en, [.multicastNs]) else (none, [.addressUnreachable])
    | .probe => if n < maxUnicastSolicit then (some en, [.unicastNs]) else (none, [])
    | _ => (some en, [])
  | some _, .linkFailure => (none, [])

/-- The event a reachability confirmation from above is, for the entry of
`c.neighbor`: the shared boundary record `StackBoundary.Confirm` is the
upper-layer hint of RFC 4861 7.3.1, "hints from upper-layer protocols that
indicate a connection is making "forward progress"". -/
def Confirm.event (_c : StackBoundary.Confirm) : Event := .upperConfirm

/-- When the timer events of section 7.3.3 may happen for one entry, with
`since` the time the timer was set: the last reachability confirmation for a
REACHABLE entry, the entry's move to DELAY, or the last Neighbor Solicitation
sent for an INCOMPLETE or PROBE entry. The section's text, verbatim (quoted
in full above):

   When ReachableTime milliseconds have passed since receipt of the last
   reachability confirmation for a neighbor, the Neighbor Cache entry's
   state changes from REACHABLE to STALE.

   The first time a node sends a packet to a neighbor whose entry is
   STALE, the sender changes the state to DELAY and sets a timer to
   expire in DELAY_FIRST_PROBE_TIME seconds.

   If no response is received after waiting RetransTimer milliseconds after
   sending the MAX_UNICAST_SOLICIT solicitations, retransmissions cease and
   the entry SHOULD be deleted.

and section 7.2.2: "While awaiting a response, the sender SHOULD retransmit
Neighbor Solicitation messages approximately every RetransTimer
milliseconds". Each timer runs out no earlier than its time; the other
events are not timers. -/
def TimerAfter (reachableTime retransTimer since : Nat) : Event → Nat → Prop
  | .reachableTimeout, t => since + reachableTime ≤ t
  | .delayTimeout, t => since + delayFirstProbeTime ≤ t
  | .retransTimeout _, t => since + retransTimer ≤ t
  | _, _ => True

/-- What the node may do on an event: what `nudStep` says, or, on
link-specific failure information, nothing, since such information "may be
used to purge Neighbor Cache entries" (a MAY). -/
def NudAllows (e : Option Entry) (ev : Event) (r : Option Entry × List Action) : Prop :=
  r = nudStep e ev ∨ (ev = .linkFailure ∧ r = (e, []))

/-- The queue of packets awaiting resolution "MUST hold at least one
packet"; a node keeps at most `capacity` and "the new arrival SHOULD replace
the oldest entry". -/
def QueueCapacity (capacity : Nat) : Prop := 1 ≤ capacity

def enqueue {α : Type} (capacity : Nat) (q : List α) (p : α) : List α :=
  (q ++ [p]).drop ((q ++ [p]).length - capacity)

/-- The source of a solicitation: the prompting packet's source when it is
assigned to the interface, otherwise any assigned address. -/
def solicitationSource (assigned : Ip6 → Bool) (prompt chosen : Ip6) : Prop :=
  assigned chosen ∧ (assigned prompt → chosen = prompt)

/-- The times at which solicitations are sent to one neighbor: no two within
RetransTimer milliseconds ("A node MUST NOT send Neighbor Solicitations to
the same neighbor more frequently than once every RetransTimer
milliseconds"). -/
def NsSpacing (retransTimer : Nat) (times : List Nat) : Prop :=
  times.Pairwise fun a b => a + retransTimer ≤ b

/-! ## Unsolicited Neighbor Advertisements (RFC 4861 section 7.2.6) -/

/-
RFC 4861, verbatim:

7.2.6.  Sending Unsolicited Neighbor Advertisements

   In some cases, a node may be able to determine that its link-layer
   address has changed (e.g., hot-swap of an interface card) and may
   wish to inform its neighbors of the new link-layer address quickly.
   In such cases, a node MAY send up to MAX_NEIGHBOR_ADVERTISEMENT
   unsolicited Neighbor Advertisement messages to the all-nodes
   multicast address.  These advertisements MUST be separated by at
   least RetransTimer seconds.

   The Target Address field in the unsolicited advertisement is set to
   an IP address of the interface, and the Target Link-Layer Address
   option is filled with the new link-layer address.  The Solicited flag
   MUST be set to zero, in order to avoid confusing the Neighbor
   Unreachability Detection algorithm.  If the node is a router, it MUST
   set the Router flag to one; otherwise, it MUST set it to zero.  The
   Override flag MAY be set to either zero or one.  In either case,
   neighboring nodes will immediately change the state of their Neighbor
   Cache entries for the Target Address to STALE, prompting them to
   verify the path for reachability.  If the Override flag is set to
   one, neighboring nodes will install the new link-layer address in
   their caches.  Otherwise, they will ignore the new link-layer
   address, choosing instead to probe the cached address.
-/

/-
RFC 4861 sections 6.3.2 and 10, verbatim (note: RFC 4861 Verified Erratum 2046
corrects "RetransTimer seconds" in section 7.2.6 above to "RetransTimer
milliseconds", matching sections 6.3.2 and 10):

   RetransTimer   The time between retransmitted Neighbor Solicitation
                  messages.  Used by address resolution and the Neighbor
                  Unreachability Detection algorithm (see Sections 7.2
                  and 7.3).

                  Default: RETRANS_TIMER milliseconds

   Protocol Constants (section 10):

            RETRANS_TIMER                 1,000 milliseconds
-/

/-- The times of a node's unsolicited advertisements for one target after a
link-layer address change: at most MAX_NEIGHBOR_ADVERTISEMENT, each at least
RetransTimer milliseconds after the one before (RFC 4861 section 7.2.6 with
Verified Erratum 2046, sections 6.3.2 and 10). Each is sent to all-nodes with
Solicited zero and Router per role (`Link.Nd.Encodes`). -/
def UnsolicitedNaTimes (retransTimer : Nat) (times : List Nat) : Prop :=
  times.length ≤ maxNeighborAdvertisement ∧ times.Pairwise fun a b => a + retransTimer ≤ b

/-! ## Response delays and Router Advertisement spacing (RFC 4861 sections 6.2.6, 7.2.4 and 10) -/

/-
RFC 4861, verbatim:

   Router constants:

            MIN_DELAY_BETWEEN_RAS             3 seconds

            MAX_RA_DELAY_TIME                 .5 seconds

6.2.6.  Processing Router Solicitations

   In all cases, Router Advertisements sent in response to a Router
   Solicitation MUST be delayed by a random time between 0 and
   MAX_RA_DELAY_TIME seconds. (If a single advertisement is sent in
   response to multiple solicitations, the delay is relative to the
   first solicitation.)  In addition, consecutive Router Advertisements
   sent to the all-nodes multicast address MUST be rate limited to no
   more than one advertisement every MIN_DELAY_BETWEEN_RAS seconds.

   Note that a router is permitted to send multicast Router
   Advertisements more frequently than indicated by the
   MinRtrAdvInterval configuration variable so long as the more frequent
   advertisements are responses to Router Solicitations.  In all cases,
   however, unsolicited multicast advertisements MUST NOT be sent more
   frequently than indicated by MinRtrAdvInterval.

7.2.4.  Sending Solicited Neighbor Advertisements

   If the Target Address is an anycast address, the sender SHOULD delay
   sending a response for a random time between 0 and
   MAX_ANYCAST_DELAY_TIME seconds.
-/

/-- MIN_DELAY_BETWEEN_RAS, 3 seconds. -/
def minDelayBetweenRas : Nat := 3000
/-- MAX_RA_DELAY_TIME, .5 seconds. -/
def maxRaDelayTime : Nat := 500

/-- Section 6.2.6: a Router Advertisement answering Router Solicitations is
sent `delay` after the first of them (`firstRs`) or later, where `delay` is
the random time drawn for it, between 0 and MAX_RA_DELAY_TIME. The section's
own processing may push the advertisement later still, to keep the
multicast rate limit (`MulticastRaSpacing`). -/
def SolicitedRaDelay (firstRs delay sent : Nat) : Prop :=
  delay ≤ maxRaDelayTime ∧ firstRs + delay ≤ sent

/-- Section 6.2.6: the send times of an interface's Router Advertisements to
the all-nodes multicast address, solicited or not, in order: consecutive ones
at least MIN_DELAY_BETWEEN_RAS apart. -/
def MulticastRaSpacing (times : List Nat) : Prop :=
  times.Pairwise fun a b => a + minDelayBetweenRas ≤ b

/-- Section 6.2.6: the send times of an interface's unsolicited multicast
Router Advertisements, in order: never more frequent than MinRtrAdvInterval
(in seconds, section 6.2.1). -/
def UnsolicitedRaSpacing (minRtrAdvInterval : Nat) (times : List Nat) : Prop :=
  times.Pairwise fun a b => a + 1000 * minRtrAdvInterval ≤ b

/-- Section 7.2.4, a SHOULD: an advertisement answering a solicitation for an
anycast target is sent `delay` after the solicitation (`ns`) or later, where
`delay` is the random time drawn for it, between 0 and
MAX_ANYCAST_DELAY_TIME. -/
def AnycastNaDelayRecommended (ns delay sent : Nat) : Prop :=
  delay ≤ maxAnycastDelayTime ∧ ns + delay ≤ sent

example : MulticastRaSpacing [0, 3000, 7000] := by unfold MulticastRaSpacing; decide
example : ¬ MulticastRaSpacing [0, 1000] := by unfold MulticastRaSpacing; decide
example : SolicitedRaDelay 100 400 500 := by unfold SolicitedRaDelay; decide
example : ¬ SolicitedRaDelay 100 600 700 := by unfold SolicitedRaDelay; decide

/-! ## Router Advertisements (RFC 4861 sections 6.3.2, 6.3.4 and 6.3.5) -/

/-
RFC 4861, verbatim:

        ReachableTime  The time a neighbor is considered reachable after
                       receiving a reachability confirmation.

                       This value should be a uniformly distributed
                       random value between MIN_RANDOM_FACTOR and
                       MAX_RANDOM_FACTOR times BaseReachableTime
                       milliseconds.  A new random value should be
                       calculated when BaseReachableTime changes (due to
                       Router Advertisements) or at least every few
                       hours even if no Router Advertisements are
                       received.

        RetransTimer   The time between retransmissions of Neighbor
                       Solicitation messages to a neighbor when
                       resolving the address or when probing the
                       reachability of a neighbor.

                       Default: RETRANS_TIMER milliseconds
-/

/-
RFC 4861, verbatim:

6.3.4.  Processing Received Router Advertisements

   When multiple routers are present, the information advertised
   collectively by all routers may be a superset of the information
   contained in a single Router Advertisement.  Moreover, information
   may also be obtained through other dynamic means like DHCPv6.  Hosts
   accept the union of all received information; the receipt of a Router
   Advertisement MUST NOT invalidate all information received in a
   previous advertisement or from another source.  However, when
   received information for a specific parameter (e.g., Link MTU) or
   option (e.g., Lifetime on a specific Prefix) differs from information
   received earlier, and the parameter/option can only have one value,
   the most recently received information is considered authoritative.

   A Router Advertisement field (e.g., Cur Hop Limit, Reachable Time,
   and Retrans Timer) may contain a value denoting that it is
   unspecified.  In such cases, the parameter should be ignored and the
   host should continue using whatever value it is already using.  In
   particular, a host MUST NOT interpret the unspecified value as
   meaning change back to the default value that was in use before the
   first Router Advertisement was received.  This rule prevents hosts
   from continually changing an internal variable when one router
   advertises a specific value, but other routers advertise the
   unspecified value.

   On receipt of a valid Router Advertisement, a host extracts the
   source address of the packet and does the following:

      - If the address is not already present in the host's Default
        Router List, and the advertisement's Router Lifetime is non-
        zero, create a new entry in the list, and initialize its
        invalidation timer value from the advertisement's Router
        Lifetime field.

      - If the address is already present in the host's Default Router
        List as a result of a previously received advertisement, reset
        its invalidation timer to the Router Lifetime value in the newly
        received advertisement.

      - If the address is already present in the host's Default Router
        List and the received Router Lifetime value is zero, immediately
        time-out the entry as specified in Section 6.3.5.

   To limit the storage needed for the Default Router List, a host MAY
   choose not to store all of the router addresses discovered via
   advertisements.  However, a host MUST retain at least two router
   addresses and SHOULD retain more.  Default router selections are made
   whenever communication to a destination appears to be failing.  Thus,

   the more routers on the list, the more likely an alternative working
   router can be found quickly (e.g., without having to wait for the
   next advertisement to arrive).

   If the received Cur Hop Limit value is non-zero, the host SHOULD set
   its CurHopLimit variable to the received value.

   If the received Reachable Time value is non-zero, the host SHOULD set
   its BaseReachableTime variable to the received value.  If the new
   value differs from the previous value, the host SHOULD re-compute a
   new random ReachableTime value.  ReachableTime is computed as a
   uniformly distributed random value between MIN_RANDOM_FACTOR and
   MAX_RANDOM_FACTOR times the BaseReachableTime.  Using a random
   component eliminates the possibility that Neighbor Unreachability
   Detection messages will synchronize with each other.

   In most cases, the advertised Reachable Time value will be the same
   in consecutive Router Advertisements, and a host's BaseReachableTime
   rarely changes.  In such cases, an implementation SHOULD ensure that
   a new random value gets re-computed at least once every few hours.

   The RetransTimer variable SHOULD be copied from the Retrans Timer
   field, if the received value is non-zero.

   After extracting information from the fixed part of the Router
   Advertisement message, the advertisement is scanned for valid
   options.  If the advertisement contains a Source Link-Layer Address
   option, the link-layer address SHOULD be recorded in the Neighbor
   Cache entry for the router (creating an entry if necessary) and the
   IsRouter flag in the Neighbor Cache entry MUST be set to TRUE.  If no
   Source Link-Layer Address is included, but a corresponding Neighbor
   Cache entry exists, its IsRouter flag MUST be set to TRUE.  The
   IsRouter flag is used by Neighbor Unreachability Detection to
   determine when a router changes to being a host (i.e., no longer
   capable of forwarding packets).  If a Neighbor Cache entry is created
   for the router, its reachability state MUST be set to STALE as
   specified in Section 7.3.3.  If a cache entry already exists and is
   updated with a different link-layer address, the reachability state
   MUST also be set to STALE.

   If the MTU option is present, hosts SHOULD copy the option's value
   into LinkMTU so long as the value is greater than or equal to the
   minimum link MTU [IPv6] and does not exceed the maximum LinkMTU value
   specified in the link-type-specific document (e.g., [IPv6-ETHER]).
-/

/-
RFC 4861, verbatim:

6.3.5.  Timing out Prefixes and Default Routers

   Whenever the invalidation timer expires for a Prefix List entry, that
   entry is discarded.  No existing Destination Cache entries need be
   updated, however.  Should a reachability problem arise with an
   existing Neighbor Cache entry, Neighbor Unreachability Detection will
   perform any needed recovery.

   Whenever the Lifetime of an entry in the Default Router List expires,
   that entry is discarded.  When removing a router from the Default
   Router list, the node MUST update the Destination Cache in such a way
   that all entries using the router perform next-hop determination
   again rather than continue sending traffic to the (deleted) router.
-/

/-- ReachableTime `t` is between MIN_RANDOM_FACTOR (0.5) and
MAX_RANDOM_FACTOR (1.5) times BaseReachableTime `base`. -/
def ReachableTimeOk (base t : Nat) : Prop := base ≤ 2 * t ∧ 2 * t ≤ 3 * base

/-- A host's variables (section 6.3.2). -/
structure Variables where
  linkMtu : Nat
  curHopLimit : Nat
  baseReachableTime : Nat
  reachableTime : Nat
  retransTimer : Nat
  deriving DecidableEq, Repr

/-- What the link hands IP of its variables, whenever either changes: the
shared boundary record `StackBoundary.LinkParameters`, LinkMTU and CurHopLimit
(RFC 4861 6.3.2, 6.3.4). The Prefix List, the Default Router List and the
other variables stay in the link. -/
def Variables.parameters (v : Variables) : StackBoundary.LinkParameters :=
  ⟨v.linkMtu, v.curHopLimit⟩

/-- The variables after a valid Router Advertisement with Cur Hop Limit
`hop`, Reachable Time `reachable`, Retrans Timer `retrans` (each zero when
unspecified) and MTU options `mtus`, on a link whose largest LinkMTU is
`maxMtu`, with `sample` the new random ReachableTime when BaseReachableTime
changes (it must meet `ReachableTimeOk`). Unspecified values keep the
current value. Each MTU option is processed in order, the most recent
authoritative. -/
def raVariables (v : Variables) (hop reachable retrans : Nat) (mtus : List Nat)
    (maxMtu sample : Nat) : Variables :=
  let base := if reachable = 0 then v.baseReachableTime else reachable
  { linkMtu := mtus.foldl (fun m x => if minLinkMtu ≤ x ∧ x ≤ maxMtu then x else m) v.linkMtu
    curHopLimit := if hop = 0 then v.curHopLimit else hop
    baseReachableTime := base
    reachableTime := if base = v.baseReachableTime then v.reachableTime else sample
    retransTimer := if retrans = 0 then v.retransTimer else retrans }

/-- The Default Router List entry for the advertisement's source, as its
invalidation deadline, after a valid Router Advertisement with Router
Lifetime `lifetime` seconds at time `now`. A zero lifetime times the entry
out immediately; `none` is no entry. -/
def routerUpdate (now lifetime : Nat) : Option Nat → Option Nat
  | none => if lifetime = 0 then none else some (now + 1000 * lifetime)
  | some _ => if lifetime = 0 then none else some (now + 1000 * lifetime)

/-- "A host MUST retain at least two router addresses": a host whose
Default Router List holds at most `capacity` routers. -/
def RouterRetention (capacity : Nat) : Prop := 2 ≤ capacity

/-- The effect of a valid Router Advertisement with Source Link-Layer
Address `slla` on the entry for its source. -/
def raLearn (slla : Option Eth.Mac) : Option Entry → Option Entry
  | none => slla.map fun m => ⟨.stale, some m, true⟩
  | some en =>
    match slla with
    | none => some { en with isRouter := true }
    | some m =>
      if en.linkAddr = some m then some { en with isRouter := true }
      else some ⟨.stale, some m, true⟩

/-- The Destination Cache: the next hop of each destination with an entry. -/
abbrev DestinationCache := Ip6 → Option Ip6

/-
RFC 4861 section 5.2, verbatim:

   For efficiency reasons, next-hop determination is not performed on
   every packet that is sent.  Instead, the results of next-hop
   determination computations are saved in the Destination Cache (which
   also contains updates learned from Redirect messages).  When the
   sending node has a packet to send, it first examines the Destination
   Cache.  If no entry exists for the destination, next-hop
   determination is invoked to create a Destination Cache entry.
-/

/-- A packet to `destination` sent to the next hop `hop`: the Destination
Cache holds the next hop it was sent to (section 5.2). -/
def DestinationCache.sent (dc : DestinationCache) (destination hop : Ip6) : DestinationCache :=
  fun d => if d = destination then some hop else dc d

/-
RFC 4861 section 5.3, verbatim:

   To limit the storage needed for the Destination and Neighbor Caches,
   a node may need to garbage-collect old entries.  However, care must
   be taken to ensure that sufficient space is always present to hold
   the working set of active entries.  A small cache may result in an
   excessive number of Neighbor Discovery messages if entries are
   discarded and rebuilt in quick succession.  Any Least Recently Used
   (LRU)-based policy that only reclaims entries that have not been used
   in some time (e.g., ten minutes or more) should be adequate for
   garbage-collecting unused entries.
-/

/-- Garbage collection of the Destination Cache entry of `destination`
(section 5.3): a node may need to discard it to limit storage. -/
def DestinationCache.collect (dc : DestinationCache) (destination : Ip6) : DestinationCache :=
  fun d => if d = destination then none else dc d

/-- Removing router `r` makes every destination that used it perform
next-hop determination again (sections 6.3.5 and 7.3.3). -/
def DestinationCache.dropRouter (dc : DestinationCache) (r : Ip6) : DestinationCache :=
  fun d => if dc d = some r then none else dc d

/-! ## Default router selection (RFC 4861 section 6.3.6) -/

/-
RFC 4861, verbatim:

6.3.6.  Default Router Selection

   The algorithm for selecting a router depends in part on whether or
   not a router is known to be reachable.  The exact details of how a
   node keeps track of a neighbor's reachability state are covered in
   Section 7.3.  The algorithm for selecting a default router is invoked
   during next-hop determination when no Destination Cache entry exists
   for an off-link destination or when communication through an existing
   router appears to be failing.  Under normal conditions, a router
   would be selected the first time traffic is sent to a destination,
   with subsequent traffic for that destination using the same router as
   indicated in the Destination Cache modulo any changes to the
   Destination Cache caused by Redirect messages.

   The policy for selecting routers from the Default Router List is as
   follows:

     1) Routers that are reachable or probably reachable (i.e., in any
        state other than INCOMPLETE) SHOULD be preferred over routers
        whose reachability is unknown or suspect (i.e., in the
        INCOMPLETE state, or for which no Neighbor Cache entry exists).
        Further implementation hints on default router selection when
        multiple equivalent routers are available are discussed in
        [LD-SHRE].

     2) When no routers on the list are known to be reachable or
        probably reachable, routers SHOULD be selected in a round-robin
        fashion, so that subsequent requests for a default router do not
        return the same router until all other routers have been
        selected.

        Cycling through the router list in this case ensures that all
        available routers are actively probed by the Neighbor
        Unreachability Detection algorithm.  A request for a default
        router is made in conjunction with the sending of a packet to a
        router, and the selected router will be probed for reachability
        as a side effect.
-/

/-- A selection `chosen` from Default Router List `routers` with Neighbor
Cache `cache`: if some router is in a state other than INCOMPLETE, the
chosen router is one of them. -/
def SelectsRouter (routers : List Ip6) (cache : Ip6 → Option Entry) (chosen : Ip6) : Prop :=
  chosen ∈ routers ∧
  ((∃ r ∈ routers, ∃ en, cache r = some en ∧ en.reach ≠ .incomplete) →
    ∃ en, cache chosen = some en ∧ en.reach ≠ .incomplete)

/-- Successive selections when no router is known reachable: no router is
selected again until all others have been (every run of `routers.length`
consecutive selections has no repeats). -/
def RoundRobin (routers : List Ip6) (selections : List Ip6) : Prop :=
  (∀ s ∈ selections, s ∈ routers) ∧
  ∀ i, ((selections.drop i).take routers.length).Nodup

/-! ## Router Solicitations (RFC 4861 section 6.3.7) -/

/-
RFC 4861, verbatim:

6.3.7.  Sending Router Solicitations

   When an interface becomes enabled, a host may be unwilling to wait
   for the next unsolicited Router Advertisement to locate default
   routers or learn prefixes.  To obtain Router Advertisements quickly,
   a host SHOULD transmit up to MAX_RTR_SOLICITATIONS Router
   Solicitation messages, each separated by at least
   RTR_SOLICITATION_INTERVAL seconds.  Router Solicitations may be sent
   after any of the following events:

      - The interface is initialized at system startup time.

      - The interface is reinitialized after a temporary interface
        failure or after being temporarily disabled by system
        management.

      - The system changes from being a router to being a host, by
        having its IP forwarding capability turned off by system
        management.

      - The host attaches to a link for the first time.

      - The host re-attaches to a link after being detached for some
        time.

   A host sends Router Solicitations to the all-routers multicast
   address.  The IP source address is set to either one of the
   interface's unicast addresses or the unspecified address.  The Source
   Link-Layer Address option SHOULD be set to the host's link-layer
   address, if the IP source address is not the unspecified address.

   Before a host sends an initial solicitation, it SHOULD delay the
   transmission for a random amount of time between 0 and
   MAX_RTR_SOLICITATION_DELAY.  This serves to alleviate congestion when
   many hosts start up on a link at the same time, such as might happen

   after recovery from a power failure.  If a host has already performed
   a random delay since the interface became (re)enabled (e.g., as part
   of Duplicate Address Detection [ADDRCONF]), there is no need to delay
   again before sending the first Router Solicitation message.

   In some cases, the random delay MAY be omitted if necessary.  For
   instance, a mobile node, using [MIPv6], moving to a new link would
   need to discover such movement as soon as possible to minimize the
   amount of packet losses resulting from the change in its topological
   movement.  Router Solicitations provide a useful tool for movement
   detection in Mobile IPv6 as they allow mobile nodes to determine
   movement to new links.  Hence, if a mobile node received link-layer
   information indicating that movement might have taken place, it MAY
   send a Router Solicitation immediately, without random delays.  The
   strength of such indications should be assessed by the mobile node's
   implementation depending on the level of certainty of the link-layer
   hints, and it is outside the scope of this specification.  Note that
   using this mechanism inappropriately (e.g., based on weak or
   transient indications) may result in Router Solicitation storms.
   Furthermore, simultaneous mobility of a large number of mobile nodes
   that use this mechanism can result in a large number of solicitations
   sent simultaneously.

   Once the host sends a Router Solicitation, and receives a valid
   Router Advertisement with a non-zero Router Lifetime, the host MUST
   desist from sending additional solicitations on that interface, until
   the next time one of the above events occurs.  Moreover, a host
   SHOULD send at least one solicitation in the case where an
   advertisement is received prior to having sent a solicitation.
   Responses to solicited advertisements may contain more information
   than unsolicited advertisements.

   If a host sends MAX_RTR_SOLICITATIONS solicitations, and receives no
   Router Advertisements after having waited MAX_RTR_SOLICITATION_DELAY
   seconds after sending the last solicitation, the host concludes that
   there are no routers on the link for the purpose of [ADDRCONF].
   However, the host continues to receive and process Router
   Advertisements messages in the event that routers appear on the link.
-/

/-- The solicitation times `rs` after the interface is enabled at
`enabled`, with `ra` the times a valid Router Advertisement with nonzero
Router Lifetime is received: at most MAX_RTR_SOLICITATIONS, the first
within MAX_RTR_SOLICITATION_DELAY of `enabled`, each at least
RTR_SOLICITATION_INTERVAL after the one before, and none after such an
advertisement received once a solicitation was sent. -/
def RsTimes (enabled : Nat) (rs ra : List Nat) : Prop :=
  rs.length ≤ maxRtrSolicitations
  ∧ (∀ t ∈ rs.head?, enabled ≤ t ∧ t ≤ enabled + maxRtrSolicitationDelay)
  ∧ rs.Pairwise (fun a b => a + rtrSolicitationInterval ≤ b)
  ∧ ∀ s ∈ rs, ∀ a ∈ ra, ∀ s' ∈ rs, s ≤ a → ¬ a < s'

/-- The host concludes there are no routers MAX_RTR_SOLICITATION_DELAY
after the last of MAX_RTR_SOLICITATIONS solicitations when no advertisement
came. -/
def NoRoutersAt (rs : List Nat) (ras : List Nat) (t : Nat) : Prop :=
  rs.length = maxRtrSolicitations ∧ ras = []
  ∧ ∃ last, rs.getLast? = some last ∧ t = last + maxRtrSolicitationDelay

/-! ## Multicast memberships (RFC 4861 section 7.2.1; RFC 4862 section 5.4.2) -/

/-
RFC 4861, verbatim:

7.2.1.  Interface Initialization

   When a multicast-capable interface becomes enabled, the node MUST
   join the all-nodes multicast address on that interface, as well as
   the solicited-node multicast address corresponding to each of the IP
   addresses assigned to the interface.

   The set of addresses assigned to an interface may change over time.
   New addresses might be added and old addresses might be removed
   [ADDRCONF].  In such cases the node MUST join and leave the
   solicited-node multicast address corresponding to the new and old
   addresses, respectively.  Joining the solicited-node multicast
   address is done using a Multicast Listener Discovery such as [MLD] or
   [MLDv2] protocols.  Note that multiple unicast addresses may map into
   the same solicited-node multicast address; a node MUST NOT leave the
   solicited-node multicast group until all assigned addresses
   corresponding to that multicast address have been removed.
-/

/-
RFC 4862, verbatim:

5.4.2.  Sending Neighbor Solicitation Messages

   Before sending a Neighbor Solicitation, an interface MUST join the
   all-nodes multicast address and the solicited-node multicast address
   of the tentative address.  The former ensures that the node receives
   Neighbor Advertisements from other nodes already using the address;
   the latter ensures that two nodes attempting to use the same address
   simultaneously should detect each other's presence.
-/

/-- The groups `joined` an interface is in, with `addresses` its assigned
and tentative addresses: all-nodes and each address's solicited-node
group. A group is left only when no address maps to it (`joined` may hold
other groups, for other protocols). -/
def Memberships (addresses : List Ip6) (joined : Ip6 → Bool) : Prop :=
  joined allNodes ∧ ∀ a ∈ addresses, joined (solicitedNode a)

/-- A change of memberships from `before` to `after` while the addresses
are `addresses` leaves no group that an address still maps to. -/
def Leaves (addresses : List Ip6) (before after : Ip6 → Bool) : Prop :=
  ∀ g, before g → ¬ after g → g ≠ allNodes ∧ ∀ a ∈ addresses, solicitedNode a ≠ g

/-
RFC 1112 7.3, verbatim:

   The JoinLocalGroup operation requests the local network module to
   accept and deliver up subsequently arriving packets destined to the
   given IP host group address.  The LeaveLocalGroup operation requests
   the local network module to stop delivering up packets destined to
   the given IP host group address.

RFC 1112 7.3, verbatim:

   Any local network module is
   free to ignore LeaveLocalGroup requests, and may deliver up packets
   destined to more addresses than just those specified in
   JoinLocalGroup requests, if it is unable to filter incoming packets
   adequately.
-/

/-- After IP's membership requests `h` (the shared boundary record
`StackBoundary.Membership`, oldest first), IP wants group `g`: it asked to join
it and has not asked to leave it since. -/
def IpWants (h : List StackBoundary.Membership) (g : List UInt8) : Prop :=
  ∃ pre post, h = pre ++ [.join g] ++ post ∧ StackBoundary.Membership.leave g ∉ post

/-- The link delivers every group IP wants: `joined` holds each. It may hold
others, Neighbor Discovery's own groups (`Memberships`) and groups IP left,
since the link is "free to ignore LeaveLocalGroup requests" (RFC 1112 7.3). -/
def JoinsIpGroups (h : List StackBoundary.Membership) (joined : List UInt8 → Bool) : Prop :=
  ∀ g, IpWants h g → joined g = true

/-! ## Redirect (RFC 4861 section 8.3) -/

/-
RFC 4861, verbatim:

8.3.  Host Specification

   A host receiving a valid redirect SHOULD update its Destination Cache
   accordingly so that subsequent traffic goes to the specified target.
   If no Destination Cache entry exists for the destination, an
   implementation SHOULD create such an entry.

   If the redirect contains a Target Link-Layer Address option, the host
   either creates or updates the Neighbor Cache entry for the target.
   In both cases, the cached link-layer address is copied from the
   Target Link-Layer Address option.  If a Neighbor Cache entry is
   created for the target, its reachability state MUST be set to STALE
   as specified in Section 7.3.3.  If a cache entry already existed and
   it is updated with a different link-layer address, its reachability
   state MUST also be set to STALE.  If the link-layer address is the
   same as that already in the cache, the cache entry's state remains
   unchanged.

   If the Target and Destination Addresses are the same, the host MUST
   treat the Target as on-link.  If the Target Address is not the same
   as the Destination Address, the host MUST set IsRouter to TRUE for
   the target.  If the Target and Destination Addresses are the same,
   however, one cannot reliably determine whether the Target Address is
   a router.  Consequently, newly created Neighbor Cache entries should
   set the IsRouter flag to FALSE, while existing cache entries should
   leave the flag unchanged.  If the Target is a router, subsequent
   Neighbor Advertisement or Router Advertisement messages will update
   IsRouter accordingly.

   Redirect messages apply to all flows that are being sent to a given
   destination.  That is, upon receipt of a Redirect for a Destination
   Address, all Destination Cache entries to that address should be
   updated to use the specified next-hop, regardless of the contents of
   the Flow Label field that appears in the Redirected Header option.

-/

/-- The Destination Cache after a valid Redirect for `destination` to
`target`. -/
def DestinationCache.redirect (dc : DestinationCache) (destination target : Ip6) :
    DestinationCache :=
  fun d => if d = destination then some target else dc d

/-- The effect of a valid Redirect on the target's entry, with Target
Link-Layer Address `tlla`. When Target and Destination differ, IsRouter is
set TRUE for the target, also without the option: section 8.3 says so
unconditionally, and section 7.2's list of exceptions does not mention
it. -/
def redirectLearn (target destination : Ip6) (tlla : Option Eth.Mac) :
    Option Entry → Option Entry
  | none => tlla.map fun m => ⟨.stale, some m, !(target = destination)⟩
  | some en =>
    let isRouter := if target = destination then en.isRouter else true
    match tlla with
    | none => some { en with isRouter }
    | some m =>
      if en.linkAddr = some m then some { en with isRouter }
      else some ⟨.stale, some m, isRouter⟩

/-! ## Duplicate Address Detection (RFC 4862 section 5.4) -/

/-
RFC 4862, verbatim:

5.4.  Duplicate Address Detection

   Duplicate Address Detection MUST be performed on all unicast
   addresses prior to assigning them to an interface, regardless of
   whether they are obtained through stateless autoconfiguration,
   DHCPv6, or manual configuration, with the following exceptions:

   -  An interface whose DupAddrDetectTransmits variable is set to zero
      does not perform Duplicate Address Detection.

   -  Duplicate Address Detection MUST NOT be performed on anycast
      addresses (note that anycast addresses cannot syntactically be
      distinguished from unicast addresses).

   -  Each individual unicast address SHOULD be tested for uniqueness.
      Note that there are implementations deployed that only perform
      Duplicate Address Detection for the link-local address and skip
      the test for the global address that uses the same interface
      identifier as that of the link-local address.  Whereas this
      document does not invalidate such implementations, this kind of

      "optimization" is NOT RECOMMENDED, and new implementations MUST
      NOT do that optimization.  This optimization came from the
      assumption that all of an interface's addresses are generated from
      the same identifier.  However, the assumption does actually not
      stand; new types of addresses have been introduced where the
      interface identifiers are not necessarily the same for all unicast
      addresses on a single interface [RFC4941] [RFC3972].  Requiring
      that Duplicate Address Detection be performed for all unicast
      addresses will make the algorithm robust for the current and
      future special interface identifiers.

   The procedure for detecting duplicate addresses uses Neighbor
   Solicitation and Advertisement messages as described below.  If a
   duplicate address is discovered during the procedure, the address
   cannot be assigned to the interface.  If the address is derived from
   an interface identifier, a new identifier will need to be assigned to
   the interface, or all IP addresses for the interface will need to be
   manually configured.  Note that the method for detecting duplicates
   is not completely reliable, and it is possible that duplicate
   addresses will still exist (e.g., if the link was partitioned while
   Duplicate Address Detection was performed).

   An address on which the Duplicate Address Detection procedure is
   applied is said to be tentative until the procedure has completed
   successfully.  A tentative address is not considered "assigned to an
   interface" in the traditional sense.  That is, the interface must
   accept Neighbor Solicitation and Advertisement messages containing
   the tentative address in the Target Address field, but processes such
   packets differently from those whose Target Address matches an
   address assigned to the interface.  Other packets addressed to the
   tentative address should be silently discarded.  Note that the "other
   packets" include Neighbor Solicitation and Advertisement messages
   that have the tentative (i.e., unicast) address as the IP destination
   address and contain the tentative address in the Target Address
   field.  Such a case should not happen in normal operation, though,
   since these messages are multicasted in the Duplicate Address
   Detection procedure.

   It should also be noted that Duplicate Address Detection must be
   performed prior to assigning an address to an interface in order to
   prevent multiple nodes from using the same address simultaneously.
   If a node begins using an address in parallel with Duplicate Address
   Detection, and another node is already using the address, the node
   performing Duplicate Address Detection will erroneously process
   traffic intended for the other node, resulting in such possible
   negative consequences as the resetting of open TCP connections.

   The following subsections describe specific tests a node performs to
   verify an address's uniqueness.  An address is considered unique if
   none of the tests indicate the presence of a duplicate address within
   RetransTimer milliseconds after having sent DupAddrDetectTransmits
   Neighbor Solicitations.  Once an address is determined to be unique,
   it may be assigned to an interface.
-/

/-- Whether an address is tested: every unicast address, unless
DupAddrDetectTransmits is zero; never an anycast address. -/
def NeedsDad (dupAddrDetectTransmits : Nat) (anycast : Bool) : Bool :=
  dupAddrDetectTransmits != 0 && !anycast

/-
RFC 4862, verbatim:

   To check an address, a node sends DupAddrDetectTransmits Neighbor
   Solicitations, each separated by RetransTimer milliseconds.  The
   solicitation's Target Address is set to the address being checked,
   the IP source is set to the unspecified address, and the IP
   destination is set to the solicited-node multicast address of the
   target address.

   If the Neighbor Solicitation is going to be the first message sent
   from an interface after interface (re)initialization, the node SHOULD
   delay joining the solicited-node multicast address by a random delay
   between 0 and MAX_RTR_SOLICITATION_DELAY as specified in [RFC4861].
   This serves to alleviate congestion when many nodes start up on the
   link at the same time, such as after a power failure, and may help to
   avoid race conditions when more than one node is trying to solicit
   for the same address at the same time.

   Even if the Neighbor Solicitation is not going to be the first
   message sent, the node SHOULD delay joining the solicited-node
   multicast address by a random delay between 0 and
   MAX_RTR_SOLICITATION_DELAY if the address being checked is configured
   by a router advertisement message sent to a multicast address.  The
   delay will avoid similar congestion when multiple nodes are going to
   configure addresses by receiving the same single multicast router
   advertisement.
-/

/-- The times of the Duplicate Address Detection solicitations for one
address, with `joined` the time the interface joined its solicited-node
group and `start` the time the procedure began (the address was configured
or the interface (re)initialized). Exactly DupAddrDetectTransmits
solicitations, the first no earlier than the join, each RetransTimer after
the one before. `delayed` is whether the random delay applies (the
solicitation is the first message after (re)initialization, or the address
came from a Router Advertisement sent to a multicast address): then the
join is within MAX_RTR_SOLICITATION_DELAY of `start`. -/
def DadTimes (transmits retransTimer start joined : Nat) (delayed : Bool)
    (times : List Nat) : Prop :=
  times.length = transmits
  ∧ start ≤ joined ∧ (delayed → joined ≤ start + maxRtrSolicitationDelay)
  ∧ (∀ t ∈ times.head?, joined ≤ t)
  ∧ ∀ i (h : i + 1 < times.length),
      times[i + 1] = times[i]'(by omega) + retransTimer

/-
RFC 4862, verbatim:

5.4.3.  Receiving Neighbor Solicitation Messages

   On receipt of a valid Neighbor Solicitation message on an interface,
   node behavior depends on whether or not the target address is
   tentative.  If the target address is not tentative (i.e., it is
   assigned to the receiving interface), the solicitation is processed
   as described in [RFC4861].  If the target address is tentative, and
   the source address is a unicast address, the solicitation's sender is
   performing address resolution on the target; the solicitation should
   be silently ignored.  Otherwise, processing takes place as described
   below.  In all cases, a node MUST NOT respond to a Neighbor
   Solicitation for a tentative address.

   If the source address of the Neighbor Solicitation is the unspecified
   address, the solicitation is from a node performing Duplicate Address
   Detection.  If the solicitation is from another node, the tentative
   address is a duplicate and should not be used (by either node).  If
   the solicitation is from the node itself (because the node loops back
   multicast packets), the solicitation does not indicate the presence
   of a duplicate address.

   Implementer's Note: many interfaces provide a way for upper layers to
   selectively enable and disable the looping back of multicast packets.
   The details of how such a facility is implemented may prevent
   Duplicate Address Detection from working correctly.  See Appendix A
   for further discussion.

   The following tests identify conditions under which a tentative
   address is not unique:

   -  If a Neighbor Solicitation for a tentative address is received
      before one is sent, the tentative address is a duplicate.  This
      condition occurs when two nodes run Duplicate Address Detection
      simultaneously, but transmit initial solicitations at different
      times (e.g., by selecting different random delay values before
      joining the solicited-node multicast address and transmitting an
      initial solicitation).

   -  If the actual number of Neighbor Solicitations received exceeds
      the number expected based on the loopback semantics (e.g., the
      interface does not loop back the packet, yet one or more
      solicitations was received), the tentative address is a duplicate.
      This condition occurs when two nodes run Duplicate Address
      Detection simultaneously and transmit solicitations at roughly the
      same time.
-/

/-- The state of one tentative address: solicitations sent and
solicitations from the unspecified source received for it. -/
structure Dad where
  sent : Nat
  received : Nat
  deriving DecidableEq, Repr

/-- The outcome of a test. -/
inductive DadVerdict where
  | pending
  | duplicate
  | unique
  deriving DecidableEq, Repr

/-- A valid Neighbor Solicitation for the tentative address from `source`.
A unicast source is performing address resolution: ignored. From the
unspecified source, the received count goes up, and the address is a
duplicate if none was sent yet or more were received than the interface
loops back (`loopback`: the interface loops back its own multicast). The
node never responds to it. -/
def dadOnNs (loopback : Bool) (source : Ip6) (d : Dad) : Dad × DadVerdict :=
  if source ≠ unspecified then (d, .pending) else
  let received := d.received + 1
  let expected := if loopback then d.sent else 0
  if d.sent = 0 ∨ received > expected then ({ d with received }, .duplicate)
  else ({ d with received }, .pending)

/-
RFC 4862, verbatim:

5.4.4.  Receiving Neighbor Advertisement Messages

   On receipt of a valid Neighbor Advertisement message on an interface,
   node behavior depends on whether the target address is tentative or
   matches a unicast or anycast address assigned to the interface:

   1.  If the target address is tentative, the tentative address is not
       unique.

   2.  If the target address matches a unicast address assigned to the
       receiving interface, it would possibly indicate that the address
       is a duplicate but it has not been detected by the Duplicate
       Address Detection procedure (recall that Duplicate Address
       Detection is not completely reliable).  How to handle such a case
       is beyond the scope of this document.

   3.  Otherwise, the advertisement is processed as described in
       [RFC4861].
-/

/-- A valid Neighbor Advertisement whose target is the tentative address:
the address is not unique. -/
def dadOnNa (_d : Dad) : DadVerdict := .duplicate

/-- The procedure's end: once DupAddrDetectTransmits solicitations are sent
and RetransTimer milliseconds have passed after the last with no duplicate
found, the address is unique and may be assigned. -/
def dadDone (transmits retransTimer lastSent now : Nat) (d : Dad) : DadVerdict :=
  if d.sent = transmits ∧ lastSent + retransTimer ≤ now then .unique else .pending

/-- What the link reports to IP about tentative address `address` when its
test ends: the shared boundary record `StackBoundary.AddressReport`. A unique
address is assigned ("Once an address is determined to be unique, it may be
assigned to an interface", RFC 4862 5.4); a duplicate is reported as one and
never assigned ("A tentative address that is determined to be a duplicate as
described above MUST NOT be assigned to an interface", RFC 4862 5.4.5). A
pending test reports nothing. `ipv6Disabled` says the link disabled IP
operation on the interface for a duplicate (RFC 4862 5.4.5). -/
def DadVerdict.report (address : Ip6) (ipv6Disabled : Bool) :
    DadVerdict → Option StackBoundary.AddressReport
  | .pending => none
  | .unique => some (.assigned address.toList)
  | .duplicate => some (.duplicate address.toList ipv6Disabled)

/-! ### The addresses IP installs and withdraws (RFC 4862 5.4, 5.4.5, 5.5.4)

IP holds the host's IPv6 address list and passes each change down as the
shared boundary record `StackBoundary.AddressRequest`; the link reports what
became of an address as `StackBoundary.AddressReport`.

RFC 4862 5.4, verbatim:

   Duplicate Address Detection MUST be performed on all unicast
   addresses prior to assigning them to an interface, regardless of
   whether they are obtained through stateless autoconfiguration,
   DHCPv6, or manual configuration, with the following exceptions:

   -  An interface whose DupAddrDetectTransmits variable is set to zero
      does not perform Duplicate Address Detection.

   -  Duplicate Address Detection MUST NOT be performed on anycast
      addresses (note that anycast addresses cannot syntactically be
      distinguished from unicast addresses).

RFC 4862 5.4, verbatim:

   An address on which the Duplicate Address Detection procedure is
   applied is said to be tentative until the procedure has completed
   successfully.  A tentative address is not considered "assigned to an
   interface" in the traditional sense.

RFC 4862 5.4.5, verbatim:

   A tentative address that is determined to be a duplicate as described
   above MUST NOT be assigned to an interface, and the node SHOULD log a
   system management error.

RFC 4862 2, verbatim:

   invalid address -  an address that is not assigned to any interface.
      A valid address becomes invalid when its valid lifetime expires.
      Invalid addresses should not appear as the destination or source
      address of a packet.
-/

/-- Where an address of the interface is: tentative, with its test's counts
(`Dad`), or assigned. -/
inductive OwnStatus where
  | tentative (test : Dad)
  /-- Assigned; `deprecated` says the link last reported it deprecated. -/
  | assigned (deprecated : Bool)
  deriving DecidableEq, Repr

/-- An address IP installed on the interface, whether it is anycast, where it
is, and the deadlines of its valid and preferred lifetimes. -/
structure OwnAddress where
  address : Ip6
  anycast : Bool
  status : OwnStatus
  validUntil : Expiry
  preferredUntil : Expiry
  deriving DecidableEq, Repr

/-- A lifetime as it crosses in `StackBoundary.AddressRequest.install`: seconds,
`none` for infinity. -/
def lifetimeOf : Option Nat → Lifetime
  | none => .infinity
  | some n => .seconds n

/-
RFC 4291, verbatim:

2.8.  A Node's Required Addresses

   A host is required to recognize the following addresses as
   identifying itself:

      o Its required Link-Local address for each interface.

      o Any additional Unicast and Anycast addresses that have been
        configured for the node's interfaces (manually or
        automatically).

      o The loopback address.

      o The All-Nodes multicast addresses defined in Section 2.7.1.

      o The Solicited-Node multicast address for each of its unicast and
        anycast addresses.

      o Multicast addresses of all other groups to which the node
        belongs.

RFC 4291 section 2.5.3, verbatim:

   A packet
   received on an interface with a destination address of loopback must
   be dropped.

RFC 4862 section 5.4, verbatim:

   A tentative address is not considered "assigned to an
   interface" in the traditional sense.  That is, the interface must
   accept Neighbor Solicitation and Advertisement messages containing
   the tentative address in the Target Address field, but processes such
   packets differently from those whose Target Address matches an
   address assigned to the interface.  Other packets addressed to the
   tentative address should be silently discarded.  Note that the "other
   packets" include Neighbor Solicitation and Advertisement messages
   that have the tentative (i.e., unicast) address as the IP destination
   address and contain the tentative address in the Target Address
   field.
-/

/-- The addresses a host's interface recognizes as identifying itself, as
a destination of a packet it receives (RFC 4291 section 2.8): its assigned
unicast and anycast addresses (`own`, the link-local one among them; a
tentative address is not assigned, and other packets addressed to it are
discarded, RFC 4862 section 5.4), the all-nodes address, the solicited-node
address of each of its addresses, tentative ones included (RFC 4862 section
5.4.2 joins it before testing), and the other groups it belongs to
(`joined`). The loopback address is not among them for a packet received
on an interface: such a packet is dropped (RFC 4291 section 2.5.3). -/
def Identifies (own : List OwnAddress) (joined : Ip6 → Bool) (a : Ip6) : Prop :=
  a = allNodes ∨
    (∃ o ∈ own, o.address = a ∧ (match o.status with
      | .assigned _ => true
      | .tentative _ => false) = true) ∨
    (∃ o ∈ own, solicitedNode o.address = a) ∨
    joined a = true

instance (own : List OwnAddress) (joined : Ip6 → Bool) (a : Ip6) :
    Decidable (Identifies own joined a) := by
  unfold Identifies; infer_instance

/-- The interface's addresses other than `a`. -/
def without (own : List OwnAddress) (a : Ip6) : List OwnAddress :=
  own.filter (fun o => o.address != a)

/-
RFC 4291 sections 2.5.2 and 2.5.3, verbatim:

2.5.2.  The Unspecified Address

   The address 0:0:0:0:0:0:0:0 is called the unspecified address.  It
   must never be assigned to any node.

2.5.3.  The Loopback Address

   The unicast address 0:0:0:0:0:0:0:1 is called the loopback address.
   It may be used by a node to send an IPv6 packet to itself.  It must
   not be assigned to any physical interface.
-/

/-- What the link does with IP's request `r`, its addresses going from `own` to
`own'`, with the reports `reports` to IP.

* Install: only valid unicast/anycast interface addresses (128 bits, excluding
  the unspecified address `::`, the loopback address `::1`, and multicast
  `FF00::/8`; RFC 4291 sections 2.5.2, 2.5.3, and 2.7) are installed. The
  address gets the deadlines of the lifetimes IP gives, counted from `now`
  (`expiration`). An address that needs the test (`NeedsDad`: every unicast
  address, unless DupAddrDetectTransmits is zero; never an anycast address)
  becomes tentative, with no test sent yet, and nothing is reported: it is not
  "assigned to an interface" until the test completes (`TestEnds`). An address
  that needs no test is assigned at once and reported assigned. An earlier
  entry for the same address is replaced.
* Withdraw: the address leaves the interface, tentative or assigned, and is
  then an invalid address, "not assigned to any interface" (RFC 4862 2).
  Nothing is reported: IP asked.
* A request whose address is not 128 bits, or an install of `::`, `::1`, or a
  multicast address, is ignored and changes nothing. -/
def AddressRequestAllowed (dupAddrDetectTransmits now : Nat) (own : List OwnAddress) :
    StackBoundary.AddressRequest → List OwnAddress → List StackBoundary.AddressReport → Prop
  | .install a anycast preferred valid, own', reports =>
    (∃ addr : Ip6, addr.toList = a ∧
      isUnspecified addr = false ∧ isLoopback addr = false ∧ isMulticast addr = false ∧
      let entry := fun status => (⟨addr, anycast, status, expiration now (lifetimeOf valid),
        expiration now (lifetimeOf preferred)⟩ : OwnAddress)
      if NeedsDad dupAddrDetectTransmits anycast then
        own' = without own addr ++ [entry (.tentative ⟨0, 0⟩)] ∧ reports = []
      else
        own' = without own addr ++ [entry (.assigned false)] ∧ reports = [.assigned a]) ∨
    ((¬ ∃ addr : Ip6, addr.toList = a ∧
      isUnspecified addr = false ∧ isLoopback addr = false ∧ isMulticast addr = false) ∧
      own' = own ∧ reports = [])
  | .withdraw a, own', reports =>
    (∃ addr : Ip6, addr.toList = a ∧ own' = without own addr ∧ reports = []) ∨
    ((¬ ∃ addr : Ip6, addr.toList = a) ∧ own' = own ∧ reports = [])

/-- The end of the test of tentative address `addr` with verdict `v`. Unique:
the address is assigned and reported assigned ("Once an address is determined
to be unique, it may be assigned to an interface", RFC 4862 5.4). Duplicate:
the address leaves the interface, never assigned, and is reported a duplicate
(RFC 4862 5.4.5). Pending: nothing changes. The report is
`DadVerdict.report`. A duplicate's report says whether the link disabled IP
operation on the interface, which it may do only for `hardwareLinkLocal`, a
link-local address "formed from an interface identifier based on the hardware
address" (RFC 4862 5.4.5). -/
def TestEnds (own : List OwnAddress) (addr : Ip6) (hardwareLinkLocal : Bool)
    (v : DadVerdict) (own' : List OwnAddress) (reports : List StackBoundary.AddressReport) :
    Prop :=
  ∃ disabled, (disabled = true → hardwareLinkLocal = true) ∧
  reports = (v.report addr disabled).toList ∧
  match v with
  | .pending => own' = own
  | .unique => own' = own.map (fun o =>
      if o.address = addr then { o with status := .assigned false } else o)
  | .duplicate => own' = without own addr

/-- Which received packets go on while an address is tentative (section
5.4): the interface "must accept Neighbor Solicitation and Advertisement
messages containing the tentative address in the Target Address field";
"Other packets addressed to the tentative address should be silently
discarded", including NS and NA whose IP destination is the tentative
address. A packet whose IP destination is tentative is discarded
(`toTentative`); an NS or NA whose target is tentative arrives on a
multicast destination and is processed by `dadOnNs` and `dadOnNa`. -/
def TentativeAccepts (toTentative : Bool) : Bool := !toTentative

/-
RFC 4862, verbatim:

5.4.5.  When Duplicate Address Detection Fails

   A tentative address that is determined to be a duplicate as described
   above MUST NOT be assigned to an interface, and the node SHOULD log a
   system management error.
-/

/-- An address found duplicate is never assigned: of the verdicts reached for
one address, an assignment happens only after `unique` and never after
`duplicate`. -/
def Assigns (verdicts : List DadVerdict) (assigned : Bool) : Prop :=
  (assigned → DadVerdict.unique ∈ verdicts) ∧ (DadVerdict.duplicate ∈ verdicts → ¬ assigned)

/-! ## Stateless address autoconfiguration (RFC 4862 section 5.5) -/

/-
RFC 4862, verbatim:

5.5.  Creation of Global Addresses

   Global addresses are formed by appending an interface identifier to a
   prefix of appropriate length.  Prefixes are obtained from Prefix
   Information options contained in Router Advertisements.  Creation of
   global addresses as described in this section SHOULD be locally
   configurable.  However, the processing described below MUST be
   enabled by default.
-/

/-- "The processing described below MUST be enabled by default." -/
def autoconfigureDefault : Bool := true

/-
RFC 4862, verbatim:

5.5.3.  Router Advertisement Processing

   For each Prefix-Information option in the Router Advertisement:

    a)  If the Autonomous flag is not set, silently ignore the Prefix
      Information option.

    b)  If the prefix is the link-local prefix, silently ignore the
      Prefix Information option.

    c)  If the preferred lifetime is greater than the valid lifetime,
      silently ignore the Prefix Information option.  A node MAY wish to
      log a system management error in this case.

    d)  If the prefix advertised is not equal to the prefix of an
      address configured by stateless autoconfiguration already in the
      list of addresses associated with the interface (where "equal"
      means the two prefix lengths are the same and the first prefix-
      length bits of the prefixes are identical), and if the Valid
      Lifetime is not 0, form an address (and add it to the list) by
      combining the advertised prefix with an interface identifier of
      the link as follows:

      |            128 - N bits               |       N bits           |
      +---------------------------------------+------------------------+
      |            link prefix                |  interface identifier  |
      +----------------------------------------------------------------+

      If the sum of the prefix length and interface identifier length
      does not equal 128 bits, the Prefix Information option MUST be
      ignored.  An implementation MAY wish to log a system management
      error in this case.  The length of the interface identifier is
      defined in a separate link-type specific document, which should
      also be consistent with the address architecture [RFC4291] (see
      Section 2).

      It is the responsibility of the system administrator to ensure
      that the lengths of prefixes contained in Router Advertisements
      are consistent with the length of interface identifiers for that
      link type.  It should be noted, however, that this does not mean
      the advertised prefix length is meaningless.  In fact, the
      advertised length has non-trivial meaning for on-link
      determination in [RFC4861] where the sum of the prefix length and
      the interface identifier length may not be equal to 128.  Thus, it
      should be safe to validate the advertised prefix length here, in
      order to detect and avoid a configuration error specifying an
      invalid prefix length in the context of address autoconfiguration.

      Note that a future revision of the address architecture [RFC4291]
      and a future link-type-specific document, which will still be
      consistent with each other, could potentially allow for an
      interface identifier of length other than the value defined in the
      current documents.  Thus, an implementation should not assume a
      particular constant.  Rather, it should expect any lengths of
      interface identifiers.

      If an address is formed successfully and the address is not yet in
      the list, the host adds it to the list of addresses assigned to
      the interface, initializing its preferred and valid lifetime
      values from the Prefix Information option.  Note that the check
      against the prefix performed at the beginning of this step cannot
      always detect the address conflict in the list.  It could be
      possible that an address already in the list, configured either
      manually or by DHCPv6, happens to be identical to the newly
      created address, whereas such a case should be atypical.
-/

/-- An autoconfigured address: its prefix and length, and its valid and
preferred deadlines. -/
structure Autoconf where
  prefixAddr : Ip6
  prefixLength : Nat
  validUntil : Expiry
  preferredUntil : Expiry
  deriving DecidableEq, Repr

/-- What a Prefix Information option does to the autoconfigured addresses,
at time `now`, with `existing` the autoconfigured address with an equal
prefix if any, `iidLength` the interface identifier's length in bits and
`authenticated` whether the advertisement was authenticated. -/
inductive Slaac where
  | ignore
  | form (prefixAddr : Ip6) (prefixLength : Nat) (validUntil preferredUntil : Expiry)
  | update (validUntil preferredUntil : Expiry)
  deriving DecidableEq, Repr

def slaac (now iidLength : Nat) (authenticated : Bool) (p : PrefixInfo)
    (existing : Option Autoconf) : Slaac :=
  -- a)
  if !p.autonomous then .ignore else
  -- b)
  if p.isLinkLocal then .ignore else
  -- c)
  if !lifetimeLe p.preferredLifetime p.validLifetime then .ignore else
  match existing with
  -- d)
  | none =>
    if p.validLifetime = .seconds 0 then .ignore else
    if p.prefixLength + iidLength ≠ 128 then .ignore else
    .form p.prefixAddr p.prefixLength (expiration now p.validLifetime)
      (expiration now p.preferredLifetime)
  -- e)
  | some a =>
    .update (updatedValid now a.validUntil p.validLifetime authenticated)
      (expiration now p.preferredLifetime)

/-! ## Address lifetimes (RFC 4862 sections 2 and 5.5.4) -/

/-
RFC 4862, verbatim:


   preferred address -  an address assigned to an interface whose use by
      upper-layer protocols is unrestricted.  Preferred addresses may be
      used as the source (or destination) address of packets sent from
      (or to) the interface.

   deprecated address -  An address assigned to an interface whose use
      is discouraged, but not forbidden.  A deprecated address should no
      longer be used as a source address in new communications, but
      packets sent from or to deprecated addresses are delivered as
      expected.  A deprecated address may continue to be used as a
      source address in communications where switching to a preferred
      address causes hardship to a specific upper-layer activity (e.g.,
      an existing TCP connection).

   valid address -  a preferred or deprecated address.  A valid address
      may appear as the source or destination address of a packet, and
      the Internet routing system is expected to deliver packets sent to
      a valid address to their intended recipients.

   invalid address -  an address that is not assigned to any interface.
      A valid address becomes invalid when its valid lifetime expires.
      Invalid addresses should not appear as the destination or source
      address of a packet.  In the former case, the Internet routing
      system will be unable to deliver the packet; in the latter case,
      the recipient of the packet will be unable to respond to it.

   preferred lifetime -  the length of time that a valid address is
      preferred (i.e., the time until deprecation).  When the preferred
      lifetime expires, the address becomes deprecated.

   valid lifetime -  the length of time an address remains in the valid
      state (i.e., the time until invalidation).  The valid lifetime
      must be greater than or equal to the preferred lifetime.  When the
      valid lifetime expires, the address becomes invalid.

-/

/-
RFC 4862, verbatim:

5.5.4.  Address Lifetime Expiry

   A preferred address becomes deprecated when its preferred lifetime
   expires.  A deprecated address SHOULD continue to be used as a source
   address in existing communications, but SHOULD NOT be used to
   initiate new communications if an alternate (non-deprecated) address
   of sufficient scope can easily be used instead.

   Note that the feasibility of initiating new communication using a
   non-deprecated address may be an application-specific decision, as
   only the application may have knowledge about whether the (now)
   deprecated address was (or still is) in use by the application.  For

   example, if an application explicitly specifies that the protocol
   stack use a deprecated address as a source address, the protocol
   stack must accept that; the application might request it because that
   IP address is used in higher-level communication and there might be a
   requirement that the multiple connections in such a grouping use the
   same pair of IP addresses.

   IP and higher layers (e.g., TCP, UDP) MUST continue to accept and
   process datagrams destined to a deprecated address as normal since a
   deprecated address is still a valid address for the interface.  In
   the case of TCP, this means TCP SYN segments sent to a deprecated
   address are responded to using the deprecated address as a source
   address in the corresponding SYN-ACK (if the connection would
   otherwise be allowed).
-/

inductive AddressState where
  | preferred | deprecated | invalid
  deriving DecidableEq, Repr

/-- The state of an address with valid and preferred deadlines at `now`. -/
def addressState (now : Nat) (validUntil preferredUntil : Expiry) : AddressState :=
  if !alive now validUntil then .invalid
  else if alive now preferredUntil then .preferred else .deprecated

/-- What the link reports to IP when an assigned address enters state `st`:
the shared boundary record `StackBoundary.AddressReport` (RFC 4862 2, 5.5.4). -/
def AddressState.report (address : Ip6) : AddressState → StackBoundary.AddressReport
  | .preferred => .preferred address.toList
  | .deprecated => .deprecated address.toList
  | .invalid => .invalid address.toList

/-
RFC 4862 5.5.4, verbatim:

   A preferred address becomes deprecated when its preferred lifetime
   expires.  A deprecated address SHOULD continue to be used as a source
   address in existing communications, but SHOULD NOT be used to
   initiate new communications if an alternate (non-deprecated) address
   of sufficient scope can easily be used instead.

RFC 4862 2, verbatim:

   invalid address -  an address that is not assigned to any interface.
      A valid address becomes invalid when its valid lifetime expires.
-/

/-- One installed address at `now`: what stays of it and what the link reports
to IP. An address whose valid lifetime has expired leaves the interface and is
reported invalid. An assigned address whose state changed between preferred
and deprecated is reported in its new state. Otherwise it stays as it is. -/
def age (now : Nat) (o : OwnAddress) : Option OwnAddress × Option StackBoundary.AddressReport :=
  match addressState now o.validUntil o.preferredUntil, o.status with
  | .invalid, _ => (none, some (AddressState.report o.address .invalid))
  | .deprecated, .assigned false =>
    (some { o with status := .assigned true }, some (AddressState.report o.address .deprecated))
  | .preferred, .assigned true =>
    (some { o with status := .assigned false }, some (AddressState.report o.address .preferred))
  | _, _ => (some o, none)

/-- The installed addresses `own` at `now` become `own'`, with `reports` to IP
in their order (`age`): lifetime expiry (RFC 4862 5.5.4). -/
def Ages (now : Nat) (own own' : List OwnAddress) (reports : List StackBoundary.AddressReport) :
    Prop :=
  own' = own.filterMap (fun o => (age now o).1) ∧ reports = own.filterMap (fun o => (age now o).2)

/-- A valid address (preferred or deprecated) may be a source and is
accepted as a destination; an invalid one is neither. -/
def AddressState.valid : AddressState → Bool
  | .invalid => false
  | _ => true

end Host

end Nd

/-! ## ARP cache validation and packet queue (RFC 1122 section 2.3.2) -/

namespace Arp

/-
RFC 1122, verbatim:

      2.3.2  Address Resolution Protocol -- ARP

         2.3.2.1  ARP Cache Validation

            An implementation of the Address Resolution Protocol (ARP)
            [LINK:2] MUST provide a mechanism to flush out-of-date cache
            entries.  If this mechanism involves a timeout, it SHOULD be
            possible to configure the timeout value.

            A mechanism to prevent ARP flooding (repeatedly sending an
            ARP Request for the same IP address, at a high rate) MUST be
            included.  The recommended maximum rate is 1 per second per

            destination.

            DISCUSSION:
                 The ARP specification [LINK:2] suggests but does not
                 require a timeout mechanism to invalidate cache entries
                 when hosts change their Ethernet addresses.  The
                 prevalence of proxy ARP (see Section 2.4 of [INTRO:2])
                 has significantly increased the likelihood that cache
                 entries in hosts will become invalid, and therefore
                 some ARP-cache invalidation mechanism is now required
                 for hosts.  Even in the absence of proxy ARP, a long-
                 period cache timeout is useful in order to
                 automatically correct any bad ARP data that might have
                 been cached.

            IMPLEMENTATION:
                 Four mechanisms have been used, sometimes in
                 combination, to flush out-of-date cache entries.

                 (1)  Timeout -- Periodically time out cache entries,
                      even if they are in use.  Note that this timeout
                      should be restarted when the cache entry is
                      "refreshed" (by observing the source fields,
                      regardless of target address, of an ARP broadcast
                      from the system in question).  For proxy ARP
                      situations, the timeout needs to be on the order
                      of a minute.

                 (2)  Unicast Poll -- Actively poll the remote host by
                      periodically sending a point-to-point ARP Request
                      to it, and delete the entry if no ARP Reply is
                      received from N successive polls.  Again, the
                      timeout should be on the order of a minute, and
                      typically N is 2.

                 (3)  Link-Layer Advice -- If the link-layer driver
                      detects a delivery problem, flush the
                      corresponding ARP cache entry.

                 (4)  Higher-layer Advice -- Provide a call from the
                      Internet layer to the link layer to indicate a
                      delivery problem.  The effect of this call would
                      be to invalidate the corresponding cache entry.
                      This call would be analogous to the
                      "ADVISE_DELIVPROB()" call from the transport layer
                      to the Internet layer (see Section 3.4), and in
                      fact the ADVISE_DELIVPROB routine might in turn
                      call the link-layer advice routine to invalidate

                      the ARP cache entry.

                 Approaches (1) and (2) involve ARP cache timeouts on
                 the order of a minute or less.  In the absence of proxy
                 ARP, a timeout this short could create noticeable
                 overhead traffic on a very large Ethernet.  Therefore,
                 it may be necessary to configure a host to lengthen the
                 ARP cache timeout.

         2.3.2.2  ARP Packet Queue

            The link layer SHOULD save (rather than discard) at least
            one (the latest) packet of each set of packets destined to
            the same unresolved IP address, and transmit the saved
            packet when the address has been resolved.

            DISCUSSION:
                 Failure to follow this recommendation causes the first
                 packet of every exchange to be lost.  Although higher-
                 layer protocols can generally cope with packet loss by
                 retransmission, packet loss does impact performance.
                 For example, loss of a TCP open request causes the
                 initial round-trip time estimate to be inflated.  UDP-
                 based applications such as the Domain Name System are
                 more seriously affected.
-/

/-- The mechanisms that flush out-of-date entries; an implementation MUST
provide at least one. A timeout is configurable. -/
inductive Flush where
  | timeout (ms : Nat)
  | unicastPoll (interval polls : Nat)
  | linkLayerAdvice
  /-- IP's call to the link "to indicate a delivery problem", which crosses as
  the shared boundary record `StackBoundary.DeliveryProblem`. -/
  | higherLayerAdvice
  deriving DecidableEq, Repr

/-- An implementation's flushing: a nonempty set of mechanisms, any timeout
nonzero. -/
def FlushOk (mechanisms : List Flush) : Prop :=
  mechanisms ≠ [] ∧ ∀ m ∈ mechanisms, match m with
    | .timeout ms => 0 < ms
    | .unicastPoll interval polls => 0 < interval ∧ 0 < polls
    | _ => True

/-- The times of ARP Requests for one IP address: at most one per second
(the recommended maximum rate of the flood-prevention mechanism). -/
def RequestSpacing (times : List Nat) : Prop :=
  times.Pairwise fun a b => a + 1000 ≤ b

/-- The packets saved for one unresolved address, with the latest packet
always among them: a queue of `capacity` at least one that drops the oldest
keeps it. -/
def saveLatest {α : Type} (capacity : Nat) (q : List α) (p : α) : List α :=
  Nd.Host.enqueue capacity q p

end Arp

/-! ## Checks: the rules can be met, and the timers end -/

namespace Nd.Host.Checks

/-- Every event has an outcome (the rules are functions), so the per-entry
rules are satisfiable for every entry and message. -/
theorem nudStep_total (e : Option Entry) (ev : Event) : ∃ r, nudStep e ev = r := ⟨_, rfl⟩

/-- Address resolution ends: an INCOMPLETE entry whose retransmit timer
expires after MAX_MULTICAST_SOLICIT solicitations is deleted, with ICMP
errors for its queue. -/
theorem resolution_fails (en : Entry) (h : en.reach = .incomplete) :
    nudStep (some en) (.retransTimeout maxMulticastSolicit) = (none, [.addressUnreachable]) := by
  simp [nudStep, h, maxMulticastSolicit]

/-- Probing ends: a PROBE entry is deleted after MAX_UNICAST_SOLICIT
solicitations. -/
theorem probe_ends (en : Entry) (h : en.reach = .probe) :
    nudStep (some en) (.retransTimeout maxUnicastSolicit) = (none, []) := by
  simp [nudStep, h, maxUnicastSolicit]

/-- From STALE, sending a packet, the delay timer and three retransmit
timeouts reach deletion: the reachability cycle has an end. -/
theorem stale_to_deleted (m : Eth.Mac) (r : Bool) :
    let e0 : Option Entry := some ⟨.stale, some m, r⟩
    let e1 := (nudStep e0 (.send r)).1
    let e2 := (nudStep e1 .delayTimeout).1
    let e3 := (nudStep e2 (.retransTimeout 1)).1
    let e4 := (nudStep e3 (.retransTimeout 2)).1
    (nudStep e4 (.retransTimeout 3)).1 = none := by
  simp [nudStep, maxUnicastSolicit]

/-- Upper-layer advice never affects an INCOMPLETE entry; a solicited NA
with a link-layer address makes it REACHABLE and sends the queue. -/
theorem incomplete_resolved (m : Eth.Mac) :
    naUpdate false true false (some m) (some ⟨.incomplete, none, false⟩)
      = (some ⟨.reachable, some m, false⟩, [.sendQueued]) := by simp [naUpdate]

/-- 7.2.5 I.a and I.b: a conflicting advertisement without Override only
makes a REACHABLE entry STALE. -/
theorem na_conflict (m m' : Eth.Mac) (ne : m ≠ m') :
    naUpdate false true false (some m') (some ⟨.reachable, some m, false⟩)
      = (some ⟨.stale, some m, false⟩, [])
    ∧ naUpdate false true false (some m') (some ⟨.probe, some m, false⟩)
      = (some ⟨.probe, some m, false⟩, []) := by
  have : (some m' != some m) = true := by simpa [bne_iff_ne] using fun h => ne h.symm
  constructor <;> simp [naUpdate, this]

/-- A router that becomes a host is removed. -/
theorem na_demotes (m : Eth.Mac) :
    (naUpdate false false true (some m) (some ⟨.stale, some m, true⟩)).2 = [.removeRouter] := by
  simp [naUpdate]

/-- RFC 4861 section 7.2.5 Rule I and INCOMPLETE without TLLA: neither updates
`IsRouter` nor removes the neighbor from the Default Router List. -/
theorem na_conflict_keeps_router (m m' : Eth.Mac) (ne : m ≠ m') :
    naUpdate false false false (some m') (some ⟨.reachable, some m, true⟩)
      = (some ⟨.stale, some m, true⟩, [])
    ∧ naUpdate false false false (some m') (some ⟨.stale, some m, true⟩)
      = (some ⟨.stale, some m, true⟩, [])
    ∧ naUpdate false false false none (some ⟨.incomplete, none, true⟩)
      = (some ⟨.incomplete, none, true⟩, []) := by
  have : (some m' != some m) = true := by simpa [bne_iff_ne] using fun h => ne h.symm
  exact ⟨by simp [naUpdate, this], by simp [naUpdate, this], by simp [naUpdate]⟩

/-- The Router Solicitation rule is satisfiable: three solicitations at 500,
4500 and 8500 milliseconds after enabling at 0 meet it. -/
example : RsTimes 0 [500, 4500, 8500] [] := by
  refine ⟨by decide, ?_, by decide, by simp⟩
  intro t ht
  simp at ht
  subst ht
  decide

/-- No solicitation follows an answering advertisement. -/
example : ¬ RsTimes 0 [500, 4500] [600] := by
  intro ⟨_, _, _, h⟩
  exact h 500 (by simp) 600 (by simp) 4500 (by simp) (by decide) (by decide)

/-- The Duplicate Address Detection timing is satisfiable. -/
example : DadTimes 1 1000 0 300 true [300] := by
  refine ⟨rfl, by decide, by decide, ?_, ?_⟩
  · intro t ht; simp at ht; omega
  · intro i h; simp at h

/-- A solicitation from the unspecified source before any was sent finds a
duplicate; with loopback, the node's own looped-back solicitation does
not. -/
example : (dadOnNs false unspecified ⟨0, 0⟩).2 = .duplicate := by decide
example : (dadOnNs true unspecified ⟨1, 0⟩).2 = .pending := by decide
example : (dadOnNs true unspecified ⟨1, 1⟩).2 = .duplicate := by decide

/-- A duplicate is never assigned. -/
example : ¬ Assigns [.pending, .duplicate] true := fun h => h.2 (by decide) rfl

/-- ReachableTime of the default base is satisfiable at both ends of its
range. -/
example : ReachableTimeOk reachableTimeDefault 15000 ∧ ReachableTimeOk reachableTimeDefault 45000 := by
  simp only [ReachableTimeOk, reachableTimeDefault]; omega

/-- RFC 4862 5.5.3 e): an unauthenticated short lifetime cannot cut a long
remaining one below two hours. -/
example : updatedValid 0 (some 10000000) (.seconds 0) false = some twoHours := by decide

/-- The queue keeps the latest packet and holds at most its capacity. -/
theorem enqueue_latest {α : Type} (capacity : Nat) (hc : QueueCapacity capacity)
    (q : List α) (p : α) : (enqueue capacity q p).getLast? = some p := by
  unfold enqueue QueueCapacity at *
  rw [List.getLast?_drop]
  split
  · rename_i h; simp at h; omega
  simp

theorem enqueue_bound {α : Type} (capacity : Nat) (q : List α) (p : α) :
    (enqueue capacity q p).length ≤ capacity := by
  unfold enqueue; simp; omega

/-- Flushing is satisfiable: the timeout mechanism of a minute. -/
example : Arp.FlushOk [.timeout 60000] := ⟨by simp, by simp⟩

end Nd.Host.Checks

end Link
