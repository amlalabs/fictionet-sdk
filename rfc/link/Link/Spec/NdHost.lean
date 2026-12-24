import Link.Spec.HostRules

/-! # Link layer: Neighbor Discovery, autoconfiguration and ARP host spec

Verbatim RFC quotes live in `Link/Spec/NdHost/RfcQuotes1.lean` and `RfcQuotes2.lean`. -/

section

namespace Link

namespace Nd

namespace Host

/-! ## Protocol constants (RFC 4861 section 10) -/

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

/-- What learning a link-layer address does besides changing the entry:
an entry that was INCOMPLETE and now has a link-layer address sends its
queued packets (Appendix C: "INCOMPLETE  NS, RS, RA, Redirect  Record
link-layer address. Send queued packets."). -/
def released (before after : Option Entry) : List Action :=
  match before, after with
  | some b, some a => if b.reach = .incomplete ∧ a.linkAddr.isSome then [.sendQueued] else []
  | _, _ => []

/-! ## Receipt of Neighbor Solicitations (RFC 4861 sections 7.2 and 7.2.3) -/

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

/-- The times of a node's unsolicited advertisements for one target after a
link-layer address change: at most MAX_NEIGHBOR_ADVERTISEMENT, each at least
RetransTimer milliseconds after the one before (RFC 4861 section 7.2.6 with
Verified Erratum 2046, sections 6.3.2 and 10). Each is sent to all-nodes with
Solicited zero and Router per role (`Link.Nd.Encodes`). -/
def UnsolicitedNaTimes (retransTimer : Nat) (times : List Nat) : Prop :=
  times.length ≤ maxNeighborAdvertisement ∧ times.Pairwise fun a b => a + retransTimer ≤ b

/-! ## Response delays and Router Advertisement spacing (RFC 4861 sections 6.2.6, 7.2.4 and 10) -/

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

/-! ## Router Advertisements (RFC 4861 sections 6.3.2, 6.3.4 and 6.3.5) -/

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

/-- What the link hands IP of its variables and of its Default Router List:
the shared boundary record `StackBoundary.LinkParameters`, LinkMTU and
CurHopLimit (RFC 4861 6.3.2, 6.3.4) and `router`, the default router it
selects (`SelectsRouter`, RFC 4861 6.3.6), `none` while the list is empty.
The Prefix List, the rest of the Default Router List and the other variables
stay in the link. -/
def Variables.parameters (v : Variables) (router : Option Ip6) : StackBoundary.LinkParameters :=
  ⟨v.linkMtu, v.curHopLimit, router.map (·.toList)⟩

/-- The least Retrans Timer or Reachable Time a Router Advertisement sets,
in milliseconds. Linux floors both at HZ/10 (`ndisc_router_discovery`); a
deviation, `DEVIATIONS.md`, "Router Advertisement Retrans Timer and
Reachable Time floors". -/
def minAdvertisedTime : Nat := 100

/-- MAX_REACHABLE_TIME (section 6.2.1): "MUST be no greater than 3,600,000
milliseconds". -/
def maxReachableTime : Nat := 3600000

/-- The largest Retrans Timer the advertisement's 32-bit field carries. -/
def maxRetransTimer : Nat := 4294967295

/-- An advertised time `x` in milliseconds as the host takes it: zero
(unspecified) stays zero, a time below `minAdvertisedTime` is raised to it,
and one above `most` is lowered to `most`. -/
def advertisedTime (x most : Nat) : Nat :=
  if x = 0 then 0
  else if x < minAdvertisedTime then minAdvertisedTime
  else if most < x then most
  else x

/-- BaseReachableTime after a valid Router Advertisement with Reachable
Time `reachable` (zero when unspecified, which keeps the current value),
taken as `advertisedTime` within `maxReachableTime`. -/
def raBaseReachableTime (v : Variables) (reachable : Nat) : Nat :=
  let reachable := advertisedTime reachable maxReachableTime
  if reachable = 0 then v.baseReachableTime else reachable

/-- The variables after a valid Router Advertisement with Cur Hop Limit
`hop`, Reachable Time `reachable`, Retrans Timer `retrans` (each zero when
unspecified) and MTU options `mtus`, on a link whose largest LinkMTU is
`maxMtu`, with `sample` the new random ReachableTime when BaseReachableTime
changes (it must meet `ReachableTimeOk`). Unspecified values keep the
current value. Reachable Time and Retrans Timer are taken as
`advertisedTime`: at least `minAdvertisedTime`, Reachable Time at most
`maxReachableTime`. Each MTU option is processed in order, the most recent
authoritative. -/
def raVariables (v : Variables) (hop reachable retrans : Nat) (mtus : List Nat)
    (maxMtu sample : Nat) : Variables :=
  let base := raBaseReachableTime v reachable
  let retrans := advertisedTime retrans maxRetransTimer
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

/-- A packet to `destination` sent to the next hop `hop`: the Destination
Cache holds the next hop it was sent to (section 5.2). -/
def DestinationCache.sent (dc : DestinationCache) (destination hop : Ip6) : DestinationCache :=
  fun d => if d = destination then some hop else dc d

/-- Garbage collection of the Destination Cache entry of `destination`
(section 5.3): a node may need to discard it to limit storage. -/
def DestinationCache.collect (dc : DestinationCache) (destination : Ip6) : DestinationCache :=
  fun d => if d = destination then none else dc d

/-- Removing router `r` makes every destination that used it perform
next-hop determination again (sections 6.3.5 and 7.3.3). -/
def DestinationCache.dropRouter (dc : DestinationCache) (r : Ip6) : DestinationCache :=
  fun d => if dc d = some r then none else dc d

/-! ## Default router selection (RFC 4861 section 6.3.6) -/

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

/-- Selection in turn (rule 2) over the Default Router List in its order,
`places` (`none` for an empty place), starting at place `next`: the first
router at place `next` or after it, wrapping to the start of the list;
`none` when the list holds no router. -/
def nextInTurn (places : List (Option Ip6)) (next : Nat) : Option Ip6 :=
  (places.drop next ++ places.take next).findSome? id

/-- Where selection in turn starts once router `r` is passed over, as a
router whose reachability failed is (rule 2: "Cycling through the router
list in this case ensures that all available routers are actively probed"):
the place after `r`'s, wrapping; `next` when `r` is not on the list. -/
def passOver (places : List (Option Ip6)) (next : Nat) (r : Ip6) : Nat :=
  match places.findIdx? (· = some r) with
  | some i => (i + 1) % places.length
  | none => next

/-! ## Router Solicitations (RFC 4861 section 6.3.7) -/

/-- The solicitation times `rs` after the interface is enabled at
`enabled`, with `ra` the times a valid Router Advertisement with nonzero
Router Lifetime is received: at most MAX_RTR_SOLICITATIONS, none before
`enabled`, each at least RTR_SOLICITATION_INTERVAL after the one before, and
none after such an advertisement received once a solicitation was sent.
"Before a host sends an initial solicitation, it SHOULD delay the
transmission for a random amount of time between 0 and
MAX_RTR_SOLICITATION_DELAY" (RFC 4861 6.3.7): a host that is asked for a
frame only after that sends the first one then, and `RsOwed` says from when
on it is owed. -/
def RsTimes (enabled : Nat) (rs ra : List Nat) : Prop :=
  rs.length ≤ maxRtrSolicitations
  ∧ (∀ t ∈ rs.head?, enabled ≤ t)
  ∧ rs.Pairwise (fun a b => a + rtrSolicitationInterval ≤ b)
  ∧ ∀ s ∈ rs, ∀ a ∈ ra, ∀ s' ∈ rs, s ≤ a → ¬ a < s'

/-- The first solicitation is owed at `now` (RFC 4861 6.3.7): the delay before
it, at most MAX_RTR_SOLICITATION_DELAY, is over, and neither it nor an
advertisement came. A host asked for a frame at such a time may not stay
silent; one that was not asked since the delay ended sends it when it is next
asked, however late that is. -/
def RsOwed (enabled : Nat) (rs ra : List Nat) (now : Nat) : Prop :=
  rs = [] ∧ ra = [] ∧ enabled + maxRtrSolicitationDelay ≤ now

/-- The host concludes there are no routers MAX_RTR_SOLICITATION_DELAY
after the last of MAX_RTR_SOLICITATIONS solicitations when no advertisement
came. -/
def NoRoutersAt (rs : List Nat) (ras : List Nat) (t : Nat) : Prop :=
  rs.length = maxRtrSolicitations ∧ ras = []
  ∧ ∃ last, rs.getLast? = some last ∧ t = last + maxRtrSolicitationDelay

/-! ## Multicast memberships (RFC 4861 section 7.2.1; RFC 4862 section 5.4.2) -/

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

/-- Whether an address is tested: every unicast address, unless
DupAddrDetectTransmits is zero; never an anycast address. -/
def NeedsDad (dupAddrDetectTransmits : Nat) (anycast : Bool) : Bool :=
  dupAddrDetectTransmits != 0 && !anycast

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

/-- A valid Neighbor Advertisement whose target is the tentative address:
the address is not unique. -/
def dadOnNa (_d : Dad) : DadVerdict := .duplicate

/-- The procedure's end: once DupAddrDetectTransmits solicitations are sent
and RetransTimer milliseconds have passed after the last with no duplicate
found, the address is unique and may be assigned. -/
def dadDone (transmits retransTimer lastSent now : Nat) (d : Dad) : DadVerdict :=
  if d.sent = transmits ∧ lastSent + retransTimer ≤ now then .unique else .pending

/-- Interpret a nonzero six-octet nonce as a big-endian integer. -/
def nonceSixOf (body : Bytes) : Option Nat :=
  if body.length = 6 then
    let v :=
      byteAt body 0 * 2 ^ 40 + byteAt body 1 * 2 ^ 32 +
      byteAt body 2 * 2 ^ 24 + byteAt body 3 * 2 ^ 16 +
      byteAt body 4 * 2 ^ 8 + byteAt body 5
    if v = 0 then none else some v
  else none

/-- Observe the first Nonce option in a Neighbor Solicitation. Longer
bodies remain valid options under RFC 3971 section 5.3.2 and have no nonce
value in this profile (`rfc/link/DEVIATIONS.md`). -/
def firstNonceSix (os : List Option') : Option Nat :=
  match os.find? (fun o => o.type == optNonce) with
  | some (.unrecognized _ body) => nonceSixOf body
  | _ => none

/-- The six-octet big-endian wire encoding of a 48-bit nonce `n`, framed as a
Nonce option (type 14, length 1; RFC 3971 section 5.3.2, RFC 7527 section
4.1). -/
def nonceRawOption (n : Nat) : RawOption :=
  { type := optNonce
    len := 1
    body := [
      (n / 2 ^ 40 % 256).toUInt8,
      (n / 2 ^ 32 % 256).toUInt8,
      (n / 2 ^ 24 % 256).toUInt8,
      (n / 2 ^ 16 % 256).toUInt8,
      (n / 2 ^ 8 % 256).toUInt8,
      (n % 256).toUInt8
    ] }

/-- The options emitted by a DAD probe with the selected nonce. -/
def dadNonceOptions : Option Nat → List RawOption
  | none => []
  | some n => [nonceRawOption n]

/-- Sibling DAD solicitation check with RFC 7527 nonce-based loopback
detection (`rfc/link/DEVIATIONS.md`; Linux `ndisc_recv_ns` with enhanced
DAD). From a unicast source, ignored (`.pending`). From the unspecified
source, ignored as loopback only when at least one probe has been sent
(`sent ≠ 0`), a nonzero nonce was drawn for this test (`ours = some o`,
`o ≠ 0`), and the received probe carries that matching nonce (`nonce = some n`,
`n = o`). A match before any send (`sent = 0`), a zero or absent received
nonce, an absent/exhausted local nonce (`ours = none`), or a different nonce
marks the address `.duplicate`. -/
def dadOnNsNonce (source : Ip6) (nonce ours : Option Nat) (sent : Nat) : DadVerdict :=
  if source ≠ unspecified then .pending
  else match nonce, ours with
    | some n, some o =>
      if sent ≠ 0 ∧ n ≠ 0 ∧ n = o then .pending else .duplicate
    | _, _ => .duplicate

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

/-- An address found duplicate is never assigned: of the verdicts reached for
one address, an assignment happens only after `unique` and never after
`duplicate`. -/
def Assigns (verdicts : List DadVerdict) (assigned : Bool) : Prop :=
  (assigned → DadVerdict.unique ∈ verdicts) ∧ (DadVerdict.duplicate ∈ verdicts → ¬ assigned)

/-! ## Stateless address autoconfiguration (RFC 4862 section 5.5) -/

/-- "The processing described below MUST be enabled by default." -/
def autoconfigureDefault : Bool := true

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
end Nd.Host.Checks

end Link

end
