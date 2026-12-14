import RfcRefines
import RfcFormLinkStation
import Link.Witnesses.Fixtures

/-! # `rfc/link`'s host, station and Neighbor Discovery together, for a layer of calls

`RfcFormLinkStation.lean` reads the Ethernet station of `rfc/link` (frames,
ARP, IPv4 sends) for a layer of calls and leaves IPv6 Neighbor Discovery
out. A link that answers Neighbor Discovery itself and sends IPv6 needs both
in one reading: this file composes the station's own steps (`Station.Step`,
unchanged) with `rfc/link`'s IPv6 and Neighbor Discovery rules into one step
relation over one state. Nothing here restates a rule: every condition is a
rule of `rfc/link` applied to the state.

* **Below** are the octets of a frame. A frame the station recognizes whose
  IPv6 packet carries a Neighbor Discovery message (`CarriesNd`: the frame
  decodes as `Eth.Receives` says, its type is IPv6, and the packet binds an
  ICMPv6 message of a Neighbor Discovery type as `Nd.Ipv6PacketMatches`
  says) is the link's own, as `rfc/link` places Neighbor Discovery in the
  link (`LinkNdHost`, "Link layer: a host's Neighbor Discovery"): it is
  received as `Nd.Receives` says over the host's view (`NdState.rx`), and
  an accepted message acts as `Link.Nd.Host`'s rule functions say
  (`Accepts`). Every other frame is the station's (`Station.Step`), IPv6
  frames going to IP as `Eth.HandsUp` says.
* **Above**: IP's send of a datagram to a next hop (`StackBoundary.Frame`),
  as the station sends it for an IPv4 hop, and for an IPv6 hop as
  `Nd.Ipv6Encodes` says to the hop's group address or the link-layer
  address its Neighbor Cache entry holds (`send6`); IP's answer to a packet
  handed up (`taken`); IP's address requests
  (`StackBoundary.AddressRequest`, `Host.AddressRequestAllowed`); upper-layer
  reachability advice (`StackBoundary.Confirm`, `Host.Confirm.event`).
* **Up**: what goes to IP (`StackBoundary.IpInput`), the reports on IP's
  addresses (`StackBoundary.AddressReport`: `Host.AddressRequestAllowed`,
  `Host.TestEnds`, `Host.Ages`), the host variables IP reads with the
  default router the host selects (`StackBoundary.LinkParameters`,
  `Host.Variables.parameters`, `NdState.DefaultRouter`) when a Router
  Advertisement changes the variables or a change of the Default Router List,
  or the failed address resolution of a router passed over for selection in
  turn (`NdState.passesRouter`), changes the default router from the one IP
  was told of (`NdState.RoutersChanged`), and the next hop whose address
  resolution failed (`Host.Action.addressUnreachable`: the packets queued
  for it wait in IP, which answers each).
* **Down**: the octets of the frames sent: the station's, solicited
  Neighbor Advertisements (`Host.Answers`), Neighbor Solicitations for
  address resolution and unreachability detection (`Host.nudStep`'s
  actions, `Host.NsSpacing`, `Host.solicitationSource`), for Duplicate
  Address Detection (`Host.DadTimes`), Router Solicitations
  (`Host.RsTimes`), each encoded as `Nd.EncodesInEthernet` says, and IP's
  IPv6 datagrams.
* **Own events**: the station's (ARP requests, flushes, replies), the
  Neighbor Cache timers (`Host.nudStep` at `Host.TimerAfter`), the start of
  address resolution (`Host.nudStep` on `send`), the end of a Duplicate
  Address Detection test (`Host.dadDone`, `Host.TestEnds`), the Default
  Router List's timeouts (`Host.routerUpdate`'s deadlines,
  `Host.DestinationCache.dropRouter`), address lifetimes (`Host.Ages`),
  and `tick t`, which only moves the clock to `t` (it takes and gives
  nothing and changes nothing an RFC rule reads but the clock, which every
  timed event may only move forward).
* **Finished** (`Done`): the station's (no reply owed, no entry out of
  date), no advertisement, solicitation or report owed, no address under
  test, no Neighbor Cache entry INCOMPLETE, DELAY or PROBE (address
  resolution and probing end: section 7.3.3 and Appendix C), no router past
  its deadline, and no address whose lifetime ran out (`Host.Ages`
  changes nothing at the latest time).

**Not read here**: the Prefix List and on-link determination
(`Nd.OnLinkEffects`), stateless autoconfiguration (`Host.slaac`), the
destination address filter of an IPv6 host, unsolicited Neighbor
Advertisements and proxy service. -/

open Machines Aeneas.Std

namespace Link
namespace Calls

open Link.Eth Link.Nd Link.Nd.Host

/-- The host: the station of `RfcFormLinkStation.lean`, the Neighbor
Discovery variables it starts with, `DupAddrDetectTransmits`, whether the
interface loops back its own multicast, and the Router Advertisement
intervals the sending rules read (`Nd.Sender`; a host sends none). -/
structure Config where
  station : Station.Config
  vars₀ : Variables
  /-- `DupAddrDetectTransmits`: how many solicitations a test sends, zero
  for no test.

  RFC text (verbatim):
  RFC 4862 5.1:
     DupAddrDetectTransmits  The number of consecutive Neighbor
        Solicitation messages sent while performing Duplicate Address
        Detection on a tentative address.  A value of zero indicates that
        Duplicate Address Detection is not performed on tentative
        addresses.
  -/
  transmits : Nat
  loopback : Bool
  maxRtrAdvInterval : Nat
  minRtrAdvInterval : Nat
  /-- Maximum scheduling slack (milliseconds) past a Neighbor Discovery timer
  deadline (`DELAY_FIRST_PROBE_TIME`, `RetransTimer`, router invalidation). -/
  timerSlack : Nat := 1000
  /-- Bare IP medium with no Ethernet framing, ARP, or Neighbor Discovery. -/
  bareIp : Bool := false
  /-- Optional IPv4 address table capacity (`none` = unbounded). -/
  maxAddrs4 : Option Nat := none
  /-- Optional IPv6 address table capacity (`none` = unbounded). -/
  maxAddrs6 : Option Nat := none
  /-- Optional Default Router List capacity (`none` = unbounded). When set,
  RFC 4861 section 6.3.4 requires retaining at least two routers. -/
  maxRouters : Option Nat := none
  /-- Optional ordinary upward report threshold (`none` = unbounded). -/
  maxOwedUp : Option Nat := none
  /-- Optional upward limit for resolution failures. Absent an override, both
  kinds of report use the same limit. -/
  maxResolutionOwedUp : Option Nat := none
  /-- Whether finite address lifetimes on `AddressRequest.install` are supported. -/
  supportsLifetimes : Bool := true
  /-- How long (milliseconds) a neighbour whose address resolution failed
  stays failed, IPv4 and IPv6 alike. -/
  unreachableMs : Nat := 3000
  /-- Whether unicast solicited Neighbor Advertisements require a known link
  address (Source Link-Layer Address option or resolved Neighbor Cache entry)
  rather than starting address resolution for a peer's solicitation. -/
  answerOnlyKnownNs : Bool := false
  /-- Whether bounded Neighbor Cache replacement follows host claim classes
  (peer, host send, listed router) while protecting listed routers. -/
  allowClaimEviction : Bool := false
  /-- Largest IP datagram the device carries, Ethernet header excluded
  (`rfc/link/DEVIATIONS.md`; defaults to 1500 octets). -/
  deviceMtu : Nat := maxEthernetMtu
  /-- Whether Neighbor Discovery MTU option filtering uses the configured
  device MTU bound (`Nd.ReceivesConfigured` and `raVariables ... c.deviceMtu`)
  rather than canonical 1500 (`rfc/link/DEVIATIONS.md`). -/
  configuredMtuBound : Bool := false
  /-- Whether enhanced Duplicate Address Detection with a six-octet Nonce
  option is enabled (`rfc/link/DEVIATIONS.md`; RFC 7527 section 4.1). When
  `false`, canonical RFC 4861/4862 reception and DAD apply verbatim. -/
  enhancedDad : Bool := false

/-- The capacity available to a terminal address-resolution notice. -/
def Config.resolutionOwedUp (c : Config) : Option Nat :=
  c.maxResolutionOwedUp.orElse (fun _ => c.maxOwedUp)

/-- The interface's link-local address formed from its hardware address
(RFC 2464 sections 4 and 5): the one a duplicate may disable IP on
(`Host.TestEnds`). -/
def Config.hardwareLinkLocal (c : Config) (a : Ip6) : Bool :=
  a == linkLocalOf (interfaceIdentifier c.station.recog.station)

/-- What comes from below: a frame from the medium, a SEND refusal from
below (RFC 1122 3.4), or the layer below's "later" for the frame offered. -/
inductive Below where
  | frame (b : Bytes)
  | deviceRefused (f : StackBoundary.SendRefusal)
  | later

/-- What goes down: a frame to the medium, or a SEND request the layer
below refused without octets. -/
inductive Down where
  | frame (b : Bytes)
  | deviceRequest

/-- What goes up to IP. -/
inductive Up where
  | ip (x : StackBoundary.IpInput Bytes)
  | report (r : StackBoundary.AddressReport)
  | parameters (p : StackBoundary.LinkParameters)
  /-- Address resolution for this next hop failed: IP returns ICMP
  destination unreachable, code 3, for each packet it queued for it. -/
  | unreachable (nextHop : List UInt8)
  /-- A SEND the link (or the layer below) can never carry out (RFC 1122 3.4). -/
  | sendRefused (f : StackBoundary.SendRefusal)
  /-- Answer to an API call that returns nothing beyond completion. -/
  | answerDone
  /-- Answer to a status query on an installed IPv6 address. -/
  | answerReport (r : Option StackBoundary.AddressReport)
  /-- Answer to a query for the current link parameters. -/
  | answerParameters (p : StackBoundary.LinkParameters)

/-- What IP hands the link. -/
inductive Above where
  | send (f : StackBoundary.Frame)
  /-- A SEND request whose unit was refused without octets. -/
  | sendRequest (nextHop : List UInt8) (bytes : Nat)
  | taken
  | address4 (r : StackBoundary.Address4Request)
  | request (r : StackBoundary.AddressRequest)
  | confirm (c : StackBoundary.Confirm)
  | queryReport (address : List UInt8)
  | queryParameters

/-- A Neighbor Solicitation received for an assigned address, with when,
its IPv6 fields and ICMP octets (the cause of the answer, `Nd.Cause.answers`),
and the link-layer destination captured for a unicast reply under
`answerOnlyKnownNs`. -/
structure Solicited where
  received : Nat
  ip : IpFields
  icmp : Bytes
  target : Ip6
  replyMac : Option Mac := none

/-- Who needs a Neighbor Cache place when evicting an existing entry under
`allowClaimEviction` (RFC 4861 section 5.3 leaves replacement policy to the
host). -/
inductive EvictClaim where
  | peer (requester : Ip6)
  | send (requester : Ip6)
  | router (requester : Ip6)
  deriving DecidableEq, Repr

/-- The host's Neighbor Discovery state (RFC 4861 section 5.1, RFC 4862
section 5.4), with what is owed and the send times the timing rules read. -/
structure NdState where
  /-- The Neighbor Cache. -/
  cache : Ip6 → Option Entry
  /-- Expiry time of a neighbor's address resolution failure cooldown. -/
  failedUntil : Ip6 → Option Nat := fun _ => none
  /-- When each entry's timer was set (`Host.TimerAfter`). -/
  since : Ip6 → Nat
  /-- Solicitations sent for each entry in its present state. -/
  sent : Ip6 → Nat
  /-- Next unused IPv6 resolution token. At the limit, no new episode can start. -/
  resolutionSerial : Nat := 1
  /-- The interface's addresses. -/
  own : List OwnAddress
  /-- When each address was installed: its test's start and the join of
  its solicited-node group. -/
  started : Ip6 → Nat
  /-- The times of each address's Duplicate Address Detection
  solicitations. -/
  dadTimes : Ip6 → List Nat
  /-- The Default Router List, each router with its invalidation time. -/
  routers : Ip6 → Option Nat
  /-- The Destination Cache. -/
  dest : DestinationCache
  /-- The host variables (section 6.3.2). -/
  vars : Variables
  /-- Solicitations answered by advertisements not yet sent. -/
  owedNa : List Solicited
  /-- Solicitations owed: the neighbor and `multicastNs` or `unicastNs`. -/
  owedNs : List (Ip6 × Action)
  /-- The times of the solicitations sent to each neighbor. -/
  nsTimes : Ip6 → List Nat
  /-- The times of the Router Solicitations sent. -/
  rs : List Nat
  /-- The times valid Router Advertisements with nonzero Router Lifetime
  were received. -/
  ras : List Nat
  /-- When the interface was enabled: its first address installed. -/
  enabled : Option Nat
  /-- What is owed to IP. -/
  owedUp : List Up
  /-- The default router IP was last told of (`Up.parameters`), `none` for
  none. -/
  routerTold : Option Ip6 := none
  /-- The Default Router List in its order: a place for each router listed
  (`none` for an empty place), the order selection in turn follows (RFC
  4861 section 6.3.6, `Host.nextInTurn`). A new router takes the first
  empty place (`listRouter`); a router leaving empties its place
  (`unlistRouter`). -/
  routerPlaces : List (Option Ip6) := []
  /-- The place selection in turn starts at when no router is known
  reachable (RFC 4861 section 6.3.6, "in a round-robin fashion"): the place
  after the last router whose address resolution failed (`Host.passOver`). -/
  routerNext : Nat := 0
  /-- Whether IPv6 operation on the interface was disabled after a hardware
  link-local Duplicate Address Detection failure (RFC 4862 section 5.4.5). -/
  ipv6Disabled : Bool := false
  /-- Most recent timestamp at which a Router Advertisement changed
  `RetransTimer` (so an RA shortening `RetransTimer` gives a fresh slack
  window from receipt time rather than retroactively missing past deadlines). -/
  retransChangedAt : Nat := 0
  /-- Timestamps at which Duplicate Address Detection completed uniquely
  (RFC 4861 section 6.3.7). -/
  dadFinished : List Nat := []
  /-- Whether any Neighbor Discovery timer fired past its deadline plus
  `Config.timerSlack`. Once `true`, `Done` cannot be reached (so
  `Rfc.Recoverable` is `False` past every overdue timer, making `MeetsRfc.wake`
  non-vacuous while keeping `Step` total on late driver polls). -/
  missedDeadline : Bool := false
  /-- When the layer below last refused each tentative address's Duplicate
  Address Detection solicitation since the address was installed. -/
  dadRefused : Ip6 → Option Nat := fun _ => none
  /-- Per-address six-octet nonce drawn when each tentative address began
  Duplicate Address Detection (`none` when absent or exhausted). -/
  dadNonce : Ip6 → Option Nat := fun _ => none
  /-- The layer below's "later"s for frames (`Ev.deferred`), by time: at
  each time it answered "later", whether an address was assigned at the last
  one then to send a solicitation from. -/
  deferrals : Nat → Option Bool := fun _ => none

/-- The host's state: the station's (`Station.State`, whose clock is the
host's), the dynamic IPv4 addresses configured on the interface, the IPv6
addresses found duplicate during DAD (with whether IPv6 was disabled), and
Neighbor Discovery's state. -/
structure State where
  arp : Station.State
  addrs4 : List (Nat × Bytes)
  dups : List (Ip6 × Bool)
  nd : NdState
  /-- IPv4 next hops cooling down after address resolution failed, with their expiry times. -/
  failed4 : List (Bytes × Nat) := []

/-- The station configuration using the interface's current IPv4 addresses. -/
def State.station (c : Config) (q : State) : Station.Config :=
  { c.station with st := { c.station.st with addrs := q.addrs4 } }

/-! ## The host's views -/

/-- An address assigned to the interface. -/
def NdState.assigned (n : NdState) (a : Ip6) : Bool :=
  n.own.any fun o => o.address == a && match o.status with
    | .assigned _ => true
    | .tentative _ => false

/-- A tentative address of the interface, with its test. -/
def NdState.test (n : NdState) (a : Ip6) : Option Dad :=
  n.own.findSome? fun o => if o.address = a then
    (match o.status with
      | .tentative d => some d
      | .assigned _ => none) else none

/-- A tentative address. -/
def NdState.tentative (n : NdState) (a : Ip6) : Bool := (n.test a).isSome

/-- The earliest time `a`'s next Duplicate Address Detection solicitation may
go after a refused one: `RetransTimer` after the refusal (zero when none). -/
@[simp] def NdState.dadRetryAt (n : NdState) (a : Ip6) : Nat :=
  match n.dadRefused a with
  | none => 0
  | some r => r + n.vars.retransTimer

/-- The current first-hop router for `d` at time `t` (RFC 4861 section 8.1): a
Destination Cache entry `h` that is off-link (`h ≠ d`) and known to be a live
router (alive on the Default Router List at `t`, or with `IsRouter` set in the
Neighbor Cache). -/
def NdState.firstHopRouter (n : NdState) (t : Nat) (d : Ip6) : Option Ip6 :=
  match n.dest d with
  | some h =>
    if h ≠ d ∧ ((n.routers h).any (t < ·) || (n.cache h).any (·.isRouter)) then some h else none
  | none => none

/-- What the receiving rules read at time `t` (`Nd.Receiver`): a host, its
first-hop router for a destination from the Destination Cache (verified to be
an off-link live router, RFC 4861 section 8.1), its assigned addresses valid,
its tentative ones, no proxy service, and its configured MTU when
`c.configuredMtuBound` is set. Without a configured MTU, both receive
profiles use the standard Ethernet bound. -/
def NdState.rx (c : Config) (n : NdState) (t : Nat) : Receiver :=
  ⟨.host, n.firstHopRouter t, n.assigned, fun _ => false, n.tentative,
    if c.configuredMtuBound then some c.deviceMtu else none⟩

/-- What the sending rules read (`Nd.Sender`). -/
def NdState.sender (c : Config) (n : NdState) : Sender where
  role := .host
  assigned a := n.assigned a = true
  mac := c.station.recog.station
  linkMtu := n.vars.linkMtu
  maxRtrAdvInterval := c.maxRtrAdvInterval
  minRtrAdvInterval := c.minRtrAdvInterval
  dadInProgress a := n.tentative a = true
  proxied _ := False

/-- The Ethernet address of a Source Link-layer Address option among the
options acted on (RFC 2464 section 6). -/
def slla (os : List Option') : Option Mac :=
  os.findSome? fun | .sourceLinkAddr a => ethLinkAddr a | _ => none

/-- Link-layer destination chosen for a unicast solicited Neighbor Advertisement
under `answerOnlyKnownNs`: the solicitation's Source Link-Layer Address option
takes precedence over a resolved Neighbor Cache entry. -/
def nsReplyMac (os : List Option') (entry : Option Entry) : Option Mac :=
  (slla os).orElse fun _ =>
    entry.bind fun e => if e.reach == .incomplete then none else e.linkAddr

/-- The same, of a Target Link-layer Address option. -/
def tlla (os : List Option') : Option Mac :=
  os.findSome? fun | .targetLinkAddr a => ethLinkAddr a | _ => none

/-- The values of the MTU options, in order. -/
def mtus (os : List Option') : List Nat :=
  os.filterMap fun | .mtu v => some v | _ => none

/-- A frame whose IPv6 packet carries a Neighbor Discovery message: the
frame decodes untagged (a tagged frame has no reception, `Nd.ReceivesInEthernet`), its
type is IPv6, and its packet (the data up to the length
the IPv6 header gives, the rest being the frame's pad, RFC 2464 section 3)
binds an ICMPv6 message `icmp` with IPv6 fields `ip`
(`Nd.Ipv6PacketMatches`, as `Nd.ReceivesInEthernet` reads it) whose type
is a Neighbor Discovery message's (`Nd.kindOf`). -/
def CarriesNd (b : Bytes) (f : Frame) (ip : IpFields) (icmp : Bytes) : Prop :=
  Eth.Receives b (.ok f) ∧ f.tag = none ∧ ∃ data, f.payload = .typed etherTypeIPv6 data ∧
    Ipv6PacketMatches {} false ip icmp (data.take (40 + be16At data 4)) ∧
    (kindOf (byteAt icmp 0)).isSome = true

/-! ## Changes to the Neighbor Discovery state -/

/-- Entry `e` for neighbor `a` at `t`; the entry's timer is set at `t`
when its state changed or `confirmed` (a reachability confirmation), its
solicitation count restarts with a new state, and any pending Neighbor
Solicitations for `a` that no longer match `e`'s state are dropped
(RFC 4861 sections 7.2.5 and 7.3.2). -/
def NdState.setEntry (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry) (confirmed : Bool) :
    NdState :=
  let moved := decide ((n.cache a).map (·.reach) ≠ e.map (·.reach))
  let keepM := e.any (·.reach == .incomplete)
  let keepU := e.any (·.reach == .probe)
  { n with
    cache := fun x => if x = a then e else n.cache x
    since := fun x => if x = a ∧ (moved || confirmed) = true then t else n.since x
    sent := fun x => if x = a ∧ moved = true then 0 else n.sent x
    resolutionSerial :=
      if moved && keepM then min (2 ^ 64 - 1) (n.resolutionSerial + 1) else n.resolutionSerial
    owedNs := n.owedNs.filter fun p =>
      if p.1 = a then (p.2 == .multicastNs && keepM) || (p.2 == .unicastNs && keepU) else true }

/-- An accepted receive or confirmation can replace a retained failure row. -/
def NdState.setObservedEntry (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (confirmed : Bool) : NdState :=
  { n.setEntry t a e confirmed with
    failedUntil := fun x => if x = a then none else n.failedUntil x }

/-- A receive may decline to allocate a fresh cache entry. A listed router
can be declined when there is no place for a resolution-failure notice.
The decision is made against the cache before the receive. -/
def NdState.CanDecline (n : NdState) (c : Config) (a : Ip6) (e : Option Entry) : Prop :=
  c.allowClaimEviction = true ∧ n.cache a = none ∧
  (∃ en, e = some en ∧ (en.reach = .stale ∨ en.reach = .reachable)) ∧
  ((n.routers a).isNone = true ∨ c.resolutionOwedUp.any (· ≤ n.owedUp.length) = true)

def NdState.observe (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (declined : Bool) : NdState :=
  if declined then n else n.setObservedEntry t a e false

@[simp] theorem NdState.observe_own (n : NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) : (n.observe t a e declined).own = n.own := by
  cases declined <;> rfl

@[simp] theorem NdState.observe_owedNa (n : NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) : (n.observe t a e declined).owedNa = n.owedNa := by
  cases declined <;> rfl

@[simp] theorem NdState.observe_missedDeadline (n : NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) : (n.observe t a e declined).missedDeadline = n.missedDeadline := by
  cases declined <;> rfl

@[simp] theorem NdState.observe_ipv6Disabled (n : NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) : (n.observe t a e declined).ipv6Disabled = n.ipv6Disabled := by
  cases declined <;> rfl

@[simp] theorem NdState.observe_vars (n : NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) : (n.observe t a e declined).vars = n.vars := by
  cases declined <;> rfl

@[simp] theorem NdState.observe_retransChangedAt (n : NdState) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) :
    (n.observe t a e declined).retransChangedAt = n.retransChangedAt := by
  cases declined <;> rfl

def NdState.WithObservation (n : NdState) (c : Config) (t : Nat) (a : Ip6)
    (e : Option Entry) (declined : Bool) (next : NdState → Prop) : Prop :=
  (declined = true → n.CanDecline c a e) ∧ next (n.observe t a e declined)

/-- A failed resolution still suppresses a new request at clock `t`. -/
def NdState.CoolingDown (n : NdState) (a : Ip6) (t : Nat) : Prop :=
  ∃ expiry, n.failedUntil a = some expiry ∧ t < expiry

/-- Append upward reports to `owedUp`, dropping excess when optional capacity
`cap` is reached (`none` = unbounded). -/
def pushOwedUp (cap : Option Nat) (owed extra : List Up) : List Up :=
  if cap.any (· ≤ owed.length) then owed else owed ++ extra

@[simp] theorem pushOwedUp_nil (cap : Option Nat) (owed : List Up) :
    pushOwedUp cap owed [] = owed := by
  unfold pushOwedUp; split <;> simp

@[simp] theorem pushOwedUp_length_le (cap : Option Nat) (owed extra : List Up) :
    owed.length ≤ (pushOwedUp cap owed extra).length := by
  unfold pushOwedUp; split <;> simp

theorem pushOwedUp_length_le_add (cap : Option Nat) (owed extra : List Up) :
    (pushOwedUp cap owed extra).length ≤ owed.length + extra.length := by
  unfold pushOwedUp; split <;> simp

theorem pushOwedUp_perm {cap : Option Nat} {xs₁ xs₂ extra : List Up}
    (h : xs₁.Perm xs₂) :
    (pushOwedUp cap xs₁ extra).Perm (pushOwedUp cap xs₂ extra) := by
  unfold pushOwedUp
  rw [h.length_eq]
  split
  · exact h
  · exact h.append_right extra

/-- The Default Router List in its order with router `a` listed: in the
first empty place, or after the last place when none is empty. -/
def listRouter (places : List (Option Ip6)) (a : Ip6) : List (Option Ip6) :=
  match places.findIdx? (· = none) with
  | some i => places.set i (some a)
  | none => places ++ [some a]

/-- The Default Router List in its order with router `a`'s place emptied. -/
def unlistRouter (places : List (Option Ip6)) (a : Ip6) : List (Option Ip6) :=
  places.map fun p => if p = some a then none else p

/-- What a step's actions for neighbor `a` make the host do: solicitations
owed, the router removed from the Default Router List with the Destination
Cache entries that use it (`DestinationCache.dropRouter`), and IP told when
address resolution failed (dropping any pending unicast NA whose resolution
of `a` failed, RFC 4861 sections 7.2.2 and 7.2.4). Sending the queued packets
is IP's: they wait in IP. -/
def NdState.act (n : NdState) (a : Ip6) (acts : List Action) (cap : Option Nat := none) :
    NdState :=
  let removes := acts.contains .removeRouter
  let unreach := acts.contains .addressUnreachable
  { n with
    owedNa := if unreach then
        n.owedNa.filter (fun s => !(s.ip.src == a && !isUnspecified s.ip.src))
      else n.owedNa
    owedNs := n.owedNs ++ (acts.filter fun x => x == .multicastNs || x == .unicastNs).map (a, ·)
    routers := if removes then fun x => if x = a then none else n.routers x else n.routers
    routerPlaces := if removes then unlistRouter n.routerPlaces a else n.routerPlaces
    dest := if removes then n.dest.dropRouter a else n.dest
    owedUp := pushOwedUp cap n.owedUp
      (if unreach then [Up.unreachable a.toList] else []) }

/-- `d` is a default router the host may select from its Default Router List
(RFC 4861 section 6.3.6, `Host.SelectsRouter` over the routers listed):
`none` exactly when the list is empty; otherwise a listed router, one whose
Neighbor Cache entry is in a state other than INCOMPLETE when some listed
router's is, and when none is, the router selection in turn reaches
(`Host.nextInTurn`): the first in list order from the place after the last
router whose address resolution failed, wrapping.

  RFC text (verbatim):
  RFC 4861 6.3.6:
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
-/
def NdState.DefaultRouter (n : NdState) : Option Ip6 → Prop
  | none => ∀ a, n.routers a = none
  | some r => (n.routers r).isSome ∧
      ((∃ x en, (n.routers x).isSome ∧ n.cache x = some en ∧ en.reach ≠ .incomplete) →
        ∃ en, n.cache r = some en ∧ en.reach ≠ .incomplete) ∧
      ((¬ ∃ x en, (n.routers x).isSome ∧ n.cache x = some en ∧ en.reach ≠ .incomplete) →
        nextInTurn n.routerPlaces n.routerNext = some r)

/-- IP told the link's parameters naming the default router `d`
(`Up.parameters`), queued as `pushOwedUp` queues a report: with room under
`cap`, the notice is owed and `d` is the router IP was told of; without it,
nothing changes. -/
def NdState.tell (n : NdState) (cap : Option Nat) (d : Option Ip6) : NdState :=
  if cap.any (· ≤ n.owedUp.length) then n
  else { n with owedUp := n.owedUp ++ [Up.parameters (n.vars.parameters d)], routerTold := d }

/-- After a change of the Default Router List, from `n` to `n'`: the default
router the host selects, `d` (`DefaultRouter`; the event names it, so the log
determines the state), is handed up with the link's parameters when it is not
the one IP was told of (RFC 4861 section 5.2: for an off-link destination "the sender
selects a router from the Default Router List (following the rules described
in Section 6.3.6)"). -/
def NdState.RoutersChanged (n : NdState) (cap : Option Nat) (d : Option Ip6) (n' : NdState) : Prop :=
  n.DefaultRouter d ∧ n' = if d = n.routerTold then n else n.tell cap d

/-- A claim names the requester. A send has a pending solicitation, and
only a listed router can claim the router's wider choice of victims. -/
def EvictClaim.Allowed (n : NdState) (victim : Ip6) : EvictClaim → Prop
  | .peer requester => requester ≠ victim ∧ (n.routers requester).isNone = true
  | .send requester => requester ≠ victim ∧ (n.routers requester).isNone = true ∧
      ((requester, .multicastNs) ∈ n.owedNs ∨ (requester, .unicastNs) ∈ n.owedNs)
  | .router requester => requester ≠ victim ∧ (n.routers requester).isSome = true

/-- Apply the result of a neighbor timer. A terminal completion takes place
when its unreachable notice can be queued with the other reports. -/
def NdState.applyNud (n : NdState) (cap : Option Nat) (hold : Nat) (t : Nat) (a : Ip6) (ev : Event) :
    NdState :=
  let result := nudStep (n.cache a) ev
  let failed := result.2.contains .addressUnreachable
  if failed && cap.any (· ≤ n.owedUp.length) then n
  else
    let updated := (n.setEntry t a result.1 false).act a result.2 cap
    let timed := match ev with
      | .retransTimeout _ => { updated with since := fun x => if x = a then t else updated.since x }
      | _ => updated
    if failed then
      { timed with failedUntil := fun x =>
          if x = a then some (min (2 ^ 64 - 2) (t + hold)) else timed.failedUntil x }
    else timed

/-- Whether neighbor `a`'s timer `ev` ends its address resolution in failure
with room under `cap` to tell IP, `a` being a listed router: the host passes
over it (`passedNud`, `Host.passOver`) and selects a default router again,
handed up when it is not the one IP was told of (RFC 4861 section 6.3.6:
"Cycling through the router list in this case ensures that all available
routers are actively probed"). -/
def NdState.passesRouter (n : NdState) (cap : Option Nat) (a : Ip6) (ev : Event) : Bool :=
  (nudStep (n.cache a) ev).2.contains .addressUnreachable && !(cap.any (· ≤ n.owedUp.length)) &&
    (n.routers a).isSome

/-- The state after neighbor `a`'s timer `ev` at `t` (`applyNud`); when the
timer fails the address resolution of a listed router (`passesRouter`),
selection in turn starts after it (`Host.passOver`). -/
def NdState.passedNud (n : NdState) (c : Config) (t : Nat) (a : Ip6) (ev : Event) : NdState :=
  let n₁ := n.applyNud c.resolutionOwedUp c.unreachableMs t a ev
  if n.passesRouter c.resolutionOwedUp a ev = true then
    { n₁ with routerNext := passOver n₁.routerPlaces n₁.routerNext a }
  else n₁

/-- The state after neighbor `a`'s timer `ev` at `t` (`passedNud`); when the
timer passes over a listed router, the default router `router` the host then
selects is handed up with the link's parameters when it is not the one IP
was told of (`tell`). -/
def NdState.afterNud (n : NdState) (c : Config) (t : Nat) (a : Ip6) (ev : Event)
    (router : Option Ip6) : NdState :=
  let n₁ := n.passedNud c t a ev
  if n.passesRouter c.resolutionOwedUp a ev = true ∧ router ≠ n₁.routerTold then
    n₁.tell c.maxOwedUp router
  else n₁

/-- The tentative address `a`'s test becomes `d`. -/
def NdState.setTest (n : NdState) (a : Ip6) (d : Dad) : NdState :=
  { n with own := n.own.map fun o =>
      if o.address = a then
        (match o.status with
          | .tentative _ => { o with status := .tentative d }
          | .assigned _ => o)
      else o }

/-- The end of tentative address `a`'s test with verdict `v` (`TestEnds`),
its reports owed to IP, and recording `ipv6Disabled` when IPv6 operation is
disabled on the interface (RFC 4862 section 5.4.5, clearing pending IPv6
transmission/resolution obligations when IPv6 is disabled). -/
def NdState.Ends (c : Config) (n : NdState) (a : Ip6) (v : DadVerdict) (n' : NdState) : Prop :=
  ∃ own' reports, TestEnds n.own a (c.hardwareLinkLocal a) v own' reports ∧
    let disabled := reports.any fun | .duplicate _ d => d | _ => false
    let dis := n.ipv6Disabled || disabled
    n' = { n with
      own := if dis then own'.filter (fun o => match o.status with
        | .assigned _ => true | .tentative _ => false) else own'
      owedUp := pushOwedUp c.maxOwedUp n.owedUp (reports.map Up.report)
      owedNa := if dis then [] else n.owedNa
      owedNs := if dis then [] else n.owedNs
      cache := if dis then (fun _ => none) else n.cache
      failedUntil := if dis then (fun _ => none) else n.failedUntil
      ipv6Disabled := dis }

/-- The Default Router List is at its configured capacity (`≥ 2`) with every
place holding a distinct live router at time `t` (RFC 4861 section 6.3.4). -/
def routersFull (c : Config) (n : NdState) (t : Nat) : Prop :=
  ∃ limit, c.maxRouters = some limit ∧ 2 ≤ limit ∧
    ∃ rs : List Ip6, rs.Nodup ∧ rs.length = limit ∧
      ∀ r ∈ rs, (n.routers r).any (t < ·) = true

/-- What an accepted Neighbor Discovery message does at `t`, with the
IPv6 fields `ip` and ICMP octets `icmp` it came in, by its fixed part
`body` and the options acted on `os`.
* NS (RFC 4861 7.2.3, 7.2.4; RFC 4862 5.4.3): for a tentative target, the
  test's count (`dadOnNs`) and, on a verdict, its end; for an assigned one,
  the source's entry (`nsLearn`) and an advertisement owed (`Answers`).
* NA (RFC 4861 7.2.5; RFC 4862 5.4.4): for a tentative target, a duplicate
  (`dadOnNa`); for an assigned one, nothing; otherwise the target's entry
  (`naUpdate`), a solicited advertisement confirming reachability.
* RA (RFC 4861 6.3.4): the source's entry (`raLearn`), the variables
  (`raVariables`, a new ReachableTime meeting `ReachableTimeOk`), the
  source's place on the Default Router List (`routerUpdate`, omitting an
  unlisted positive-lifetime source when a bounded list is full of live
  routers), and the parameters with the default router selected owed to IP
  when LinkMTU or CurHopLimit change, or when the source joins or leaves the
  list and the default router is not the one IP was told of.
* Redirect (RFC 4861 8.3): the target's entry (`redirectLearn`) and the
  Destination Cache (`DestinationCache.redirect`).
* RS: a host acts on none. -/
def Accepts (c : Config) (n : NdState) (t : Nat) (ip : IpFields) (icmp : Bytes)
    (body : Body) (os : List Option') (n' : NdState) (declined : Bool := false)
    (selected : Option Ip6 := none) : Prop :=
  match body with
  | .ns target =>
    match n.test target with
    | some d =>
      if declined then False else
      if c.enhancedDad then
        match dadOnNsNonce ip.src (firstNonceSix os) (n.dadNonce target) d.sent with
        | .pending => n' = n
        | v => n.Ends c target v n'
      else
        let r := dadOnNs c.loopback ip.src d
        match r.2 with
        | .pending => n' = n.setTest target r.1
        | v => (n.setTest target r.1).Ends c target v n'
    | none =>
      if n.assigned target then
        n.WithObservation c t ip.src (nsLearn ip.src (slla os) (n.cache ip.src)) declined fun n1 =>
        if c.answerOnlyKnownNs then
          if isUnspecified ip.src then
            n' = { n1 with owedNa := n.owedNa ++ [⟨t, ip, icmp, target, none⟩] }
          else
            match nsReplyMac os (n.cache ip.src) with
            | some m => n' = { n1 with owedNa := n.owedNa ++ [⟨t, ip, icmp, target, some m⟩] }
            | none => n' = n1
        else
          n' = { n1 with owedNa := n.owedNa ++ [⟨t, ip, icmp, target, none⟩] }
      else if declined then False else n' = n
  | .na router solicited override target =>
    if declined then False else
    match n.test target with
    | some d => n.Ends c target (dadOnNa d) n'
    | none =>
      if n.assigned target then n' = n else
      let r := naUpdate router solicited override (tlla os) (n.cache target)
      let n1 := (n.setObservedEntry t target r.1
        (solicited && r.1.any (·.reach == .reachable))).act target r.2
      if r.2.contains .removeRouter then n1.RoutersChanged c.maxOwedUp selected n' else n' = n1
  /-
  `retransChangedAt` (the slack anchor of every RetransTimer deadline in
  `Overdue`) moves only when the advertisement changes RetransTimer. An
  advertisement repeating the value changes no deadline, so a stream of them
  cannot put off a solicitation forever. The timers it anchors are tagged
  `rfc_trigger timer` (`Ev.dadNs`, `Ev.nud`) in
  `RfcFormLinkClassWitnesses.lean`, with `ra_same_retrans_keeps_anchor`.
  -/
  /-

  RFC 4862, verbatim:

  5.4.2.  Sending Neighbor Solicitation Messages

     To check an address, a node sends DupAddrDetectTransmits Neighbor
     Solicitations, each separated by RetransTimer milliseconds.
  -/
  /-
  RFC 4861, verbatim:

  6.3.4.  Processing Received Router Advertisements

     To limit the storage needed for the Default Router List, a host MAY
     choose not to store all of the router addresses discovered via
     advertisements.  However, a host MUST retain at least two router
     addresses and SHOULD retain more.
  -/
  | .ra hop _ _ lifetime reachable retrans =>
    ∃ sample vars', ReachableTimeOk (raBaseReachableTime n.vars (reachable.getD 0)) sample ∧
      vars' = raVariables n.vars (hop.getD 0) (reachable.getD 0) (retrans.getD 0) (mtus os)
        (if c.configuredMtuBound then c.deviceMtu else maxEthernetMtu) sample ∧
      n.WithObservation c t ip.src (raLearn (slla os) (n.cache ip.src)) declined fun n1 =>
      let deadline := routerUpdate t lifetime (n.routers ip.src)
      let base : NdState := { n1 with
        vars := vars'
        ras := if lifetime = 0 then n.ras else n.ras ++ [t]
        retransChangedAt := if vars'.retransTimer ≠ n.vars.retransTimer then t else n.retransChangedAt }
      let changed := vars'.linkMtu ≠ n.vars.linkMtu ∨ vars'.curHopLimit ≠ n.vars.curHopLimit
      (n.routers ip.src = none ∧ 0 < lifetime ∧ routersFull c n t ∧
        let kept : NdState := { base with routers := n.routers, dest := n.dest }
        kept.DefaultRouter selected ∧ n' = if changed then kept.tell c.maxOwedUp selected else kept) ∨
      (¬ (n.routers ip.src = none ∧ 0 < lifetime ∧ routersFull c n t) ∧
        let listed : NdState := { base with
          routers := fun x => if x = ip.src then deadline else n.routers x
          routerPlaces :=
            if deadline.isNone then unlistRouter n.routerPlaces ip.src
            else if (n.routers ip.src).isNone then listRouter n.routerPlaces ip.src
            else n.routerPlaces
          dest := if (n.routers ip.src).isSome && deadline = none then n.dest.dropRouter ip.src else n.dest }
        listed.DefaultRouter selected ∧
          n' = if changed ∨ ((n.routers ip.src).isSome ≠ deadline.isSome ∧ selected ≠ n.routerTold) then
            listed.tell c.maxOwedUp selected else listed)
  | .redirect target destination =>
    n.WithObservation c t target (redirectLearn target destination (tlla os) (n.cache target)) declined fun n1 =>
      n' = { n1 with dest := n.dest.redirect destination target }
  | .rs => if declined then False else n' = n

/-! ## The events -/

/-- Which link-generated frame the layer below refused without octets
(RFC 1122 section 3.4), consuming that pending output so the link does not spin. -/
inductive OwnRefused where
  | keep
  | reply (r : Request) (w : Bytes)
  | request (t : Nat) (target : Bytes) (req : Arp.Packet) (r : Request) (w : Bytes)
  | na (t : Nat) (s : Solicited) (reply : Reply) (opts : List RawOption) (ip : IpFields)
      (icmp : Bytes) (r : Request) (w : Bytes)
  | ns (t : Nat) (target : Ip6) (act : Action) (opts : List RawOption) (ip : IpFields)
      (icmp : Bytes) (r : Request) (w : Bytes)
  /-- The Duplicate Address Detection solicitation for `a` that was due at
  `t`: refused, it is not counted, and the next goes `RetransTimer` later. -/
  | dadNs (t : Nat) (a : Ip6)
  | rs (t : Nat) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes)

/-- Timestamp of an `OwnRefused` event, matching the underlying own-output event. -/
def OwnRefused.time : OwnRefused → Option Nat
  | .keep | .reply .. => none
  | .request t .. | .na t .. | .ns t .. | .dadNs t .. | .rs t .. => some t

/-- What happens at the host's sides. -/
inductive Ev where
  /-- A station event (`Station.Step`). -/
  | station (e : Station.Ev)
  /-- An incoming IPv6 Ethernet frame silently dropped while IPv6 operation is
  disabled on the interface (RFC 4862 section 5.4.5). -/
  | ipv6DisabledDrop (b : Bytes) (f : Frame)
  /-- Time passes to `t`. -/
  | tick (t : Nat)
  /-- The local retry policy ended an IPv4 address resolution at the current clock. -/
  | arpResolutionFailed (nextHop : Bytes)
  /-- A frame carrying a Neighbor Discovery message, at `t`, its outcome,
  whether a hardware link-local duplicate disables IPv6 (RFC 4862 section 5.4.5)
  or its proposed cache entry was declined, and the default router the host
  selects after it (`NdState.DefaultRouter`; read when the message changes the
  Default Router List or the variables IP is told of). -/
  | nd (b : Bytes) (f : Frame) (t : Nat) (ip : IpFields) (icmp : Bytes) (out : Outcome)
      (disableIpv6 : Bool := false) (declined : Bool := false) (router : Option Ip6 := none)
  /-- The advertisement answering the owed solicitation `s`, at `t`. -/
  | na (t : Nat) (s : Solicited) (reply : Reply) (opts : List RawOption) (ip : IpFields)
      (icmp : Bytes) (r : Request) (w : Bytes)
  /-
  RFC 4861, verbatim:

  7.2.2.  Sending Neighbor Solicitations

     While waiting for address resolution to complete, the sender MUST,
     for each neighbor, retain a small queue of packets waiting for
     address resolution to complete.  The queue MUST hold at least one
     packet, and MAY contain more.  However, the number of queued packets
     per neighbor SHOULD be limited to some small value.  When a queue
     overflows, the new arrival SHOULD replace the oldest entry.
  -/
  /-- Dropping an unresolved unicast solicited Neighbor Advertisement awaiting
  Neighbor Discovery resolution when another unresolved advertisement remains
  queued, at `t` (RFC 4861 sections 7.2.2 and 7.2.4). -/
  | dropUnresolvedNa (t : Nat) (s : Solicited)
  /-
  RFC 4861, verbatim:

  7.2.4.  Sending Solicited Neighbor Advertisements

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
  /-- Dropping an unresolved unicast solicited Neighbor Advertisement for an
  anycast target whose `MAX_ANYCAST_DELAY_TIME` window expired before address
  resolution completed, at `t` (RFC 4861 section 7.2.4). -/
  | expireUnresolvedAnycastNa (t : Nat) (s : Solicited)
  /-- Refreshing a queued unicast solicited Neighbor Advertisement's link-layer
  destination from a resolved Neighbor Cache entry. Untimed: it is the host's
  own bookkeeping and puts nothing on the wire, so an advertisement a deferral
  moved may be retargeted before it goes (`Rfc.Worth`). -/
  | retargetNa (s : Solicited) (m : Mac)
  /-- An owed solicitation for `target`, at `t`. -/
  | ns (t : Nat) (target : Ip6) (act : Action) (opts : List RawOption) (ip : IpFields)
      (icmp : Bytes) (r : Request) (w : Bytes)
  /-- An owed solicitation the host cannot send at `t`: it has no assigned
  address to send it from (`solicitationSource`). -/
  | nsUnsendable (t : Nat) (target : Ip6) (act : Action)
  /-- A Duplicate Address Detection solicitation for `a`, at `t`. -/
  | dadNs (t : Nat) (a : Ip6) (opts : List RawOption) (ip : IpFields) (icmp : Bytes)
      (r : Request) (w : Bytes)
  /-- The end of `a`'s test at `t` (`dadDone`). -/
  | dadEnd (t : Nat) (a : Ip6)
  /-- A Router Solicitation at `t`. -/
  | rs (t : Nat) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes)
  /-- A Neighbor Cache timer for `a` at `t`; `router` is the default router
  the host selects after when the timer fails the address resolution of a
  listed router (`NdState.passesRouter`). -/
  | nud (t : Nat) (a : Ip6) (ev : Event) (router : Option Ip6 := none)
  /-- Address resolution for `a` starts at `t`. -/
  | resolve (t : Nat) (a : Ip6)
  /-- IP's send of an IPv6 datagram to the next hop `hop`, as the frame `w`, at `t`. -/
  | send6 (t : Nat) (f : StackBoundary.Frame) (hop : Ip6) (r : Request) (w : Bytes)
  /-- Garbage collection of the Neighbor Cache entry of `a` at `t` (RFC 4861
  section 5.3). -/
  | collect (t : Nat) (a : Ip6)
  /-- Claim-governed Neighbor Cache eviction of `a` at `t` under
  `allowClaimEviction`. -/
  | evict (t : Nat) (claim : EvictClaim) (a : Ip6)
  /-- Garbage collection of the Destination Cache entry of `d` (RFC 4861
  section 5.3). -/
  | collectDest (d : Ip6)
  /-- Dropping a Default Router List entry at `t` while retaining at least two
  live others (RFC 4861 section 6.3.4, `RouterRetention`). -/
  | collectRouter (t : Nat) (a : Ip6) (router : Option Ip6 := none)
  /-- Router `a`'s lifetime ends at `t`; `router` is the default router the
  host selects after (`NdState.DefaultRouter`). -/
  | routerExpires (t : Nat) (a : Ip6) (router : Option Ip6 := none)
  /-- Address lifetimes at `t` (`Ages`). -/
  | age (t : Nat) (own' : List OwnAddress) (reports : List StackBoundary.AddressReport)
  /-- IP's IPv4 address request. -/
  | address4 (rq : StackBoundary.Address4Request)
  /-- IP's address request at `t`. -/
  | request (t : Nat) (rq : StackBoundary.AddressRequest) (own' : List OwnAddress)
      (reports : List StackBoundary.AddressReport)
  /-- Reachability advice from above at `t`. -/
  | confirm (t : Nat) (cf : StackBoundary.Confirm)
  /-- Read-only query of what became of an IPv6 address. -/
  | queryReport (address : List UInt8) (rep : Option StackBoundary.AddressReport)
  /-- Read-only query of the link parameters. -/
  | queryParameters (p : StackBoundary.LinkParameters)
  /-- A SEND refused by the link under an RFC limit or unresolvable state. -/
  | sendRefused (nextHop : List UInt8) (bytes : Nat) (f : StackBoundary.SendRefusal)
  /-- A SEND whose frame the layer below refused without octets. -/
  | deviceRefusedSend (nextHop : List UInt8) (bytes : Nat) (f : StackBoundary.SendRefusal)
  /-- An own frame of the link that the layer below refused without octets. -/
  | deviceRefusedOwn (f : StackBoundary.SendRefusal) (dropped : OwnRefused := .keep)
  /-- The layer below answered "later" at `t` for the frame offered: the
  device can take no frame at `t`. -/
  | deferred (t : Nat)
  /-- Something owed to IP, handed up. The selected router is recorded
  when the pop makes room for a report. -/
  | up (u : Up) (selected : Option Ip6 := none)
  /-- A packet arriving on a bare IP medium (no Ethernet framing). -/
  | bareIpIn (b : Bytes) (out : Option (StackBoundary.IpInput Bytes))
  /-- A packet sent on a bare IP medium (no Ethernet framing). -/
  | bareIpOut (f : StackBoundary.Frame)

/-- The status report for an IPv6 address `a` in state `q`. -/
def State.reportOf (q : State) (a : List UInt8) : Option StackBoundary.AddressReport :=
  if q.nd.own.any fun o => o.address.toList == a && match o.status with
      | .assigned _ => true
      | .tentative _ => false then
    some (.assigned a)
  else match q.dups.find? fun d => d.1.toList == a with
    | some (_, dis) => some (.duplicate a dis)
    | none => none

/-- An observed IPv4 resolution failure still suppresses retries for this next hop. -/
def State.ArpCoolingDown (q : State) (nextHop : Bytes) : Prop :=
  ∃ expiry, (nextHop, expiry) ∈ q.failed4 ∧ q.arp.clock < expiry

/-- A resolution round has at least three attempts, with the last one unanswered
for a full retry interval. Learning the target ends its unanswered round.
Only attempts after a previous failure's expiry count. -/
def State.ArpRetriesExhausted (q : State) (nextHop : Bytes) : Prop :=
  let since := (q.failed4.find? (fun row => row.1 == nextHop)).map Prod.snd |>.getD 0
  let attempts := (q.arp.unanswered.filter (fun row => decide (row.1 = nextHop ∧ since ≤ row.2))).map Prod.snd
  3 ≤ attempts.length ∧ ∃ last, attempts.getLast? = some last ∧ last + 1000 ≤ q.arp.clock

/-- Whether the link may refuse a SEND of `bytes` octets to `nextHop` with
`f` under RFC 894, RFC 826, RFC 2464 section 2, RFC 4291 sections 2.5.2 and
2.5.3, and RFC 4861 section 7.2.2. Exhausting the local token supply
is a local network error for an IPv6 hop that requires a new episode. -/
def SendRefusable (c : Config) (q : State) (nextHop : List UInt8) (bytes : Nat)
    (f : StackBoundary.SendRefusal) : Prop :=
  (f = .tooLarge ∧
    ((nextHop.length = 4 ∧ c.deviceMtu < bytes) ∨
     (nextHop.length = 16 ∧ q.nd.vars.linkMtu < bytes))) ∨
  (f = .localNetwork ∧ nextHop.length = 4 ∧ nextHop ≠ [255, 255, 255, 255] ∧
    byteAt nextHop 0 / 16 ≠ 14 ∧
    (¬ ∃ ea ∈ q.arp.table, ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = nextHop) ∧
      (q.addrs4 = [] ∨ q.ArpCoolingDown nextHop)) ∨
  (f = .localNetwork ∧ nextHop.length = 16 ∧ q.nd.ipv6Disabled = true) ∨
  (f = .localNetwork ∧ ∃ hop : Ip6, hop.toList = nextHop ∧ isMulticast hop = false ∧
    (hop = unspecified ∨ hop = loopback ∨
      ((match q.nd.cache hop with
        | some en => en.reach = .incomplete
        | none => true) ∧
       (((¬ ∃ a, q.nd.assigned a = true) ∧
         (¬ ∃ o ∈ q.nd.own, ∃ d, o.status = .tentative d)) ∨
        (q.nd.cache hop = none ∧
          (q.nd.CoolingDown hop q.arp.clock ∨ (c.bareIp = false ∧ q.nd.resolutionSerial = 2 ^ 64 - 1)))))))

/-- The state at a timed event at `t`: the clock moved to `t`. -/
def State.at (q : State) (t : Nat) : State := { q with arp := { q.arp with clock := t } }

/-
RFC 4861, verbatim:

6.3.5.  Timing out Prefixes and Default Routers

   Whenever the Lifetime of an entry in the Default Router List expires,
   that entry is discarded.
-/
/- A Default Router List entry is a timer: one still listed `c.timerSlack`
past the end of its lifetime is overdue (the last disjunct). -/
/-
RFC 4861, verbatim:

7.2.2.  Sending Neighbor Solicitations

   While awaiting a response, the sender SHOULD retransmit Neighbor
   Solicitation messages approximately every RetransTimer milliseconds,
   even in the absence of additional traffic to the neighbor.
-/
/- An owed solicitation is due RetransTimer after the later of its
neighbor's last solicitation and its entry's timer (the third disjunct):
its own times only, so solicitations to other neighbors never put it off. -/
/-
A deferral moves a frame's deadline, and only a frame's: the layer below
answered "later" at `t - 1` (`Ev.deferred`), so a solicitation, Duplicate
Address Detection solicitation or anycast advertisement due by `t - 1` may
go at `t`. A frame due before `t - 1` is moved only when the layer below
deferred at every time since its deadline: the deferral's own step reads the
deadlines at `t - 1` first (`missedAt`), and a frame not moved there was
missed then. A solicitation is moved only when an address was assigned at
`t - 1` to send it from: without one it could not have gone then
(`nsUnsendable` makes no frame), and the deferral did not delay it. No other
timer moves, and nothing moves past the time after the last deferral.
-/
/-- The layer below deferred at `t - 1`, a frame due by `due` was due by
then, and `src` held at the deferral. -/
def NdState.Moved (n : NdState) (t due : Nat) (src : Bool → Prop) : Prop :=
  ∃ s, n.deferrals (t - 1) = some s ∧ due ≤ t - 1 ∧ src s

/-- `n` with the layer below's "later" at `t` recorded, `src` saying
whether an address was assigned then. -/
def NdState.withDeferral (n : NdState) (t : Nat) (src : Bool) : NdState :=
  { n with deferrals := fun x => if x = t then some src else n.deferrals x }

/-- The advertisement `reply` sent at `t` answers the solicitation `s`
(`Host.Answers`); or a deferral moved it to `t` (`NdState.Moved`), and it
answers `s` as it would have at the end of its window, the time the
deferral moved it from. -/
def NaAnswers (c : Config) (n : NdState) (s : Solicited) (t : Nat) (reply : Reply) : Prop :=
  Answers false c.station.recog.station (fun a => n.own.any fun o => o.address == a && o.anycast)
      (fun _ => false) [(s.received, s.ip.src, s.ip.dst, s.target)] [(t, reply)] ∨
    (n.Moved t (s.received + maxAnycastDelayTime) (fun _ => True) ∧
      Answers false c.station.recog.station (fun a => n.own.any fun o => o.address == a && o.anycast)
        (fun _ => false) [(s.received, s.ip.src, s.ip.dst, s.target)]
        [(s.received + maxAnycastDelayTime, reply)])

/-- Whether any active Neighbor Discovery timer in `n` has already passed its
deadline plus `c.timerSlack` at time `t` (while IPv6 is enabled), a frame
moved by a deferral (`NdState.Moved`) not counting at `t`. -/
def NdState.Overdue (c : Config) (n : NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧ (
    (∃ a d, n.test a = some d ∧
      ((d.sent < c.transmits ∧
        max (max (match (n.dadTimes a).getLast? with
          | none => n.started a
          | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt +
          c.timerSlack < t ∧
        ¬ n.Moved t (max (max (match (n.dadTimes a).getLast? with
          | none => n.started a
          | some prev => prev + n.vars.retransTimer) (n.dadRetryAt a)) n.retransChangedAt +
          c.timerSlack) (fun _ => True)) ∨
       (d.sent = c.transmits ∧
        max ((n.dadTimes a).getLast?.getD 0 + n.vars.retransTimer) n.retransChangedAt + c.timerSlack < t))) ∨
    (∃ a en, n.cache a = some en ∧
      ((en.reach = .delay ∧ n.since a + delayFirstProbeTime + c.timerSlack < t) ∨
       ((en.reach = .incomplete ∨ en.reach = .probe) ∧
        (a, .multicastNs) ∉ n.owedNs ∧ (a, .unicastNs) ∉ n.owedNs ∧
        max (n.since a + n.vars.retransTimer) n.retransChangedAt + c.timerSlack < t))) ∨
    (∃ a act, (a, act) ∈ n.owedNs ∧
      max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt +
        c.timerSlack < t ∧
      ¬ n.Moved t (max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer)
        n.retransChangedAt + c.timerSlack) (· = true)) ∨
    (∃ s ∈ n.owedNa, (n.own.any fun o => o.address == s.target && o.anycast) = true ∧
      (isUnspecified s.ip.src = true ∨ (n.cache s.ip.src).any (·.reach != .incomplete) = true) ∧
      s.received + maxAnycastDelayTime < t ∧
      ¬ n.Moved t (s.received + maxAnycastDelayTime) (fun _ => True)) ∨
    (∃ a d, n.routers a = some d ∧ d + c.timerSlack < t))

/-- The last disjunct of `Overdue`'s five first (the router deadline), for
case splits that treat it on its own. -/
theorem or5_last {P1 P2 P3 P4 P5 : Prop} (h : P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5) :
    P5 ∨ P1 ∨ P2 ∨ P3 ∨ P4 := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inl h

/-- Replacing the Default Router List and Destination Cache creates no
overdue timer when every router of the new list is either one of the old
list with the same deadline or not yet invalid at `t`. -/
theorem overdue_of_routers_update (c : Config) (n : NdState)
    (t : Nat) (r : Ip6 → Option Nat) (d : DestinationCache)
    (hr : ∀ a dd, r a = some dd → n.routers a = some dd ∨ t ≤ dd)
    (h : ({ n with routers := r, dest := d } : NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | h2 | h3 | h4 | ⟨a, dd, hra, hlt⟩⟩
  · exact ⟨hen, Or.inl h1⟩
  · exact ⟨hen, Or.inr (Or.inl h2)⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
  · rcases hr a dd hra with hold | hle
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, dd, hold, hlt⟩)))⟩
    · omega

/-- Removing routers (`collectRouter`, `routerExpires`) creates no overdue
timer. -/
theorem overdue_of_routers_sub (c : Config) (n : NdState)
    (t : Nat) (r : Ip6 → Option Nat) (d : DestinationCache)
    (hr : ∀ a dd, r a = some dd → n.routers a = some dd)
    (h : ({ n with routers := r, dest := d } : NdState).Overdue c t) :
    n.Overdue c t :=
  overdue_of_routers_update c n t r d (fun a dd h => Or.inl (hr a dd h)) h

/-- `m` records whether a deadline has been missed by time `t`: either one was
already missed, or some active Neighbor Discovery timer is overdue at `t`. -/
def missedAt (c : Config) (n : NdState) (t : Nat) (m : Bool) : Prop :=
  m = true ↔ (n.missedDeadline = true ∨ n.Overdue c t)

theorem exists_missedAt (c : Config) (n : NdState) (t : Nat) : ∃ m : Bool, missedAt c n t m := by
  classical
  exact ⟨n.missedDeadline || decide (n.Overdue c t), by simp [missedAt]⟩

/-- An owed solicitation goes from the address `src` assigned to the
interface, to the target's solicited-node group or, probing, to the target
itself at its cached link-layer address. -/
def NsAddressed (n : NdState) (target : Ip6) (act : Action) (ip : IpFields) (r : Request) :
    Prop :=
  (∃ prompt, solicitationSource n.assigned prompt ip.src) ∧
  match act with
  | .multicastNs => ip.dst = solicitedNode target
  | .unicastNs => ip.dst = target ∧ ∃ en m, n.cache target = some en ∧
      en.linkAddr = some m ∧ r.dst = m
  | _ => False

/-- Keep only queued Neighbor Advertisements whose target is still an assigned
address in `own` (RFC 4861 section 7.2.4, RFC 4862 section 2). -/
def filterAssignedNa (own : List OwnAddress) (owed : List Solicited) : List Solicited :=
  owed.filter fun s => own.any fun o =>
    o.address == s.target && match o.status with
      | .assigned _ => true
      | .tentative _ => false

/-- Link-layer destination requirement for a unicast solicited Neighbor
Advertisement: under the canonical profile the Neighbor Cache holds a resolved
entry with link address `r.dst`; under `answerOnlyKnownNs`, `r.dst` equals the
queued reply's `replyMac` and agrees with any resolved Neighbor Cache entry. -/
def NaUnicastDstOk (c : Config) (n : NdState) (s : Solicited) (ip : IpFields)
    (r : Request) : Prop :=
  isMulticast ip.dst = false →
    if c.answerOnlyKnownNs then
      s.replyMac = some r.dst ∧
      ∀ en m, n.cache ip.dst = some en → en.reach ≠ .incomplete → en.linkAddr = some m → r.dst = m
    else
      ∃ en m, n.cache ip.dst = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m ∧ r.dst = m

/-- State transition when the layer below refuses one of the link's own frames
without octets: either no state change (`OwnRefused.keep`) or consuming that
pending output exactly as the corresponding own-output event would. -/
def StepOwn (c : Config) (q : State) : OwnRefused → State → Prop
  | .keep, q' => q' = q
  | .reply r w, q' => ∃ arp' m, Station.Step (q.station c) q.arp (.reply r w) arp' ∧
      m = q.nd.missedDeadline ∧ q' = { q with arp := arp', nd := { q.nd with missedDeadline := m } } ∧
      c.bareIp = false
  | .request t target req r w, q' => ∃ arp' m, Station.Step (q.station c) q.arp (.request t target req r w) arp' ∧
      missedAt c q.nd t m ∧ q' = { q with arp := arp', nd := { q.nd with missedDeadline := m } } ∧
      c.bareIp = false
  | .na t s reply opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      NaAnswers c q.nd s t reply ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) (.answers s.ip s.icmp)
        (.na reply.router reply.solicited reply.override reply.target) opts ip icmp r w ∧
      ip.dst = reply.destination ∧
      NaUnicastDstOk c q.nd s ip r ∧
      hasOption opts optTargetLinkAddr = reply.tlla.isSome ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .ns t target act opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      (target, act) ∈ q.nd.owedNs ∧
      NsAddressed q.nd target act ip r ∧
      NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes target).getLast?.toList ++ [t]) ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns target) opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        owedNs := q.nd.owedNs.erase (target, act)
        nsTimes := fun x => if x = target then q.nd.nsTimes x ++ [t] else q.nd.nsTimes x
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }
  /-
  RFC 4862, verbatim:

  5.4.2.  Sending Neighbor Solicitation Messages

     To check an address, a node sends DupAddrDetectTransmits Neighbor
     Solicitations, each separated by RetransTimer milliseconds.
  -/
  /- A refused solicitation was not sent: the test's count stays, so the
  address is never assigned with fewer than DupAddrDetectTransmits
  solicitations on the wire; the next try is RetransTimer later. -/
  | .dadNs t a, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      ∃ d, q.nd.test a = some d ∧
      d.sent < c.transmits ∧
      let due := max (match (q.nd.dadTimes a).getLast? with
        | none => q.nd.started a
        | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt a)
      due ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        dadRefused := fun x => if x = a then some t else q.nd.dadRefused x
        missedDeadline := m } }
  | .rs t opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      (∃ e, (q.nd.enabled = some e ∨ e ∈ q.nd.dadFinished) ∧
        RsTimes e (q.nd.rs ++ [t]) q.nd.ras) ∧ ip.dst = allRouters ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none .rs opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with rs := q.nd.rs ++ [t], missedDeadline := m } }

/-
The medium. Every event that reads octets from below as an Ethernet
frame (the station's frame events, `ipv6DisabledDrop`, `nd`) or writes an
Ethernet, ARP or Neighbor Discovery frame (the station's `reply`, `request`,
`send`, and `na`, `ns`, `dadNs`, `rs`, `resolve`, `send6`) needs
`c.bareIp = false`: on a bare IP medium the octets are an IP datagram, which
goes to IP whole (`bareIpIn`), and IP's datagrams go out as they are
(`bareIpOut`). Without the guard a bare IP datagram could be read as a short
or foreign Ethernet frame and discarded. The negative witnesses are
`bare_station_refused`, `bare_ack_not_bad`, `bare_ack_not_ethernet_ip`,
`bare_nd_refused` and `bare_ipv6DisabledDrop_refused` in
`RfcFormLinkClassWitnesses.lean`; the medium is not a timer or a drain, so
it has no `rfc_trigger` kind.
-/
/-

RFC 1122, verbatim:

2.4  LINK/INTERNET LAYER INTERFACE

     Although the IP layer does not generally know link layer
     addresses (since every different network medium typically has
     a different address format), the broadcast address on a
     broadcast-capable medium is an important special case.

RFC 791, verbatim:

3.1.  Internet Header Format

  All hosts must be prepared
  to accept datagrams of up to 576 octets (whether they arrive whole
  or in fragments).
-/
/-- The victim states each authorized claim may remove. Evicting a pending
resolution also queues its terminal notice. -/
def EvictClaim.Removes (claim : EvictClaim) (c : Config) (q : State)
    (t : Nat) (a : Ip6) (m : Bool) (q' : State) : Prop :=
  match claim with
  | .peer _ =>
      ∃ en, q.nd.cache a = some en ∧ en.reach = .stale ∧
        (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs ∧
        q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }
  | .send _ =>
      (∃ en, q.nd.cache a = some en ∧ en.reach = .stale ∧
        (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs ∧
        q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }) ∨
      (∃ en, q.nd.cache a = some en ∧ en.reach = .incomplete ∧
        !(c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) ∧
        let n1 := q.nd.setEntry t a none false
        q' = { q.at t with nd := { n1 with
          owedUp := n1.owedUp ++ [Up.unreachable a.toList]
          missedDeadline := m } })
  | .router _ =>
      (∃ en, q.nd.cache a = some en ∧ en.reach = .incomplete ∧
        !(c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) ∧
        let n1 := q.nd.setEntry t a none false
        q' = { q.at t with nd := { n1 with
          owedUp := n1.owedUp ++ [Up.unreachable a.toList]
          missedDeadline := m } }) ∨
      (∃ en, q.nd.cache a = some en ∧
        (en.reach = .stale ∨ en.reach = .reachable ∨ en.reach = .delay ∨ en.reach = .probe) ∧
        q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }) ∨
      (q.nd.cache a = none ∧ (q.nd.failedUntil a).isSome = true ∧
        q' = { q.at t with nd := { q.nd with
          failedUntil := fun x => if x = a then none else q.nd.failedUntil x
          missedDeadline := m } })

/-- One event, over the host's state, by the rules of `rfc/link`. -/
def Step (c : Config) (q : State) : Ev → State → Prop
  | .station e, q' => ∃ arp' m, Station.Step (q.station c) q.arp e arp' ∧
      (match e with
       | .arp _ _ t _ _ | .request t _ _ _ _ | .flush t _ _ => missedAt c q.nd t m
       | _ => m = q.nd.missedDeadline) ∧
      q' = { q with arp := arp', nd := { q.nd with missedDeadline := m } } ∧
      (∀ b f out, e = .ip b f out →
        ¬ (c.station.recog.Recognizes f.dst ∧ ∃ ip icmp, CarriesNd b f ip icmp) ∧
        (q.nd.ipv6Disabled = false ∨ ¬ ∃ data, f.payload = .typed etherTypeIPv6 data)) ∧
      (e = .taken ∨ c.bareIp = false)
  | .ipv6DisabledDrop b f, q' => c.bareIp = false ∧ q.nd.ipv6Disabled = true ∧
      Eth.Receives b (.ok f) ∧ (∃ data, f.payload = .typed etherTypeIPv6 data) ∧ q' = q
  | .tick t, q' => q.arp.clock ≤ t ∧ ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with missedDeadline := m } }
  | .arpResolutionFailed nextHop, q' =>
      c.bareIp = false ∧ nextHop.length = 4 ∧ nextHop ≠ [255, 255, 255, 255] ∧
      byteAt nextHop 0 / 16 ≠ 14 ∧ ¬ q.ArpCoolingDown nextHop ∧
      q.ArpRetriesExhausted nextHop ∧
      (¬ ∃ ea ∈ q.arp.table, ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = nextHop) ∧
      ¬ c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) ∧
      q' = { q with
        failed4 := (nextHop, min (2 ^ 64 - 1) (q.arp.clock + c.unreachableMs)) ::
          q.failed4.filter (fun row => row.1 != nextHop)
        nd := { q.nd with owedUp := q.nd.owedUp ++ [.unreachable nextHop] } }
  /-
  RFC 4291, verbatim:

  2.5.3.  The Loopback Address

     The loopback address must not be used as the source address in IPv6
     packets that are sent outside of a single node.  An IPv6 packet with
     a destination address of loopback must never be sent outside of a
     single node and must never be forwarded by an IPv6 router.  A packet
     received on an interface with a destination address of loopback must
     be dropped.

  2.7.  Multicast Addresses

     Multicast addresses must not be used as source addresses in IPv6
     packets or appear in any Routing header.
  -/
  | .nd b f t ip icmp out disableIpv6 declined router, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ CarriesNd b f ip icmp ∧
      c.station.recog.Recognizes f.dst ∧
      (if q.nd.ipv6Disabled = false ∧ Identifies q.nd.own (fun _ => false) ip.dst ∧
          isLoopback ip.src = false ∧ isMulticast ip.src = false then
          if c.configuredMtuBound || c.enhancedDad then
            Nd.ReceivesConfiguredFor c.enhancedDad (q.nd.rx c t) ip icmp out
          else
            Nd.Receives (q.nd.rx c t) ip icmp out
        else out = .discard) ∧
      ∃ m, missedAt c q.nd t m ∧
      match out with
      | .discard => if declined then False else
          disableIpv6 = false ∧ q' = { q.at t with nd := { q.nd with missedDeadline := m } }
      | .accept body os => ∃ n', Accepts c q.nd t ip icmp body os n' declined router ∧
          n'.ipv6Disabled = (q.nd.ipv6Disabled || disableIpv6) ∧
          let newDups := match body with
            | .ns target | .na _ _ _ target =>
              if q.nd.tentative target && !n'.tentative target && !n'.assigned target then
                let dis := n'.ipv6Disabled && c.hardwareLinkLocal target
                if q.dups.any (fun p => p.1 == target) then q.dups else q.dups ++ [(target, dis)]
              else q.dups
            | _ => q.dups
          q' = { q.at t with nd := { n' with missedDeadline := n'.missedDeadline || m }, dups := newDups }
      | .routerRedirect => False
  | .na t s reply opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      NaAnswers c q.nd s t reply ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) (.answers s.ip s.icmp)
        (.na reply.router reply.solicited reply.override reply.target) opts ip icmp r w ∧
      ip.dst = reply.destination ∧
      NaUnicastDstOk c q.nd s ip r ∧
      hasOption opts optTargetLinkAddr = reply.tlla.isSome ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .dropUnresolvedNa t s, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      isUnspecified s.ip.src = false ∧ (q.nd.cache s.ip.src).all (·.reach == .incomplete) ∧
      (∃ s' ∈ pre ++ post, isUnspecified s'.ip.src = false ∧
        (q.nd.cache s'.ip.src).all (·.reach == .incomplete)) ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .expireUnresolvedAnycastNa t s, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      (q.nd.own.any fun o => o.address == s.target && o.anycast) = true ∧
      s.received + maxAnycastDelayTime < t ∧
      isUnspecified s.ip.src = false ∧ (q.nd.cache s.ip.src).all (·.reach == .incomplete) ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .retargetNa s mac, q' => c.answerOnlyKnownNs = true ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post, q.nd.owedNa = pre ++ s :: post ∧
      isUnspecified s.ip.src = false ∧
      (∃ en, q.nd.cache s.ip.src = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some mac) ∧
      q' = { q with nd := { q.nd with
        owedNa := pre ++ { s with replyMac := some mac } :: post } }
  | .ns t target act opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      (target, act) ∈ q.nd.owedNs ∧
      NsAddressed q.nd target act ip r ∧
      NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes target).getLast?.toList ++ [t]) ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns target) opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        owedNs := q.nd.owedNs.erase (target, act)
        nsTimes := fun x => if x = target then q.nd.nsTimes x ++ [t] else q.nd.nsTimes x
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }
  | .nsUnsendable t target act, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      (target, act) ∈ q.nd.owedNs ∧
      (¬ ∃ a, q.nd.assigned a = true) ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        owedNs := q.nd.owedNs.erase (target, act)
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }
  | .dadNs t a opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      ∃ d, q.nd.test a = some d ∧
      d.sent < c.transmits ∧
      let due := max (match (q.nd.dadTimes a).getLast? with
        | none => q.nd.started a
        | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt a)
      due ≤ t ∧
      ip.src = unspecified ∧ ip.dst = solicitedNode a ∧
      (c.enhancedDad = true → opts = dadNonceOptions (q.nd.dadNonce a)) ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns a) opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd.setTest a { d with sent := d.sent + 1 } with
        dadTimes := fun x => if x = a then q.nd.dadTimes x ++ [t] else q.nd.dadTimes x
        dadRefused := fun x => if x = a then none else q.nd.dadRefused x
        missedDeadline := m } }
  | .dadEnd t a, q' => q.arp.clock ≤ t ∧ ∃ d, q.nd.test a = some d ∧
      dadDone c.transmits q.nd.vars.retransTimer ((q.nd.dadTimes a).getLast?.getD 0) t d = .unique ∧
      ∃ n' m, q.nd.Ends c a .unique n' ∧ missedAt c q.nd t m ∧
      q' = { q.at t with nd := { n' with
        dadFinished := n'.dadFinished ++ [t]
        missedDeadline := n'.missedDeadline || m } }
  | .rs t opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      (∃ e, (q.nd.enabled = some e ∨ e ∈ q.nd.dadFinished) ∧
        RsTimes e (q.nd.rs ++ [t]) q.nd.ras) ∧ ip.dst = allRouters ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none .rs opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with rs := q.nd.rs ++ [t], missedDeadline := m } }
  /-
  A timer's event (tagged `rfc_trigger timer Ev.nud` on
  `delay_retrans_refused`). `retransTimeout` is the timer of an entry that
  sends solicitations (INCOMPLETE, section 7.2.2; PROBE, section 7.3.3); a
  DELAY or REACHABLE entry has no RetransTimer, so it cannot restart that
  entry's timer (a DELAY entry must become PROBE after
  DELAY_FIRST_PROBE_TIME).
  -/
  /-

  RFC 4861, verbatim:

  7.3.3.  Node Behavior

     If the entry is still in
     the DELAY state when the timer expires, the entry's state changes to
     PROBE.

     While in the PROBE state, a node retransmits Neighbor
     Solicitation messages every RetransTimer milliseconds until
     reachability confirmation is obtained.
  -/
  | .nud t a ev router, q' => q.arp.clock ≤ t ∧
      (ev = .reachableTimeout ∨ ev = .delayTimeout ∨
        (ev = .retransTimeout (q.nd.sent a) ∧
          (q.nd.cache a).any (fun en => en.reach == .incomplete || en.reach == .probe) = true ∧
          (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs)) ∧
      TimerAfter q.nd.vars.reachableTime q.nd.vars.retransTimer (q.nd.since a) ev t ∧
      ∃ m, missedAt c q.nd t m ∧
      (q.nd.passesRouter c.resolutionOwedUp a ev = true → (q.nd.passedNud c t a ev).DefaultRouter router) ∧
      q' = { q.at t with nd := { q.nd.afterNud c t a ev router with missedDeadline := m } }
  | .resolve t a, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      q.nd.cache a = none ∧ ¬ q.nd.CoolingDown a t ∧ q.nd.resolutionSerial < 2 ^ 64 - 1 ∧
      isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false ∧
      ∃ m, missedAt c q.nd t m ∧
      let r := nudStep none (.send (q.nd.routers a).isSome)
      q' = { q.at t with nd := { (q.nd.setEntry t a r.1 false).act a r.2 with missedDeadline := m } }
  /-
  A send never finds a REACHABLE entry whose ReachableTime has passed: its
  timer (`.nud … .reachableTimeout`) runs first, so the send moves the STALE
  entry to DELAY. The RFC lets the change wait until the send, not past it.
  -/
  /-
  RFC 4861, verbatim:

  7.3.3.  Node Behavior

     When ReachableTime milliseconds have passed since receipt of the last
     reachability confirmation for a neighbor, the Neighbor Cache entry's
     state changes from REACHABLE to STALE.

        Note: An implementation may actually defer changing the state from
        REACHABLE to STALE until a packet is sent to the neighbor, i.e.,
        there need not be an explicit timeout event associated with the
        expiration of ReachableTime.
  -/
  | .send6 t f hop r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧ hop.toList = f.nextHop ∧
      (∀ en, q.nd.cache hop = some en → en.reach = .reachable →
        t < q.nd.since hop + q.nd.vars.reachableTime) ∧
      r.src = c.station.recog.station ∧ r.tag = none ∧
      Ipv6EncodesUpTo c.deviceMtu q.nd.vars.linkMtu hop f.bytes r w ∧
      ∃ m, missedAt c q.nd t m ∧
      let dst := ip6At f.bytes 24
      let qt := { q.at t with nd := { q.nd with missedDeadline := m } }
      let q₁ := if isMulticast hop || isMulticast dst || isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
      if isMulticast hop then q' = q₁ else
      ∃ en m', q.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧
        r.dst = m' ∧
        let s := nudStep (some en) (.send en.isRouter)
        q' = { q₁ with nd := (q₁.nd.setEntry t hop s.1 false).act hop s.2 }
  | .collect t a, q' => q.arp.clock ≤ t ∧ (q.nd.routers a).isNone = true ∧
      ∃ en m, q.nd.cache a = some en ∧ (en.reach = .stale ∨ en.reach = .reachable) ∧
      missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }
  | .evict t claim a, q' => q.arp.clock ≤ t ∧ c.allowClaimEviction = true ∧
      (q.nd.routers a).isNone = true ∧ claim.Allowed q.nd a ∧
      ∃ m, missedAt c q.nd t m ∧
      claim.Removes c q t a m q'
  | .collectDest d, q' => q' = { q with nd := { q.nd with dest := q.nd.dest.collect d } }
  | .collectRouter t a router, q' => q.arp.clock ≤ t ∧
      (∃ r₁ r₂, r₁ ≠ r₂ ∧ r₁ ≠ a ∧ r₂ ≠ a ∧
        (q.nd.routers r₁).any (t < ·) = true ∧ (q.nd.routers r₂).any (t < ·) = true) ∧
      ∃ m, missedAt c q.nd t m ∧ ∃ n',
      ({ q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m } : NdState).RoutersChanged c.maxOwedUp router n' ∧
      q' = { q.at t with nd := n' }
  | .routerExpires t a router, q' => q.arp.clock ≤ t ∧ ∃ d, q.nd.routers a = some d ∧
      d ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧ ∃ n',
      ({ q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m } : NdState).RoutersChanged c.maxOwedUp router n' ∧
      q' = { q.at t with nd := n' }
  | .age t own' reports, q' => q.arp.clock ≤ t ∧ Ages t q.nd.own own' reports ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        own := own'
        owedNa := filterAssignedNa own' q.nd.owedNa
        owedUp := pushOwedUp c.maxOwedUp q.nd.owedUp (reports.map Up.report)
        missedDeadline := m } }
  | .address4 rq, q' =>
      match rq with
      | .install a =>
        q' = if a.length = 4 ∧ ¬ ((etherTypeIPv4, a) ∈ q.addrs4) ∧
            !(c.maxAddrs4.any (· ≤ q.addrs4.length)) then
          { q with addrs4 := q.addrs4 ++ [(etherTypeIPv4, a)] }
        else q
      | .withdraw a =>
        q' = { q with addrs4 := q.addrs4.filter (fun p => p != (etherTypeIPv4, a)) }
  | .request t rq own' reports, q' => q.arp.clock ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧
      (((match rq with
         | .install a _ pref val =>
             q.nd.ipv6Disabled = true ∨
             (¬ ∃ addr : Ip6, addr.toList = a ∧
               isUnspecified addr = false ∧ isLoopback addr = false ∧ isMulticast addr = false) ∨
             (c.supportsLifetimes = false ∧ (pref.isSome ∨ val.isSome)) ∨
             (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = true ∧
              !(q.nd.own.any fun o => o.address.toList == a) ∧
              !(q.dups.any fun d => d.1.toList == a))
         | .withdraw _ => False) ∧
        own' = q.nd.own ∧ reports = [] ∧
        q' = { q.at t with nd := { q.nd with missedDeadline := m } }) ∨
       (AddressRequestAllowed c.transmits t q.nd.own rq own' reports ∧
        (match rq with
         | .install a _ pref val =>
             q.nd.ipv6Disabled = false ∧
             (∃ addr : Ip6, addr.toList = a ∧
               isUnspecified addr = false ∧ isLoopback addr = false ∧ isMulticast addr = false) ∧
             (c.supportsLifetimes = true ∨ (pref.isNone ∧ val.isNone)) ∧
             (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
              (q.nd.own.any fun o => o.address.toList == a) = true ∨
              (q.dups.any fun d => d.1.toList == a) = true)
         | .withdraw _ => True) ∧
        ∃ nonce : Option Nat,
          (∀ v, nonce = some v → 0 < v ∧ v < 2 ^ 48) ∧
          (c.enhancedDad = false → nonce = none) ∧
          q' = { q.at t with
            dups := match rq with
              | .install a .. | .withdraw a => q.dups.filter (fun d => d.1.toList != a)
            nd := { q.nd with
              own := own'
              owedNa := filterAssignedNa own' (match rq with
                | .install a anycast .. =>
                    q.nd.owedNa.filter fun s =>
                      if s.target.toList == a then
                        q.nd.own.any fun o => o.address == s.target && o.anycast == anycast &&
                          match o.status with | .assigned _ => true | .tentative _ => false
                      else true
                | .withdraw _ => q.nd.owedNa)
              owedUp := if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
                else q.nd.owedUp ++ reports.map Up.report
              started := match rq with
                | .install a .. => fun x => if x.toList = a then t else q.nd.started x
                | .withdraw _ => q.nd.started
              dadTimes := match rq with
                | .install a .. => fun x => if x.toList = a then [] else q.nd.dadTimes x
                | .withdraw _ => q.nd.dadTimes
              dadRefused := match rq with
                | .install a .. => fun x => if x.toList = a then none else q.nd.dadRefused x
                | .withdraw _ => q.nd.dadRefused
              dadNonce := match rq with
                | .install a .. => fun x => if x.toList = a then nonce else q.nd.dadNonce x
                | .withdraw _ => q.nd.dadNonce
              enabled := match rq, q.nd.enabled with
                | .install .., none => if c.bareIp then none else some t
                | _, e => e
              missedDeadline := m } }))
  | .confirm t cf, q' => q.arp.clock ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧
      ((∃ a : Ip6, a.toList = cf.neighbor ∧
        let r := nudStep (q.nd.cache a) (Confirm.event cf)
        q' = { q.at t with nd := { (q.nd.setObservedEntry t a r.1 (r.1.any (·.reach == .reachable))).act a r.2 with missedDeadline := m } }) ∨
       ((¬ ∃ a : Ip6, a.toList = cf.neighbor) ∧ q' = { q.at t with nd := { q.nd with missedDeadline := m } }))
  | .queryReport a rep, q' => rep = q.reportOf a ∧ q' = q
  | .queryParameters p, q' => (∃ d, q.nd.DefaultRouter d ∧ p = q.nd.vars.parameters d) ∧ q' = q
  | .sendRefused nextHop bytes f, q' => SendRefusable c q nextHop bytes f ∧ q' = q
  | .deviceRefusedSend _ _ _, q' => q' = q
  | .deviceRefusedOwn _ dropped, q' => StepOwn c q dropped q'
  | .deferred t, q' => q.arp.clock ≤ t ∧ ∃ m, missedAt c q.nd t m ∧
      ∃ src : Bool, (src = true ↔ ∃ a, q.nd.assigned a = true) ∧
      q' = { q.at t with nd := { q.nd.withDeferral t src with missedDeadline := m } }
  | .up u selected, q' => ∃ pre post, q.nd.owedUp = pre ++ u :: post ∧
      let popped := { q.nd with owedUp := pre ++ post }
      if c.bareIp = false ∧ c.maxOwedUp = some q.nd.owedUp.length then
        q.nd.DefaultRouter selected ∧
          q' = { q with nd :=
            if selected = q.nd.routerTold then popped else popped.tell c.maxOwedUp selected }
      else q' = { q with nd := popped }
  | .bareIpIn b out, q' => c.bareIp = true ∧ q' = q ∧
      out = match b with
        | b0 :: _ =>
          if b0.toNat / 16 = 4 then some (.ipv4 b .unicast)
          else if b0.toNat / 16 = 6 then
            if q.nd.ipv6Disabled then none else some (.ipv6 b false)
          else none
        | [] => none
  | .bareIpOut f, q' => c.bareIp = true ∧ q' = q ∧
      ((f.nextHop.length = 4 ∧ f.bytes.length ≤ c.deviceMtu) ∨
       (f.nextHop.length = 16 ∧ q.nd.ipv6Disabled = false ∧ f.bytes.length ≤ q.nd.vars.linkMtu))

/-- Nothing owed (`Finished`). When IPv6 operation has been disabled on the
interface (RFC 4862 section 5.4.5), IPv4 station obligations and owed upward
reports still apply while IPv6 transmission/resolution timers do not block
quiescence. A listed default router is a timer still running (RFC 4861
section 6.3.5): nothing is owed only once the Default Router List is empty. -/
def Done (c : Config) (q : State) : Prop :=
  Station.Done (q.station c) q.arp ∧ q.nd.owedUp = [] ∧ q.nd.missedDeadline = false ∧
  (q.nd.ipv6Disabled = false →
    q.nd.owedNa = [] ∧ q.nd.owedNs = [] ∧
    (∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d) ∧
    (∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale) ∧
    (∀ a, q.nd.routers a = none) ∧
    Ages q.arp.clock q.nd.own q.nd.own [])

/-- The state the host starts in: nothing learned, no address, the
configured variables. -/
def State.initial (c : Config) : State where
  arp := ⟨[], [], [], 0, []⟩
  addrs4 := c.station.st.addrs
  dups := []
  nd :=
    { cache := fun _ => none
      since := fun _ => 0
      sent := fun _ => 0
      own := []
      started := fun _ => 0
      dadTimes := fun _ => []
      routers := fun _ => none
      routerPlaces := List.replicate (c.maxRouters.getD 0) none
      dest := fun _ => none
      vars := c.vars₀
      owedNa := []
      owedNs := []
      nsTimes := fun _ => []
      rs := []
      ras := []
      enabled := none
      owedUp := []
      ipv6Disabled := decide (c.deviceMtu < minLinkMtu) }

/-- The host rules of `rfc/link` for a layer of calls. -/
def rfc (c : Config) : Rfc Ev Below Up Above Down :=
  Rfc.ofSteps (fun q => q = State.initial c) (Step c) (Done c)
    (fun
      | .station (.bad b _) | .station (.ip b _ _) | .station (.arp b _ _ _ _)
      | .station (.arpBad b _ _) | .station (.arpIgnored b _) | .ipv6DisabledDrop b _
      | .nd b .. | .bareIpIn b _ => [.frame b]
      | .deviceRefusedSend _ _ f | .deviceRefusedOwn f _ => [.deviceRefused f]
      | .deferred _ => [.later]
      | _ => [])
    (fun
      | .station (.send f _) | .send6 _ f .. | .bareIpOut f => [.send f]
      | .sendRefused h n _ | .deviceRefusedSend h n _ => [.sendRequest h n]
      | .station .taken => [.taken]
      | .address4 rq => [.address4 rq]
      | .request _ rq .. => [.request rq]
      | .confirm _ cf => [.confirm cf]
      | .queryReport a _ => [.queryReport a]
      | .queryParameters _ => [.queryParameters]
      | _ => [])
    (fun
      | .station (.ip _ _ out) | .bareIpIn _ out => out.toList.map Up.ip
      | .address4 _ | .request .. | .confirm .. => [.answerDone]
      | .queryReport _ rep => [.answerReport rep]
      | .queryParameters p => [.answerParameters p]
      | .sendRefused _ _ f | .deviceRefusedSend _ _ f => [.sendRefused f]
      | .up u _ => [u]
      | _ => [])
    (fun
      | .station (.reply _ w) | .station (.request _ _ _ _ w) | .station (.send _ w) => [.frame w]
      | .na _ _ _ _ _ _ _ w | .ns _ _ _ _ _ _ _ w | .dadNs _ _ _ _ _ _ w | .rs _ _ _ _ _ w
      | .send6 _ _ _ _ w => [.frame w]
      | .bareIpOut f => [.frame f.bytes]
      | .deviceRefusedSend .. | .deviceRefusedOwn _ _ => [.deviceRequest]
      | _ => [])
    (fun
      | .station (.arp _ _ t _ _) | .station (.request t _ _ _ _) | .station (.flush t _ _) => some t
      | .tick t | .nd _ _ t .. | .na t .. | .dropUnresolvedNa t _ | .expireUnresolvedAnycastNa t _
      | .ns t .. | .nsUnsendable t .. | .dadNs t ..
      | .dadEnd t _ | .rs t .. | .nud t .. | .resolve t _ | .send6 t ..
      | .collect t _ | .evict t _ _ | .collectRouter t .. | .routerExpires t .. | .age t _ _ | .request t .. | .confirm t _
      | .deferred t =>
        some t
      | .deviceRefusedOwn _ dropped => dropped.time
      | _ => none)
    (controlOnly := fun _ b => match b with
      | .frame raw =>
          (∃ f, Eth.Receives raw (.ok f) ∧ (Arp.ofFrame f).isSome) ∨
          (∃ f ip icmp, CarriesNd raw f ip icmp)
      | .deviceRefused _ | .later => False)
    (Defers := fun e => ∃ t, e = .deferred t)
    (Waits := fun d e => match d, e with
      | .deferred c, .ns t .. | .deferred c, .dadNs t .. | .deferred c, .na t .. => t = c
      | _, _ => False)

/-- The empty log is recoverable at time `0`: `State.initial c` is already `Done`. -/
theorem rfc_recoverable_empty (c : Config) : (rfc c).Recoverable [] 0 := by
  refine ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
  refine ⟨State.initial c, .nil rfl, ?_⟩
  refine ⟨⟨rfl, fun _ h => by cases h⟩, rfl, rfl, fun _ => ?_⟩
  refine ⟨rfl, rfl, (fun _ h => by cases h), ?_, ?_, ⟨rfl, rfl⟩⟩
  · intro _ _ h; simp [State.initial] at h
  · intro _; rfl

/-- Map a non-`.keep` `OwnRefused` payload to the corresponding own-output
`Ev`; a refused Duplicate Address Detection solicitation has none (its step
counts nothing, `StepOwn`). -/
def OwnRefused.toEv : OwnRefused → Option Ev
  | .keep => none
  | .reply r w => some (.station (.reply r w))
  | .request t target req r w => some (.station (.request t target req r w))
  | .na t s rep opts ip icmp r w => some (.na t s rep opts ip icmp r w)
  | .ns t target act opts ip icmp r w => some (.ns t target act opts ip icmp r w)
  | .dadNs _ _ => none
  | .rs t opts ip icmp r w => some (.rs t opts ip icmp r w)

/-- Every non-`.keep` `OwnRefused` step other than a refused Duplicate Address
Detection solicitation has the exact same state transition as its underlying
own-output event. -/
theorem stepOwn_iff_step (c : Config) (q : State) (d : OwnRefused) (q' : State)
    (hd : ∀ t a, d ≠ .dadNs t a) :
    StepOwn c q d q' ↔
      match d.toEv with
      | none => q' = q
      | some e => Step c q e q' := by
  cases d with
  | keep | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ => rfl
  | dadNs t a => exact absurd rfl (hd t a)
  | reply r w =>
    simp only [StepOwn, OwnRefused.toEv, Step]
    constructor
    · rintro ⟨arp', m, hs, hm, hq, hb⟩
      exact ⟨arp', m, hs, hm, hq, (fun _ _ _ h => by cases h), Or.inr hb⟩
    · rintro ⟨arp', m, hs, hm, hq, -, hb⟩
      exact ⟨arp', m, hs, hm, hq, hb.resolve_left (by intro h; cases h)⟩
  | request t target req r w =>
    simp only [StepOwn, OwnRefused.toEv, Step]
    constructor
    · rintro ⟨arp', m, hs, hm, hq, hb⟩
      exact ⟨arp', m, hs, hm, hq, (fun _ _ _ h => by cases h), Or.inr hb⟩
    · rintro ⟨arp', m, hs, hm, hq, -, hb⟩
      exact ⟨arp', m, hs, hm, hq, hb.resolve_left (by intro h; cases h)⟩

/-- Every `OwnRefused` timestamp other than a refused Duplicate Address
Detection solicitation's matches its underlying own-output event. -/
theorem ownRefused_time_eq (c : Config) (d : OwnRefused) (hd : ∀ t a, d ≠ .dadNs t a) :
    d.time = match d.toEv with
      | none => none
      | some e => (rfc c).time e := by
  cases d with
  | dadNs t a => exact absurd rfl (hd t a)
  | _ => rfl

/-! ## Checks: the reading is not vacuous

The station's example of `RfcFormLinkStation.lean` (Y answering X's ARP
request) is a log of this reading: allowed, not finished while the reply is
owed, finished once it is sent. And Neighbor Discovery: station X holding
`xLl` (`LinkSatisfiable`'s host model) accepts Y's solicitation for it, which
leaves an advertisement owed (not finished); sending the advertisement
section 7.2.4 gives, in an Ethernet frame, finishes it. -/

namespace Checks

open Link.Examples

/-- Y of `RfcFormLinkStation`'s checks, with RFC 4861's default variables,
one Duplicate Address Detection solicitation, no multicast loopback. -/
def y : Config :=
  { station := Station.Checks.y
    vars₀ := ⟨1500, 0, 30000, 30000, 1000⟩
    transmits := 1
    loopback := false
    maxRtrAdvInterval := 600
    minRtrAdvInterval := 198
    timerSlack := 1000 }

/-- The run of a one-event log: the state the event leaves. -/
theorem runs_single {c : Config} {e : Ev} {q : State}
    (h : Rfc.Runs (fun q => q = State.initial c) (Step c) [e] q) :
    Step c (State.initial c) e q := by
  generalize hl : [e] = l at h
  cases h with
  | nil _ => cases hl
  | snoc r s =>
    rename_i log q₀ e'
    obtain ⟨rfl, rfl⟩ : log = [] ∧ e' = e := by
      rcases log with _ | ⟨x, xs⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hl
        exact ⟨rfl, hl.symm⟩
      · have := congrArg List.length hl
        simp at this
    generalize hl' : ([] : List Ev) = l' at r
    cases r with
    | nil h0 => subst h0; exact s
    | snoc _ _ =>
      have := congrArg List.length hl'
      simp at this

/-- The state after Y takes X's request. -/
def afterTook : State := { State.initial y with arp := Station.Checks.afterTook }

theorem initial_not_overdue (c : Config) (t : Nat) : ¬ (State.initial c).nd.Overdue c t := by
  rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩ <;>
    simp [State.initial, NdState.test] at h

theorem step_took : Step y (State.initial y) (.station Station.Checks.took) afterTook :=
  ⟨_, false, Station.Checks.step_took, by
    change missedAt y (State.initial y).nd 0 false
    simp only [missedAt, initial_not_overdue, or_false]
    simp [State.initial],
    rfl, (fun _ _ _ h => by cases h), Or.inr rfl⟩

/-- Taking X's request is allowed. -/
theorem took_allowed : (rfc y).Allowed [.station Station.Checks.took] :=
  ⟨afterTook, .snoc (log := []) (.nil rfl) step_took⟩

/-- Taking it and sending nothing does not finish the log: RFC 826 has Y
send the reply. -/
theorem took_not_finished : ¬ (rfc y).Finished [.station Station.Checks.took] := by
  rintro ⟨q, run, ⟨owed, -⟩, -⟩
  obtain ⟨arp', m, s, -, rfl, -⟩ := runs_single run
  obtain ⟨-, -, -, -, -, -, -, rfl⟩ := s
  have hst : (State.station y (State.initial y)).st = Station.Checks.yStation := rfl
  rw [hst] at owed
  simp only [State.initial, Station.State.tbl, List.map_nil,
    Station.Checks.receive_request] at owed
  simp at owed

/-- Sending the reply finishes it. -/
theorem answered_finished :
    (rfc y).Finished [.station Station.Checks.took, .station Station.Checks.answered] := by
  refine ⟨{ State.initial y with arp := ⟨Station.Checks.afterTook.table, [], [], 0, []⟩ },
    .snoc (log := [Ev.station Station.Checks.took]) (.snoc (log := []) (.nil rfl) step_took)
      ⟨_, false, ⟨_, [], rfl, Station.Checks.reply_encodes, rfl⟩, rfl,
        rfl, (fun _ _ _ h => by cases h), Or.inr rfl⟩, ?_⟩
  refine ⟨⟨rfl, ?_⟩, rfl, rfl, fun _ => ⟨rfl, rfl, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩⟩
  rotate_left
  · intro o h; simp [State.initial] at h
  · intro a en h; simp [State.initial] at h
  · intro a; rfl
  intro ea hea
  simp only [Station.Checks.afterTook, List.mem_singleton] at hea
  subst hea
  simp [State.station, y, Station.Checks.y]

/-! ### Neighbor Discovery: X answers Y's solicitation for `xLl` -/

open Link.HostModel

/-- X's MAC: its own address and broadcast, no group, not promiscuous. -/
def xRecognition : Recognition where
  station := Link.HostModel.xMac
  station_individual := by decide
  active _ := false
  active_group _ h := Bool.noConfusion h
  promiscuous := false

/-- Station X, holding `xLl` for IPv6, with the one-minute ARP timeout. -/
def x : Config :=
  { station := ⟨Link.HostModel.station, xRecognition, 60000, ⟨by simp, by simp⟩, [], maxClientData⟩
    vars₀ := ⟨1500, 0, 30000, 30000, 1000⟩
    transmits := 1
    loopback := false
    maxRtrAdvInterval := 600
    minRtrAdvInterval := 198
    timerSlack := 1000 }

/-- `xLl`, assigned, with infinite lifetimes. -/
def xOwn : OwnAddress := ⟨xLl, false, .assigned false, none, none⟩

/-- X's Neighbor Discovery state holding `xLl`. -/
def n0 : NdState := { (State.initial x).nd with own := [xOwn] }

/-- What X acts on in Y's solicitation: Y's Source Link-layer Address. -/
def nsOptions : List Option' := [interpret yLinkOpt]

/-- X after accepting it: Y's entry learned, the advertisement owed. -/
def n1 : NdState :=
  { (n0.setObservedEntry 0 nsIp.src (nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src)) false) with
    owedNa := [⟨0, nsIp, nsWire, xLl, none⟩] }

theorem rx_x : n0.rx x 0 = receiverX := by
  simp only [NdState.rx, receiverX, x]
  congr 1
  · funext a
    simp only [NdState.assigned, n0, xOwn, List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
    by_cases h : a = xLl
    · subst h; simp
    · have h' : xLl ≠ a := fun e => h e.symm
      simp [h, h']
  · funext a
    simp [NdState.tentative, NdState.test, n0, xOwn]

/-- X's view takes Y's solicitation as valid. -/
theorem ns_valid_x : Valid (n0.rx x 0) nsIp nsWire ⟨.ns xLl, nsOptions⟩ := rx_x ▸ ns_valid

theorem test_x : n0.test xLl = none := by simp [NdState.test, n0, xOwn]
theorem assigned_x : n0.assigned xLl = true := by simp [NdState.assigned, n0, xOwn]

/-- Accepting Y's solicitation owes the advertisement (RFC 4861 7.2.4). -/
theorem ns_owes : Accepts x n0 0 nsIp nsWire (.ns xLl) nsOptions n1 := by
  simp only [Accepts, NdState.WithObservation, NdState.observe, test_x, assigned_x, x,
    Bool.false_eq_true, false_implies, true_and, ↓reduceIte]
  rfl

/-- With the advertisement owed, X's log is not finished. -/
theorem owed_not_done (arp : Station.State) : ¬ Done x ⟨arp, x.station.st.addrs, [], n1, []⟩ := by
  rintro ⟨-, -, -, h⟩
  have hna := (h rfl).1
  simp [n1] at hna

/-- The advertisement section 7.2.4 gives: to Y, solicited, overriding,
with X's link-layer address. -/
def reply : Reply := ⟨yLl, false, true, true, xLl, some Link.HostModel.xMac⟩

/-- Its IPv6 packet, with no extension header, and its frame to Y. -/
def naHeader : Bytes := [0x60, 0, 0, 0, 0, 32, 58, 255] ++ xLl.toList ++ yLl.toList
def naPacket : Bytes := naHeader ++ naWire
def naFrame : Request :=
  ⟨Link.HostModel.yMac, Link.HostModel.xMac, none, .typed etherTypeIPv6 naPacket⟩

theorem sender_x : n1.sender x = senderX := by
  have ha : (fun a => n1.assigned a = true) = (fun a => a = xLl) := by
    funext a
    apply propext
    simp only [NdState.assigned, n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_true, beq_iff_eq]
    exact eq_comm
  have ht : (fun a => n1.tentative a = true) = (fun _ => False) := by
    funext a
    simp [NdState.tentative, NdState.test, n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn]
  show Sender.mk _ (fun a => n1.assigned a = true) _ _ _ _ (fun a => n1.tentative a = true) _ _ = _
  rw [ha, ht]
  rfl

theorem na_in_ethernet : EncodesInEthernetUpTo x.deviceMtu (n1.sender x) (.answers nsIp nsWire) naBody [xLinkOpt]
    naIp naWire naFrame (Model.frame naFrame) := by
  rw [sender_x]
  have hwf : senderX.WellFormedUpTo x.deviceMtu := na_encodes.1
  have henc_nd : Nd.EncodesUpTo x.deviceMtu senderX (.answers nsIp nsWire) naBody [xLinkOpt] naIp naWire := by
    exact (Link.Nd.encodesUpTo_maxEthernetMtu_iff _ _ _ _ _ _).mpr na_encodes
  have henc_eth : Eth.EncodesUpTo x.deviceMtu naFrame (Model.frame naFrame) :=
    (Link.Eth.encodesUpTo_maxClientData_untagged_iff_basic naFrame (Model.frame naFrame) rfl).mpr
      ⟨by decide +kernel, (Model.encodes_frame (by decide +kernel)).1⟩
  refine ⟨henc_nd, rfl, ⟨⟨_, rfl⟩, rfl, fun h => absurd h (by decide)⟩,
    henc_eth, naPacket, rfl,
    ⟨naHeader, naWire, none, rfl, rfl, by decide, by decide +kernel, by decide, by decide,
      by decide, ?_, by decide +kernel, rfl⟩, Or.inl rfl⟩
  exact .upper true

/-- X's state once the advertisement went at 1. -/
def answered : State :=
  { State.at ⟨⟨[], [], [], 0, []⟩, x.station.st.addrs, [], n1, []⟩ 1 with nd := { n1 with owedNa := [] } }

/-- Sending the advertisement is a step of the reading. -/
theorem step_na : Step x ⟨⟨[], [], [], 0, []⟩, x.station.st.addrs, [], n1, []⟩
    (.na 1 ⟨0, nsIp, nsWire, xLl, none⟩ reply [xLinkOpt] naIp naWire naFrame (Model.frame naFrame)) answered := by
  have hnot_od : ¬ n1.Overdue x 1 := by
    rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, hor⟩ | ⟨a, act, h, -⟩ | ⟨s, hs, hany, -, -⟩ | ⟨a, d, h, -⟩⟩
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, NdState.test, xOwn] at h
    · simp only [n1, NdState.setObservedEntry, NdState.setEntry] at h
      split at h
      · have hv : nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src) =
            some ⟨.stale, some Link.HostModel.yMac, false⟩ := by decide +kernel
        rw [hv] at h; cases h; rcases hor with ⟨hc, -⟩ | ⟨hc | hc, -⟩ <;> cases hc
      · simp [n0, State.initial] at h
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, State.initial] at h
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn] at hany
    · simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, State.initial] at h
  refine ⟨by decide, rfl, rfl, [], [], false, rfl, ?_, ?_, na_in_ethernet, rfl, ?_, by decide, rfl⟩
  · simp only [missedAt, hnot_od, or_false]
    simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, State.initial]
  · left
    refine ⟨id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    refine ⟨by decide, ?_, false, ?_⟩
    · intro h; exact absurd h (by simp [n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn])
    · simp only [n1, n0, NdState.setObservedEntry, NdState.setEntry, xOwn, List.any_cons, List.any_nil, Bool.or_false]
      decide +kernel
  · intro _
    have hdst : naIp.dst = nsIp.src := rfl
    have hv : nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src) =
        some ⟨.stale, some Link.HostModel.yMac, false⟩ := by decide +kernel
    refine ⟨⟨.stale, some Link.HostModel.yMac, false⟩, Link.HostModel.yMac, ?_, by decide, rfl, rfl⟩
    simp only [n1, NdState.setObservedEntry, NdState.setEntry, hdst, ↓reduceIte, hv]

/-- Once it went, nothing is owed: the log is finished. -/
theorem answered_done : Done x answered := by
  refine ⟨⟨rfl, fun _ h => by cases h⟩, rfl, rfl, fun _ => ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro o h d
    simp only [answered, State.at, n1, n0, NdState.setObservedEntry, NdState.setEntry, List.mem_singleton] at h
    subst h; simp [xOwn]
  · intro a en h
    have hv : nsLearn nsIp.src (slla nsOptions) (n0.cache nsIp.src) =
        some ⟨.stale, some (macAt Link.HostModel.yMac.toList 0), false⟩ := by decide +kernel
    simp only [answered, State.at, n1, NdState.setObservedEntry, NdState.setEntry] at h
    split at h
    · rw [hv] at h; cases h; exact Or.inr rfl
    · cases h
  · intro a
    simp [answered, State.at, n1, NdState.setObservedEntry, NdState.setEntry, n0, State.initial]
  · simp only [answered, State.at, n1, NdState.setObservedEntry, NdState.setEntry, n0]
    exact ⟨by decide, by decide⟩

/-! ### Capacity limits, unsupported lifetimes, and bare IP pass-through -/

/-- Configuration with a 1-entry IPv4/IPv6 address table and no finite-lifetime support. -/
def xCap1 : Config :=
  { x with maxAddrs4 := some 1, maxAddrs6 := some 1, maxOwedUp := some 1, supportsLifetimes := false }

/-- Below capacity, installing a new IPv4 address cannot be a no-op. -/
theorem addr4_below_cap_cannot_noop :
    ¬ Step xCap1 { State.initial xCap1 with addrs4 := [] }
        (.address4 (.install [10, 0, 0, 1]))
        { State.initial xCap1 with addrs4 := [] } := by
  intro h
  simp [Step, xCap1] at h

/-- At capacity, installing a fresh IPv4 address is a no-op. -/
theorem addr4_at_cap_noops :
    Step xCap1 { State.initial xCap1 with addrs4 := [(etherTypeIPv4, [10, 0, 0, 1])] }
      (.address4 (.install [10, 0, 0, 2]))
      { State.initial xCap1 with addrs4 := [(etherTypeIPv4, [10, 0, 0, 1])] } := by
  simp [Step, xCap1]

/-- At IPv6 capacity, installing a fresh IPv6 address is a no-op. -/
theorem addr6_at_cap_noops :
    Step xCap1 { State.initial xCap1 with nd := n0 }
      (.request 0 (.install yLl.toList false none none) n0.own [])
      { State.initial xCap1 with nd := n0 } := by
  refine ⟨Nat.le_refl _, false, ?_, Or.inl ⟨Or.inr (Or.inr (Or.inr ?_)), rfl, rfl, rfl⟩⟩
  · have hno : ¬ n0.Overdue xCap1 0 := by
      rintro ⟨-, ⟨a, d, h, -⟩ | ⟨a, en, h, -⟩ | ⟨a, act, h, -⟩ | ⟨s, h, -⟩ | ⟨a, d, h, -⟩⟩ <;>
        simp [n0, xOwn, State.initial, NdState.test] at h
    simp only [missedAt, hno, or_false]
    simp [n0, State.initial]
  · refine ⟨by simp [xCap1, n0, State.initial], ?_, by simp [State.initial]⟩
    decide +kernel

/-- Below IPv6 capacity, installing a valid IPv6 address cannot leave `own` unchanged. -/
theorem addr6_below_cap_cannot_noop :
    ¬ Step xCap1 (State.initial xCap1)
        (.request 0 (.install yLl.toList false none none) [] [])
        (State.initial xCap1) := by
  rintro ⟨-, m, -, hnoop | ⟨hallow, -, -⟩⟩
  · obtain ⟨hcond, -⟩ := hnoop
    rcases hcond with hdis | hinv | hlife | hcap
    · simp [xCap1, State.initial, x, maxEthernetMtu, minLinkMtu] at hdis
    · exact hinv ⟨yLl, rfl, by decide, by decide, by decide⟩
    · simp at hlife
    · simp [xCap1, State.initial] at hcap
  · rcases hallow with ⟨addr, hlist, -, -, -, hbranch⟩ | ⟨hinv, -⟩
    · split at hbranch <;> simp [State.initial] at hbranch
    · exact hinv ⟨yLl, rfl, by decide, by decide, by decide⟩

/-- Bare IP pass-through is accepted when `bareIp = true`. -/
theorem bare_ip_in_allowed :
    Step { x with bareIp := true } (State.initial { x with bareIp := true })
      (.bareIpIn [0x45, 0] (some (.ipv4 [0x45, 0] .unicast)))
      (State.initial { x with bareIp := true }) := by
  simp [Step]

/-- Bare IP pass-through is refused on an Ethernet configuration (`bareIp = false`). -/
theorem bare_ip_in_refused_on_eth :
    ¬ Step x (State.initial x)
        (.bareIpIn [0x45, 0] (some (.ipv4 [0x45, 0] .unicast)))
        (State.initial x) := by
  simp [Step, x]

end Checks

end Calls
end Link

