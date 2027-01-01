import RfcRefines
import RfcFormLinkStation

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
  /-- How long (milliseconds) an IPv4 neighbour whose address resolution failed
  stays failed. -/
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
  destination unreachable, code 3, for each packet it queued for it. `silent`: no answer came to the solicitations or requests it
  is owed; not when the link ended the lookup itself. -/
  | unreachable (nextHop : List UInt8) (silent : Bool)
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
  /-- When each entry entered its present reachability state. -/
  entered : Ip6 → Nat := fun _ => 0
  /-- Solicitations sent for each entry in its present state. -/
  sent : Ip6 → Nat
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
  /-- What is owed to IP, in the order in which it goes up (`Step`, `.up`). -/
  owedUp : List Up
  /-- The default router IP was last told of (`Up.parameters`), `none` for
  none, `parametersUntold` while the parameters wait for a place
  (`NdState.tell`). -/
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
  /-- The last solicitation each neighbor was sent before its entry went. -/
  lost : Ip6 → Option Nat := fun _ => none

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

/-- A unicast address assigned to the interface, usable as the source address
of Neighbor Solicitations and Router Solicitations. No RFC requires excluding
anycast addresses here (RFC 4861 allows any address assigned to the interface,
and RFC 4291 Appendix B removed the earlier restriction); this narrower rule
follows Linux (`ipv6_get_lladdr`, which reads only the unicast address list). -/
def NdState.assignedUnicast (n : NdState) (a : Ip6) : Bool :=
  n.own.any fun o => o.address == a && !o.anycast && match o.status with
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

/-- What the sending rules read when choosing a solicitation source: only
assigned unicast addresses are valid sources. -/
def NdState.solicitationSender (c : Config) (n : NdState) : Sender :=
  { n.sender c with assigned := fun a => n.assignedUnicast a = true }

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
frame is on no VLAN (a frame of a VLAN has no reception, `Nd.ReceivesInEthernet`), its
type is IPv6, and its packet (the data up to the length
the IPv6 header gives, the rest being the frame's pad, RFC 2464 section 3)
binds an ICMPv6 message `icmp` with IPv6 fields `ip`
(`Nd.Ipv6PacketMatches`, as `Nd.ReceivesInEthernet` reads it) whose type
is a Neighbor Discovery message's (`Nd.kindOf`). -/
def CarriesNd (b : Bytes) (f : Frame) (ip : IpFields) (icmp : Bytes) : Prop :=
  Eth.Receives b (.ok f) ∧ f.NoVlan ∧ ∃ data, f.payload = .typed etherTypeIPv6 data ∧
    Ipv6PacketMatches {} false ip icmp (data.take (40 + be16At data 4)) ∧
    (kindOf (byteAt icmp 0)).isSome = true

/-- The frame asks this host for an answer of the link's own: an ARP request for one of its IPv4 addresses (RFC 826), or a
Neighbor Solicitation for one of its IPv6 ones (RFC 4861 7.2.4). One for an address still under test asks for none: it may
say that another host has the address (RFC 4862 5.4.3). -/
def State.Asks (q : State) : Below → Prop
  | .frame raw =>
    (∃ f p, Eth.Receives raw (.ok f) ∧ Arp.ofFrame f = some (.ok p) ∧ p.op = Arp.opRequest ∧
      p.tpa ∈ q.addrs4.map Prod.snd) ∨
    ∃ f ip icmp, CarriesNd raw f ip icmp ∧ kindOf (byteAt icmp 0) = some .neighborSolicitation ∧
      q.nd.assigned (ip6At icmp 8) = true
  | _ => False

/-- The frame asks for an answer while the answers owed already take all `places`. -/
def State.NoPlaceFor (q : State) (places : Nat) (b : Below) : Prop :=
  places ≤ q.arp.owed.length + q.nd.owedNa.length ∧ q.Asks b

/-! ## Changes to the Neighbor Discovery state -/

/-- The time from which an owed solicitation's three-`RetransTimer` limit without
a usable source is measured: the last solicitation sent in the current state, or
else the time the entry entered its current state. -/
def NdState.unsendableBase (n : NdState) (a : Ip6) : Nat :=
  if 0 < n.sent a then (n.nsTimes a).getLast?.getD (n.entered a) else n.entered a

/-- Entry `e` for neighbor `a` at `t`; the entry's timer is set at `t`
when its state changed or `confirmed` (a reachability confirmation), its
solicitation count restarts with a new state, and any pending Neighbor
Solicitations for `a` that no longer match `e`'s state are dropped
(RFC 4861 sections 7.2.5 and 7.3.2). When the entry goes, the time `a` was
last solicited stays (`lost`). -/
def NdState.setEntry (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry) (confirmed : Bool) :
    NdState :=
  let moved := decide ((n.cache a).map (·.reach) ≠ e.map (·.reach))
  let keepM := e.any (·.reach == .incomplete)
  let keepU := e.any (·.reach == .probe)
  { n with
    cache := fun x => if x = a then e else n.cache x
    since := fun x => if x = a ∧ (moved || confirmed) = true then t else n.since x
    entered := fun x => if x = a ∧ moved = true then t else n.entered x
    sent := fun x => if x = a ∧ moved = true then 0 else n.sent x
    lost := fun x => if x = a ∧ (moved && e.isNone) = true then (n.nsTimes a).getLast? else n.lost x
    owedNs := n.owedNs.filter fun p =>
      if p.1 = a then (p.2 == .multicastNs && keepM) || (p.2 == .unicastNs && keepU) else true }

/-- An accepted receive or confirmation that leaves an entry replaces a retained failure row. One that leaves none
keeps it: "If no entry exists, the advertisement SHOULD be silently discarded" (RFC 4861 section 7.2.5). -/
def NdState.setObservedEntry (n : NdState) (t : Nat) (a : Ip6) (e : Option Entry)
    (confirmed : Bool) : NdState :=
  { n.setEntry t a e confirmed with
    failedUntil := fun x => if x = a ∧ e.isSome = true then none else n.failedUntil x }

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
      (if unreach then [Up.unreachable a.toList true] else []) }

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

/-- `NdState.routerTold` while the parameters wait for a place: all ones, a
multicast address, so never a router's (RFC 4861 section 6.1.2: the source of
a Router Advertisement is a link-local address). -/
def parametersUntold : Ip6 := Vector.replicate 16 0xFF

/-- IP told the link's parameters naming the default router `d`
(`Up.parameters`), queued as `pushOwedUp` queues a report: with room under
`cap`, the notice is owed and `d` is the router IP was told of; without it,
IP was told of `parametersUntold`, so the parameters are owed again once a
report handed up leaves room (`Step`, `.up`). -/
def NdState.tell (n : NdState) (cap : Option Nat) (d : Option Ip6) : NdState :=
  if cap.any (· ≤ n.owedUp.length) then { n with routerTold := some parametersUntold }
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
when its unreachable notice can be queued with the other reports. The failure
lasts for the millisecond `t`, in which what waited is refused: "If address
resolution fails, the entry SHOULD be deleted, so that subsequent traffic to
that neighbor invokes the next-hop determination procedure again" (RFC 4861
section 7.3.3). -/
def NdState.applyNud (n : NdState) (cap : Option Nat) (t : Nat) (a : Ip6) (ev : Event) :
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
          if x = a then some (min (2 ^ 64 - 2) (t + 1)) else timed.failedUntil x }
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
  let n₁ := n.applyNud c.resolutionOwedUp t a ev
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


end Calls
end Link
