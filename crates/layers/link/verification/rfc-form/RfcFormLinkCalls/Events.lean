import RfcFormLinkCalls.State

open Machines Aeneas.Std

namespace Link
namespace Calls

open Link.Eth Link.Nd Link.Nd.Host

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
  /-- An owed solicitation the host cannot send at `t`, while the address to
  send it from is tested (`NdState.AwaitsTest`): it stays owed, its timer
  starts again, and it is not counted. RFC 4861 section 7.2.2 counts the
  solicitations sent. -/
  | nsUnsendable (t : Nat) (target : Ip6) (act : Action)
  /-- The host gives up the neighbor `target` at `t`, when its next
  solicitation is due: no address is assigned to send it from and none is
  tested (`Rfc.Step`). -/
  | nsEnds (t : Nat) (target : Ip6)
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
  /-- Address resolution for `a` starts at `t`. None starts while IP has yet to be told that the one before failed: "The
  sender MUST return ICMP destination unreachable indications with code 3 (Address Unreachable) for each packet queued
  awaiting address resolution" (RFC 4861 section 7.2.2). IP knows a failure by its address alone, so it would take one
  told later for that of the packets that wait for the new resolution. -/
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
2.5.3, and RFC 4861 section 7.2.2. -/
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
       (((¬ ∃ a, q.nd.assignedUnicast a = true) ∧
         (¬ ∃ o ∈ q.nd.own, ∃ d, o.status = .tentative d)) ∨
        (q.nd.cache hop = none ∧ q.nd.CoolingDown hop q.arp.clock)))))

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
missed then. A solicitation is moved only when a unicast address was assigned at
`t - 1` to send it from: without one it could not have gone then
(`NdState.AwaitsTest`), and the deferral did not delay it. No other
timer moves, and nothing moves past the time after the last deferral.
-/
/-- The layer below deferred at `t - 1`, a frame due by `due` was due by
then, and `src` held at the deferral. -/
def NdState.Moved (n : NdState) (t due : Nat) (src : Bool → Prop) : Prop :=
  ∃ s, n.deferrals (t - 1) = some s ∧ due ≤ t - 1 ∧ src s

/-- `n` with the layer below's "later" at `t` recorded, `src` saying
whether a unicast address was assigned then. -/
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

/-- No unicast address is assigned to send a solicitation from, and one is
tested. RFC 4862 section 5.4: "A tentative address is not considered "assigned
to an interface" in the traditional sense." Excluding anycast addresses as
solicitation sources is narrower than the RFCs (RFC 4861 allows any address
assigned to the interface, and RFC 4291 Appendix B removed the restriction) and
follows Linux (`ipv6_get_lladdr` reads only the unicast address list). The
solicitation waits for the end of the test, which has its own timer. -/
def NdState.AwaitsTest (n : NdState) : Prop :=
  (¬ ∃ a, n.assignedUnicast a = true) ∧ ∃ a, n.tentative a = true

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
      ((¬ n.AwaitsTest ∧
        max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer) n.retransChangedAt +
          c.timerSlack < t ∧
        ¬ n.Moved t (max (max ((n.nsTimes a).getLast?.getD 0) (n.since a) + n.vars.retransTimer)
          n.retransChangedAt + c.timerSlack) (· = true)) ∨
       (max (max (n.unsendableBase a + maxMulticastSolicit * n.vars.retransTimer)
          ((n.nsTimes a).getLast?.getD 0 + n.vars.retransTimer)) n.retransChangedAt + c.timerSlack < t ∧
        ¬ n.Moved t (max (max (n.unsendableBase a + maxMulticastSolicit * n.vars.retransTimer)
          ((n.nsTimes a).getLast?.getD 0 + n.vars.retransTimer)) n.retransChangedAt + c.timerSlack)
          (· = true)))) ∨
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

/-- An owed solicitation goes from a unicast address `src` assigned to the
interface, to the target's solicited-node group or, probing, to the target
itself at its cached link-layer address. -/
def NsAddressed (n : NdState) (target : Ip6) (act : Action) (ip : IpFields) (r : Request) :
    Prop :=
  (∃ prompt, solicitationSource n.assignedUnicast prompt ip.src) ∧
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
      c.bareIp = false ∧ ∀ silent, Up.unreachable target silent ∉ q.nd.owedUp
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
      EncodesInEthernetUpTo c.deviceMtu (q.nd.solicitationSender c) .none (.ns target) opts ip icmp r w ∧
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
      EncodesInEthernetUpTo c.deviceMtu (q.nd.solicitationSender c) .none .rs opts ip icmp r w ∧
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
/-- The victim states each authorized claim may remove. A send ends no lookup for its own: "If no Neighbor Advertisement is
received after MAX_MULTICAST_SOLICIT solicitations, address resolution has failed" (RFC 4861 7.2.2), and not before. Only the
claim of a listed router may evict a pending resolution, and that also queues its terminal notice. A failed resolution's place is free to
every claim (Linux, `net/core/neighbour.c`, `neigh_forced_gc`: a `NUD_FAILED` entry
is freed at once). -/
def EvictClaim.Removes (claim : EvictClaim) (c : Config) (q : State)
    (t : Nat) (a : Ip6) (m : Bool) (q' : State) : Prop :=
  match claim with
  | .peer _ | .send _ =>
      (∃ en, q.nd.cache a = some en ∧ en.reach = .stale ∧
        (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs ∧
        q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }) ∨
      (q.nd.cache a = none ∧ (q.nd.failedUntil a).isSome = true ∧
        q' = { q.at t with nd := { q.nd with
          failedUntil := fun x => if x = a then none else q.nd.failedUntil x
          missedDeadline := m } })
  | .router _ =>
      (∃ en, q.nd.cache a = some en ∧ en.reach = .incomplete ∧
        !(c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) ∧
        let n1 := q.nd.setEntry t a none false
        q' = { q.at t with nd := { n1 with
          owedUp := n1.owedUp ++ [Up.unreachable a.toList false]
          missedDeadline := m } }) ∨
      (∃ en, q.nd.cache a = some en ∧
        (en.reach = .stale ∨ en.reach = .reachable ∨ en.reach = .delay ∨ en.reach = .probe) ∧
        q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }) ∨
      (q.nd.cache a = none ∧ (q.nd.failedUntil a).isSome = true ∧
        q' = { q.at t with nd := { q.nd with
          failedUntil := fun x => if x = a then none else q.nd.failedUntil x
          missedDeadline := m } })


end Calls
end Link
