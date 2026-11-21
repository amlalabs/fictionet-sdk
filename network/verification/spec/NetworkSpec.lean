module

public import Std

@[expose] public section

/-!
# The whole packet network

## INTERFACE

The network connects configured ports. `step` advances world time and accepts
an ordered finite batch of whole IP packets from one port; `next` pulls one
packet for a port. A cursor API may supply that port by currying these calls.
Invalid ports accept nothing: the step refuses every packet of the batch.
Earlier timestamps are clamped to current time.
All timestamps and delays use the same nonnegative world tick unit.
Every accepted occurrence is delivered unchanged, dropped with its reason, or
held in exactly one destination link. Repeated equal byte strings are distinct
occurrences, numbered in acceptance order. Port capacity includes due packets
which the receiver has not pulled. There is no extra queue after the link.

This is a virtual transport between IP endpoints, not an RFC IP router: it
does not decrement TTL, rewrite headers, fragment, reassemble, emit ICMP, or
interpret a next-hop address supplied by a host. Host IP may change its own
route cache after a Redirect; this network's independently configured routes
never change. A host's subsequently emitted bytes are ordinary new inputs.
The external socket or guest edge is trusted to send only bytes pulled from
its designated gateway port; that edge is outside this specification.

The routing projection below checks only the outer base header's version and
length envelope. IPv4 options, checksums, TTL, addresses' suitability for a
host, IPv6 extension chains, transport checksums and ICMP bodies remain the
endpoint IP protocol's responsibility. This deliberately differs from calling
its full receiver parser: even malformed opaque contents cannot change this
network's route. Structurally malformed outer headers are always dropped.
IPv6 jumbograms are outside this profile: payload length zero denotes exactly
an empty payload. Trailing bytes outside either declared IP length are rejected.

Conditions are a finite, ordered configuration of directed time windows.
The first matching window wins; absent a window the link is open. Conditions
see world time and port numbers, never packet bytes. Existing scheduled packets
retain their due time. Only condition-held packets are reconsidered on `step`;
release pins the original destination port and starts its additional delay at
that step's time. A permanent hold has no unconditional delivery guarantee.
The wake time is clamped to current time for overdue deliveries and also
includes future matching condition boundaries for condition-held packets.
A boundary may be hidden by an earlier matching window, so such a wake can be
conservative. It never asks the driver to sleep past a potential release.

Counters are 64-bit (owner decision, 2026-11-16: "refusal good"). `taken`
never passes `Limit - 1`, and `delivered` and each drop count stay at or below
it. Once `taken` is `Limit - 1` the network refuses input: the step takes none
of the remaining packets and returns them, in order, in its `refused` list,
and nothing else changes. Refusal is the only answer to a full counter;
silent wrap and saturation do not meet the contract.
Mapping a public implementation counter must expose its actual value; a
conversion may not reconstruct a replacement counter from the desired law.
Acceptance order is also the ghost occurrence number used by the trace claims.

World time is 64-bit as well, like the counters: a valid configuration's link
delays, extra delays, window bounds and link holds are below `Limit`, and an
implementation answers every step whose time is below `Limit` (`Call.Timely`).
Due times are sums of such values and may pass `Limit`; they stay exact.

Gateways are a set (owner decision, 2026-11-16): a port listed twice is one
gateway, and configurations that differ only in the order or repetition of
gateways are the same configuration (`Config.Same`).

Creation may refuse (owner decision, 2026-11-16: "bound only what untrusted
sources can grow, at the protocol's own refusals; configuration from trusted
world code is unlimited (Vec built at setup is fine); our own side gets an
API busy refusal"). A configuration is a list of any length and no machine
holds every list, so no bound on its lengths is part of `Config.Valid`.
Instead `create` either refuses or makes a machine that stands for the
initial state (`initialization`). The refusal is meant for lack of room. What
is required is the floor: a configuration every 32-bit machine can index is
always created (`Config.Small`, `creation`). It is not a limit. Once a machine is
created, every timely call answers: the room a running network needs was
settled at creation.

A packet is a byte string a machine can index. Every byte string shorter than
`2 ^ 32` bytes is a packet (`bytes_cover`); every packet with a destination
is at most 65,575 bytes, so nothing routable is left out.

## Requirements

| Source and scope | Required behavior | Definition |
| --- | --- | --- |
| Network design: attachment | Only configured ports accept and deliver | `step`, `next` |
| Network design: wire envelope; RFC 791 section 3.1 | IPv4 version, IHL and total length bound the outer header | `destination` |
| Network design: wire envelope; RFC 8200 section 3 | IPv6 fixed header and payload length bound the packet | `destination` |
| Network design: opaque options; RFC 791 section 3.1 | Source routes do not select another network port | `destination`, `Routed` |
| Network design: opaque extension payload; RFC 8200 sections 4 and 4.5 | Routing headers and fragments use the base destination | `destination`, `Routed` |
| Network design: immutable control plane; RFC 1122 section 3.3.1.2 boundary | Redirects and embedded headers never update network routes | `RoutesFixed` |
| Network design: gateway | Prefix length zero is a default; longest prefix wins | `route` |
| Network design: deterministic choices | Equal prefix lengths choose the first configured route | `prefer` |
| Network design: link conditions | Directed loss, delay and holding are configured independently of bytes | `condition`, `fate`, `release` |
| Network design: link delay | Due time includes both links and configured extra delay | `fate` |
| Network design: finite buffering | Full destination links drop and count the whole occurrence | `occupancy`, `fate`, `Bounded` |
| Network design: order and clock | Pull earliest due, acceptance order among equals; never early | `earlier`, `next` |
| Network design: accounting | Every accepted occurrence has exactly one current disposition | `Accounted`, `UniqueDisposition` |
| Owner decision 2026-11-16: 64-bit counters | A full `taken` counter refuses input, returned in the step's output | `Limit`, `take`, `step` |
| Owner decision 2026-11-16: gateway set | Repeated gateway ports mark one gateway | `Config.Same`, `Represents` |
| Owner decision 2026-11-16: trusted configuration is unlimited, our own side gets a refusal | Creation refuses or stands for the initial state; a small configuration is never refused | `Config.Small`, `RequiredRefinement.initialization`, `RequiredRefinement.creation` |
| 64-bit world clock, as for the counters | Configured times and holds, and call times, are below `Limit` | `Config.Valid`, `Call.Timely` |
| Containment theorem | Delivery has an earlier acceptance and its fixed configured route | `Provenance`, `Contained` |
| Containment theorem | No configured gateway route means no gateway delivery | `NoGatewayRoute`, `NoGatewayDelivery` |
| Spec workstream: progress | All calls return; fair polling and release eventually dispose held input | `Fair`, `EventuallyDisposed`, `RequiredRefinement` |

No Internet RFC supplies examples for this virtual transport. The executable
examples below cover default and specific routes, malformed envelopes, opaque
control contents, delayed delivery, capacity loss, and a rejected early run.

Progress fairness concerns pending work: the driver reaches each held packet's
due time, keeps polling configured ports, and reaches a time after which each
waiting packet's condition no longer holds it. Once there is no pending work,
the clock may stay fixed. Requiring an unbounded clock would make progress
vacuous for the 64-bit implementation. This scheduling assumption does not
assert that a packet is delivered or dropped; that remains the obligation.
-/

namespace NetworkSpec

abbrev Bytes := List UInt8
abbrev Port := Nat
abbrev Time := Nat

inductive Address where
  | v4 (value : Nat)
  | v6 (value : Nat)
  deriving DecidableEq, Repr

def Address.width : Address → Nat
  | .v4 _ => 32
  | .v6 _ => 128

def Address.value : Address → Nat
  | .v4 n | .v6 n => n

def Address.Valid (a : Address) : Prop := a.value < 2 ^ a.width

def byte (b : Bytes) (i : Nat) : Nat := ((b[i]?).map UInt8.toNat).getD 0

def number (b : Bytes) (start count : Nat) : Nat :=
  ((b.drop start).take count).foldl (fun n v => n * 256 + v.toNat) 0

/-- Only outer fixed fields participate. Options, extension chains, fragment
offsets, protocols, Redirect targets and quoted destinations are opaque. -/
def destination (b : Bytes) : Option Address :=
  if byte b 0 / 16 = 4 then
    let header := byte b 0 % 16 * 4
    let total := number b 2 2
    if 20 ≤ header ∧ header ≤ total ∧ total = b.length then
      some (.v4 (number b 16 4))
    else none
  else if byte b 0 / 16 = 6 then
    if 40 ≤ b.length ∧ 40 + number b 4 2 = b.length then
      some (.v6 (number b 24 16))
    else none
  else none

/-- Any changes outside these IPv4 routing fields leave the result unchanged,
including arbitrary options, fragment metadata, ICMP and embedded headers. -/
theorem ipv4_opaque (a b : Bytes) (version : byte b 0 / 16 = 4)
    (first : byte a 0 = byte b 0) (size : a.length = b.length)
    (total : number a 2 2 = number b 2 2) (address : number a 16 4 = number b 16 4) :
    destination a = destination b := by
  simp [destination, first, version, total, size, address]

/-- IPv6 extension chains and transport/control contents have no influence on
the route. Only the base destination and fixed envelope fields are read. -/
theorem ipv6_opaque (a b : Bytes) (version : byte b 0 / 16 = 6)
    (first : byte a 0 = byte b 0) (size : a.length = b.length)
    (payload : number a 4 2 = number b 4 2) (address : number a 24 16 = number b 24 16) :
    destination a = destination b := by
  simp [destination, first, version, payload, size, address]

structure Prefix where
  address : Address
  length : Nat
  deriving DecidableEq, Repr

def Prefix.Valid (p : Prefix) : Prop :=
  p.address.Valid ∧ p.length ≤ p.address.width

def prefixMatches (p : Prefix) (a : Address) : Bool :=
  decide (p.address.width = a.width ∧ p.length ≤ a.width ∧
    p.address.value / 2 ^ (a.width - p.length) = a.value / 2 ^ (a.width - p.length))

structure Route where
  network : Prefix
  port : Port
  deriving DecidableEq, Repr

/-- Strict improvement preserves the earlier route when lengths are equal. -/
def prefer (a : Address) (best : Option Route) (candidate : Route) : Option Route :=
  if prefixMatches candidate.network a then
    match best with
    | none => some candidate
    | some previous =>
        if previous.network.length < candidate.network.length then some candidate else best
  else best

def route (routes : List Route) (a : Address) : Option Port :=
  ((routes.foldl (prefer a) none).map Route.port)

structure Link where
  delay : Time
  holds : Nat
  deriving DecidableEq, Repr

inductive Condition where
  | open (extraDelay : Time := 0)
  | drop
  | hold
  deriving DecidableEq, Repr

structure Window where
  fromPort : Port
  toPort : Port
  start : Time
  stop : Option Time
  effect : Condition
  deriving DecidableEq, Repr

def Window.applies (w : Window) (now : Time) (fromPort toPort : Port) : Bool :=
  w.fromPort == fromPort && w.toPort == toPort && decide (w.start ≤ now) &&
    (w.stop.map (fun stop => decide (now < stop))).getD true

structure Config where
  links : List Link
  routes : List Route
  gateways : List Port
  windows : List Window := []
  deriving DecidableEq, Repr

/-- Counters and world time are 64-bit (owner decision, 2026-11-16, for the
counters): `taken` stays below this, and so do configured times and holds. -/
def Limit : Nat := 2 ^ 64

def Condition.Bounded : Condition → Prop
  | .open extra => extra < Limit
  | _ => True

def Config.Valid (c : Config) : Prop :=
  (∀ l ∈ c.links, l.delay < Limit ∧ l.holds < Limit) ∧
  (∀ r ∈ c.routes, r.network.Valid ∧ r.port < c.links.length) ∧
  (∀ p ∈ c.gateways, p < c.links.length) ∧
  (∀ w ∈ c.windows, w.fromPort < c.links.length ∧ w.toPort < c.links.length ∧
    w.start < Limit ∧ w.effect.Bounded ∧
    match w.stop with | none => True | some stop => w.start < stop ∧ stop < Limit)

/-- A configuration every 32-bit machine has room for. `create` may refuse a
valid configuration for lack of room, never one this small. -/
def Config.Small (c : Config) : Prop :=
  c.links.length < 2 ^ 16 ∧ c.routes.length < 2 ^ 16 ∧ c.windows.length < 2 ^ 16 ∧
    ∀ l ∈ c.links, l.holds < 2 ^ 32

/-- Gateways are a set: their order and repetition carry no meaning. -/
def Config.Same (a b : Config) : Prop :=
  a.links = b.links ∧ a.routes = b.routes ∧ a.windows = b.windows ∧
    ∀ p, p ∈ a.gateways ↔ p ∈ b.gateways

def condition (c : Config) (now : Time) (fromPort toPort : Port) : Condition :=
  ((c.windows.find? (fun w => w.applies now fromPort toPort)).map Window.effect).getD (.open 0)

structure Packet where
  ordinal : Nat
  source : Port
  accepted : Time
  bytes : Bytes
  deriving DecidableEq, Repr

structure Held where
  packet : Packet
  target : Port
  baseDue : Time
  due : Option Time
  deriving DecidableEq, Repr

inductive DropReason where
  | malformed
  | unrouted
  | full
  | condition
  deriving DecidableEq, Repr

structure DropNote where
  packet : Packet
  reason : DropReason
  deriving DecidableEq, Repr

structure Counts where
  malformed : Nat := 0
  unrouted : Nat := 0
  full : Nat := 0
  condition : Nat := 0
  deriving DecidableEq, Repr

def Counts.total (c : Counts) : Nat := c.malformed + c.unrouted + c.full + c.condition

def Counts.add (c : Counts) : DropReason → Counts
  | .malformed => { c with malformed := c.malformed + 1 }
  | .unrouted => { c with unrouted := c.unrouted + 1 }
  | .full => { c with full := c.full + 1 }
  | .condition => { c with condition := c.condition + 1 }

structure State where
  config : Config
  now : Time := 0
  held : List Held := []
  taken : Nat := 0
  delivered : Nat := 0
  drops : Counts := {}
  deriving DecidableEq, Repr

def initial (c : Config) : State := { config := c }

def occupancy (s : State) (p : Port) : Nat := (s.held.filter (fun h => h.target == p)).length

def Accounted (s : State) : Prop := s.taken = s.delivered + s.drops.total + s.held.length

def Bounded (s : State) : Prop :=
  (∀ h ∈ s.held, h.target < s.config.links.length) ∧
  (∀ p link, s.config.links[p]? = some link → occupancy s p ≤ link.holds)

def OrderedOccurrences (s : State) : Prop :=
  (s.held.map (fun h => h.packet.ordinal)).Nodup ∧
  ∀ h ∈ s.held, h.packet.ordinal < s.taken

inductive Fate where
  | drop (reason : DropReason)
  | keep (h : Held)
  deriving DecidableEq, Repr

def fate (s : State) (p : Packet) : Fate :=
  match destination p.bytes with
  | none => .drop .malformed
  | some address =>
    match route s.config.routes address with
    | none => .drop .unrouted
    | some target =>
      match s.config.links[p.source]?, s.config.links[target]? with
      | some fromLink, some toLink =>
        let base := p.accepted + fromLink.delay + toLink.delay
        match condition s.config s.now p.source target with
        | .drop => .drop .condition
        | effect =>
          if toLink.holds ≤ occupancy s target then .drop .full else
          .keep ⟨p, target, base, match effect with
            | .open extra => some (base + extra)
            | _ => none⟩
      | _, _ => .drop .unrouted

def arrive (s : State) (source : Port) (bytes : Bytes) : State × Option DropNote :=
  let packet : Packet := ⟨s.taken, source, s.now, bytes⟩
  match fate s packet with
  | .drop reason =>
      ({ s with taken := s.taken + 1, drops := s.drops.add reason }, some ⟨packet, reason⟩)
  | .keep h => ({ s with taken := s.taken + 1, held := s.held ++ [h] }, none)

/-- A released packet keeps its original route and both original link delays.
Previously scheduled packets ignore later condition changes. -/
def release (c : Config) (now : Time) (h : Held) : Fate :=
  match h.due with
  | some _ => .keep h
  | none =>
      match condition c now h.packet.source h.target with
      | .drop => .drop .condition
      | .hold => .keep h
      | .open extra => .keep { h with due := some (max h.baseDue now + extra) }

def advance (s : State) (now : Time) : State × List DropNote :=
  let now := max s.now now
  s.held.foldl (fun (acc : State × List DropNote) h =>
    match release s.config now h with
    | .keep h => ({ acc.1 with held := acc.1.held ++ [h] }, acc.2)
    | .drop reason =>
        ({ acc.1 with drops := acc.1.drops.add reason }, acc.2 ++ [⟨h.packet, reason⟩]))
    ({ s with now := now, held := [] }, [])

def sooner (a b : Option Time) : Option Time :=
  match a, b with
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def wake (s : State) : Option Time :=
  s.held.foldl (fun best h => sooner best (match h.due with
    | some due => some (max s.now due)
    | none =>
        (s.config.windows.filter (fun w => w.fromPort == h.packet.source && w.toPort == h.target)).foldl
          (fun best w => ([w.start] ++ w.stop.toList).foldl
            (fun best boundary => if s.now < boundary then sooner best (some boundary) else best) best)
          none)) none

/-- `refused` holds, in order, the packets the step did not take: all of them
at an invalid port, and every packet after `taken` reached `Limit - 1`. -/
structure StepOutput where
  accepted : Bool
  drops : List DropNote
  refused : List Bytes
  wake : Option Time
  deriving DecidableEq, Repr

/-- Takes a batch from a valid port. A packet is taken only while `taken` can
count it; once it cannot, the packet is refused and nothing else changes. -/
def take (s : State) (source : Port) (packets : List Bytes) (drops : List DropNote) :
    State × List DropNote × List Bytes :=
  let result := packets.foldl (fun (acc : State × List DropNote × List Bytes) bytes =>
    if acc.1.taken + 1 < Limit then
      let taken := arrive acc.1 source bytes
      (taken.1, taken.2.toList ++ acc.2.1, acc.2.2)
    else (acc.1, acc.2.1, bytes :: acc.2.2)) (s, drops.reverse, [])
  (result.1, result.2.1.reverse, result.2.2.reverse)

def step (s : State) (now : Time) (source : Port) (packets : List Bytes) : State × StepOutput :=
  let moved := advance s now
  if source < s.config.links.length then
    let result := take moved.1 source packets moved.2
    (result.1, ⟨true, result.2.1, result.2.2, wake result.1⟩)
  else (moved.1, ⟨false, moved.2, packets, wake moved.1⟩)

def ready (s : State) (port : Port) (h : Held) : Bool :=
  h.target == port && (h.due.map (fun due => decide (due ≤ s.now))).getD false

def earlier (a b : Held) : Bool :=
  decide (a.due.getD 0 < b.due.getD 0 ∨
    (a.due = b.due ∧ a.packet.ordinal < b.packet.ordinal))

def chosen (s : State) (port : Port) : Option Held :=
  (s.held.filter (ready s port)).foldl (fun best h =>
    match best with
    | none => some h
    | some old => if earlier h old then some h else best) none

structure Delivery where
  port : Port
  packet : Packet
  deriving DecidableEq, Repr

def next (s : State) (port : Port) : State × Option Delivery :=
  if port < s.config.links.length then
    match chosen s port with
    | none => (s, none)
    | some h =>
        ({ s with
          held := s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)
          delivered := s.delivered + 1 }, some ⟨port, h.packet⟩)
  else (s, none)

inductive Action where
  | step (now : Time) (source : Port) (packets : List Bytes)
  | next (port : Port)
  deriving DecidableEq, Repr

inductive Observation where
  | stepped (output : StepOutput)
  | pulled (output : Option Delivery)
  deriving DecidableEq, Repr

def evaluate (s : State) : Action → State × Observation
  | .step now source packets => let r := step s now source packets; (r.1, .stepped r.2)
  | .next port => let r := next s port; (r.1, .pulled r.2)

def Transition (s : State) (a : Action) (o : Observation) (after : State) : Prop :=
  evaluate s a = (after, o)

structure Entry where
  before : State
  action : Action
  output : Observation
  after : State
  deriving DecidableEq, Repr

inductive Run (c : Config) : State → List Entry → State → Prop where
  | empty : Run c (initial c) [] (initial c)
  | append {start history before a o after} :
      Run c start history before → Transition before a o after →
      Run c start (history ++ [⟨before, a, o, after⟩]) after

theorem run_entries {c start history last} (run : Run c start history last) :
    ∀ e ∈ history, Transition e.before e.action e.output e.after := by
  induction run with
  | empty => simp
  | append previous transition ih =>
      intro e member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with member | same
      · exact ih e member
      · subst e; exact transition

def Takes (e : Entry) (p : Packet) : Prop :=
  ∃ now source packets output index,
    e.action = .step now source packets ∧ e.output = .stepped output ∧ output.accepted = true ∧
    index + output.refused.length < packets.length ∧
    packets[index]? = some p.bytes ∧ p.ordinal = e.before.taken + index ∧
    p.source = source ∧ p.accepted = max e.before.now now

def Delivers (e : Entry) (p : Packet) (port : Port) : Prop :=
  e.action = .next port ∧ e.output = .pulled (some ⟨port, p⟩)

def Drops (e : Entry) (p : Packet) : Prop :=
  ∃ output note, e.output = .stepped output ∧ note ∈ output.drops ∧ note.packet = p

def Routed (c : Config) (p : Packet) (port : Port) : Prop :=
  ∃ address, destination p.bytes = some address ∧ route c.routes address = some port

def RoutesFixed (c : Config) (history : List Entry) (last : State) : Prop :=
  last.config = c ∧ ∀ e ∈ history, e.before.config = c ∧ e.after.config = c

/-- Index ordering makes acceptance strictly earlier than delivery; all packet
fields, including the unchanged bytes and occurrence number, agree. -/
def Provenance (history : List Entry) : Prop :=
  ∀ i e p port, history[i]? = some e → Delivers e p port →
    ∃ (j : Nat) (prior : Entry), j < i ∧ history[j]? = some prior ∧ Takes prior p

def Contained (c : Config) (history : List Entry) : Prop :=
  ∀ e ∈ history, ∀ p port, Delivers e p port → Routed c p port

def NoGatewayRoute (c : Config) : Prop :=
  ∀ bytes port, port ∈ c.gateways → ¬ ∃ address,
    destination bytes = some address ∧ route c.routes address = some port

def NoGatewayDelivery (c : Config) (history : List Entry) : Prop :=
  ∀ e ∈ history, ∀ p port, port ∈ c.gateways → ¬ Delivers e p port

/-- Every accepted occurrence is held once, dropped once, or delivered once.
The sum is over events, so equal bytes cannot hide loss or redelivery. -/
def UniqueDisposition (history : List Entry) (last : State) : Prop :=
  ∀ e ∈ history, ∀ p, Takes e p →
    (last.held.filter (fun h => h.packet == p)).length +
      (history.filter (fun x => match x.action, x.output with
        | .next port, .pulled (some d) => d.port == port && d.packet == p
        | _, _ => false)).length +
      (history.flatMap (fun x => match x.output with
        | .stepped output => output.drops.filter (fun d => d.packet == p)
        | _ => [])).length = 1

/-- Poll every configured port, reach each held packet's due time, and reach
a time after which each waiting packet's condition no longer holds it.
An idle network need not advance a finite world clock without bound. -/
def Fair (states : Nat → State) (actions : Nat → Action) : Prop :=
  (∀ i h, h ∈ (states i).held → ∀ due, h.due = some due →
    ∃ j, i ≤ j ∧ due ≤ (states j).now) ∧
  (∀ port start, port < (states 0).config.links.length →
    ∃ i, start ≤ i ∧ actions i = .next port) ∧
  (∀ i h, h ∈ (states i).held → h.due = none →
    ∃ bound j, i ≤ j ∧ bound ≤ (states j).now ∧
      ∀ now, bound ≤ now → condition (states 0).config now h.packet.source h.target ≠ .hold)

def EventuallyDisposed (states : Nat → State) : Prop :=
  ∀ i h, h ∈ (states i).held → ∃ j, i ≤ j ∧
    ∀ k, j ≤ k → ∀ pending ∈ (states k).held, pending.packet.ordinal ≠ h.packet.ordinal

/-! ## Executable examples -/

def sample : Bytes := [69, 0, 0, 20, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2]

def exampleConfig : Config :=
  { links := [⟨5, 2⟩, ⟨7, 1⟩, ⟨0, 1⟩]
    routes := [⟨⟨.v4 0, 0⟩, 2⟩, ⟨⟨.v4 167772162, 32⟩, 1⟩]
    gateways := [2] }

def acceptedState : State := (step (initial exampleConfig) 0 0 [sample]).1
def dueState : State := (step acceptedState 12 0 []).1

theorem example_config_valid : exampleConfig.Valid := by
  simp [Config.Valid, exampleConfig, Prefix.Valid, Address.Valid, Address.value, Address.width, Limit]
theorem example_config_small : exampleConfig.Small := by
  simp [Config.Small, exampleConfig]
theorem example_destination : destination sample = some (.v4 167772162) := by decide
example : route exampleConfig.routes (.v4 167772162) = some 1 := by decide
example : route exampleConfig.routes (.v4 167772163) = some 2 := by decide
example : route exampleConfig.routes (.v6 167772162) = none := by decide
example : route [⟨⟨.v4 0, 0⟩, 2⟩, ⟨⟨.v4 0, 0⟩, 1⟩] (.v4 7) = some 2 := by decide
example : destination [] = none := by decide
example : destination (0 :: sample.tail) = none := by decide
example : destination (68 :: sample.tail) = none := by decide
example : destination (sample.take 19) = none := by decide
example : destination (sample ++ [0]) = none := by decide
example : (next acceptedState 1).2 = none := by decide
example : (next dueState 1).2 = some ⟨1, ⟨0, 0, 0, sample⟩⟩ := by decide
example : ((step acceptedState 0 0 [sample]).2.drops.map DropNote.reason) = [.full] := by decide
example : (step (initial exampleConfig) 0 3 [sample]).2.refused = [sample] := by decide

/-- One packet short of the limit, the first packet is taken and the second
refused, with nothing else changed. -/
def nearlyFull : State := { initial exampleConfig with taken := Limit - 2 }

theorem full_counter_refuses :
    (step nearlyFull 0 0 [sample, sample]).2.refused = [sample] ∧
    (step nearlyFull 0 0 [sample, sample]).1.taken = Limit - 1 := by decide

example : Config.Same exampleConfig { exampleConfig with gateways := [2, 2] } := by
  simp [Config.Same, exampleConfig]

/-- Source-route option contents and a Redirect-like payload cannot replace the
outer destination. The deliberately unchecked checksum remains opaque too. -/
def sourceRoutePacket : Bytes :=
  [70, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 1, 10, 0, 0, 2,
   131, 4, 4, 255, 5, 1, 0, 0]

def extensionPacket : Bytes :=
  [96, 0, 0, 0, 0, 8, 43, 64] ++ List.replicate 16 0 ++
  List.replicate 15 0 ++ [2, 44, 0, 0, 1, 255, 255, 255, 255]

example : destination sourceRoutePacket = destination sample := by decide
example : destination extensionPacket = some (.v6 2) := by decide
example : destination (extensionPacket.take 39) = none := by decide

def heldConfig : Config :=
  { exampleConfig with windows := [⟨0, 1, 0, some 20, .hold⟩] }

def conditionHeldState : State := (step (initial heldConfig) 0 0 [sample]).1

theorem finite_hold_wakes : wake conditionHeldState = some 20 := by decide
theorem finite_hold_releases :
    (next (step conditionHeldState 20 0 []).1 1).2 = some ⟨1, ⟨0, 0, 0, sample⟩⟩ := by decide
theorem overdue_wake : (step dueState 30 0 []).2.wake = some 30 := by decide

def positiveHistory : List Entry :=
  [⟨initial exampleConfig, .step 0 0 [sample], (evaluate (initial exampleConfig) (.step 0 0 [sample])).2,
      acceptedState⟩] ++
  [⟨acceptedState, .step 12 0 [], (evaluate acceptedState (.step 12 0 [])).2, dueState⟩] ++
  [⟨dueState, .next 1, .pulled (next dueState 1).2, (next dueState 1).1⟩]

theorem positive_run : Run exampleConfig (initial exampleConfig) positiveHistory (next dueState 1).1 := by
  unfold positiveHistory
  apply Run.append
  · apply Run.append
    · exact Run.append Run.empty rfl
    · rfl
  · rfl

theorem early_run_rejected :
    ¬ Transition acceptedState (.next 1) (.pulled (some ⟨1, ⟨0, 0, 0, sample⟩⟩))
      (next dueState 1).1 := by unfold Transition; decide

theorem wrong_port_rejected :
    ¬ Transition dueState (.next 2) (.pulled (some ⟨2, ⟨0, 0, 0, sample⟩⟩))
      (next dueState 1).1 := by unfold Transition; decide

theorem duplicate_pull_rejected :
    ¬ Transition (next dueState 1).1 (.next 1) (.pulled (some ⟨1, ⟨0, 0, 0, sample⟩⟩))
      (next dueState 1).1 := by unfold Transition; decide

def rejectedHistory : List Entry :=
  positiveHistory.take 1 ++
  [⟨acceptedState, .next 1, .pulled (some ⟨1, ⟨0, 0, 0, sample⟩⟩), (next dueState 1).1⟩]

theorem rejected_run :
    ¬ Run exampleConfig (initial exampleConfig) rejectedHistory (next dueState 1).1 := by
  intro run
  apply early_run_rejected
  exact run_entries run
    ⟨acceptedState, .next 1, .pulled (some ⟨1, ⟨0, 0, 0, sample⟩⟩), (next dueState 1).1⟩
    (List.mem_append_right _ (by simp))

#print axioms ipv4_opaque
#print axioms ipv6_opaque
#print axioms positive_run
#print axioms rejected_run
#print axioms finite_hold_wakes
#print axioms finite_hold_releases
#print axioms wrong_port_rejected
#print axioms duplicate_pull_rejected
#print axioms full_counter_refuses

/-! ## Conversion and implementation obligations

These are obligations on externally supplied actual operations. Public packets
carry only bytes; public drop notes carry bytes and a reason. Source, acceptance
time and occurrence numbers are logical metadata in the model history, never
additional requirements on the public packet type. `VisibleState` exposes the
actual configuration, time, held bytes/target/due rows and public counters.
Physical row order may differ, but every row must correspond with multiplicity.

The adapter only converts these fields, byte containers, results and the
explicit/cursor port argument. It must not route, parse, schedule, invent
counters, or replace an implementation operation by this model. `Execution`
uses only the supplied operations. `Matches` relates an already executed
prefix to an initial model run with exactly the same erased observations.
Its existence is an obligation, not an assumed property of the implementation.
-/

structure VisibleState where
  config : Config
  now : Time
  held : List (Bytes × Port × Option Time)
  taken : Nat
  delivered : Nat
  drops : Counts

structure VisibleStep where
  accepted : Bool
  drops : List (Bytes × DropReason)
  refused : List Bytes
  wake : Option Time
  deriving DecidableEq, Repr

def StepOutput.erase (o : StepOutput) : VisibleStep :=
  ⟨o.accepted, o.drops.map (fun d => (d.packet.bytes, d.reason)), o.refused, o.wake⟩

structure VisibleDelivery where
  source : Port
  ordinal : Nat
  bytes : Bytes
  deriving DecidableEq, Repr

def Delivery.erase (d : Delivery) : VisibleDelivery :=
  ⟨d.packet.source, d.packet.ordinal, d.packet.bytes⟩

inductive VisibleObservation where
  | stepped (output : VisibleStep)
  | pulled (output : Option VisibleDelivery)
  deriving DecidableEq, Repr

def Observation.erase : Observation → VisibleObservation
  | .stepped output => .stepped output.erase
  | .pulled output => .pulled (output.map Delivery.erase)

structure VisibleEntry where
  action : Action
  output : VisibleObservation
  deriving DecidableEq, Repr

def Entry.erase (e : Entry) : VisibleEntry := ⟨e.action, e.output.erase⟩

structure Implementation where
  Machine : Type
  PacketBytes : Type
  StepResult : Type
  NextResult : Type
  create : Config → Option Machine
  step : Machine → Time → Port → List PacketBytes → Option (Machine × StepResult)
  next : Machine → Port → Option (Machine × NextResult)
  view : Machine → VisibleState
  bytes : PacketBytes → Bytes
  stepResult : StepResult → VisibleStep
  nextResult : NextResult → Option VisibleDelivery

def Represents (i : Implementation) (actual : i.Machine) (model : State) : Prop :=
  (i.view actual).config.Same model.config ∧ (i.view actual).now = model.now ∧
  (i.view actual).held.Perm (model.held.map (fun h => (h.packet.bytes, h.target, h.due))) ∧
  (i.view actual).taken = model.taken ∧ (i.view actual).delivered = model.delivered ∧
  (i.view actual).drops = model.drops

inductive Call (i : Implementation) where
  | step (now : Time) (source : Port) (packets : List i.PacketBytes)
  | next (port : Port)

/-- A call at a 64-bit world time. -/
def Call.Timely {i : Implementation} : Call i → Prop
  | .step now _ _ => now < Limit
  | .next _ => True

def Call.action {i : Implementation} : Call i → Action
  | .step now source packets => .step now source (packets.map i.bytes)
  | .next port => .next port

def invoke (i : Implementation) (s : i.Machine) : Call i → Option (i.Machine × VisibleObservation)
  | .step now source packets => (i.step s now source packets).map (fun r => (r.1, .stepped (i.stepResult r.2)))
  | .next port => (i.next s port).map (fun r => (r.1, .pulled (i.nextResult r.2)))

inductive Execution (i : Implementation) (c : Config) : i.Machine → List VisibleEntry → Prop where
  | initial {s} : i.create c = some s → Execution i c s []
  | call {s history call after output} : Execution i c s history →
      invoke i s call = some (after, output) →
      Execution i c after (history ++ [⟨call.action, output⟩])

def Matches (i : Implementation) (c : Config) (actual : i.Machine)
    (history : List VisibleEntry) (model : State) : Prop :=
  ∃ modelHistory, Run c (initial c) modelHistory model ∧
    modelHistory.map Entry.erase = history ∧ Represents i actual model

def Explains (i : Implementation) (c : Config) (actual : i.Machine)
    (history : List VisibleEntry) (property : List Entry → State → Prop) : Prop :=
  ∃ modelHistory model, Run c (initial c) modelHistory model ∧
    modelHistory.map Entry.erase = history ∧ Represents i actual model ∧ property modelHistory model

def VisibleContained (c : Config) (history : List VisibleEntry) : Prop :=
  ∀ e ∈ history, ∀ delivery port, e.action = .next port → e.output = .pulled (some delivery) →
    ∃ address, destination delivery.bytes = some address ∧ route c.routes address = some port

def VisibleNoGatewayDelivery (c : Config) (history : List VisibleEntry) : Prop :=
  ∀ e ∈ history, ∀ delivery port, port ∈ c.gateways →
    e.action = .next port → e.output ≠ .pulled (some delivery)

/-- Creating a valid configuration refuses, or makes a machine that stands for
the initial state; a small one is never refused. Every actual call at a
64-bit time on a created machine terminates with the prescribed response,
including malformed bytes, invalid ports, old timestamps and refusal once
`taken` is full. Reachability is generated by the supplied constructor and
calls.
No assumed routing, conservation, progress or containment premise is allowed. -/
structure RequiredRefinement (i : Implementation) : Prop where
  bytes_cover : ∀ bytes : Bytes, bytes.length < 2 ^ 32 →
    ∃ packet : i.PacketBytes, i.bytes packet = bytes
  initialization : ∀ c s, c.Valid → i.create c = some s → Represents i s (initial c)
  creation : ∀ c, c.Valid → c.Small → ∃ s, i.create c = some s
  totality : ∀ c s history call, c.Valid → Execution i c s history → call.Timely →
    ∃ after output, invoke i s call = some (after, output)
  step_refines : ∀ c s history model now source packets after output,
    c.Valid → Execution i c s history → Matches i c s history model →
    i.step s now source packets = some (after, output) →
    Represents i after (step model now source (packets.map i.bytes)).1 ∧
    i.stepResult output = (step model now source (packets.map i.bytes)).2.erase
  next_refines : ∀ c s history model port after output,
    c.Valid → Execution i c s history → Matches i c s history model →
    i.next s port = some (after, output) →
    Represents i after (next model port).1 ∧
    i.nextResult output = ((next model port).2.map Delivery.erase)
  trace_lift : ∀ c s history, c.Valid → Execution i c s history →
    ∃ model, Matches i c s history model
  routes_fixed : ∀ c s history, c.Valid → Execution i c s history →
    (i.view s).config.Same c ∧ Explains i c s history (RoutesFixed c)
  counted : ∀ c s history, c.Valid → Execution i c s history →
    (i.view s).taken = (i.view s).delivered + (i.view s).drops.total + (i.view s).held.length
  capacity : ∀ c s history, c.Valid → Execution i c s history →
    Explains i c s history (fun _ model => Bounded model)
  occurrences : ∀ c s history, c.Valid → Execution i c s history →
    Explains i c s history (fun _ model => OrderedOccurrences model)
  provenance : ∀ c s history, c.Valid → Execution i c s history →
    Explains i c s history (fun trace _ => Provenance trace)
  containment : ∀ c s history, c.Valid → Execution i c s history → VisibleContained c history
  single_disposition : ∀ c s history, c.Valid → Execution i c s history →
    Explains i c s history UniqueDisposition
  no_gateway : ∀ c s history, c.Valid → Execution i c s history →
    NoGatewayRoute c → VisibleNoGatewayDelivery c history
  progress : ∀ c (states : Nat → i.Machine) (calls : Nat → Call i) (outputs : Nat → VisibleObservation),
    c.Valid → i.create c = some (states 0) →
    (∀ n, invoke i (states n) (calls n) = some (states (n + 1), outputs n)) →
    ∃ model : Nat → State, model 0 = initial c ∧
      (∀ n, Represents i (states n) (model n)) ∧
      (∀ n, (evaluate (model n) (calls n).action).1 = model (n + 1) ∧
        (evaluate (model n) (calls n).action).2.erase = outputs n) ∧
      (Fair model (fun n => (calls n).action) → EventuallyDisposed model)

end NetworkSpec
