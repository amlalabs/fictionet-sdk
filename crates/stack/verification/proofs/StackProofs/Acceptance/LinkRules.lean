import RfcFormLinkReading

/-! # Link's rules, with the settings a program changes

`Link.Calls` is `rfc/link` read as a layer: Ethernet (RFC 894), ARP (RFC 826, RFC 1122 2.3.2) and
Neighbor Discovery (RFC 4861, RFC 4862), at one fixed setting. Here a host may change its settings
while it runs, as a program can: its IPv4 and IPv6 addresses, the broadcast addresses of its
networks, its hardware address, and a neighbour the program names. Every event of Link itself is
judged by `Link.Calls` at the settings of its moment.

A change of a setting passes nothing between the layers and sends nothing. What it does to what
Link already holds:

* a broadcast address is no one station's, so no ARP question about it stays open;
* a reply still owed goes with the hardware address the station has when it goes (RFC 826: "Swap
  hardware and protocol fields, putting the local hardware and protocol addresses in the sender
  fields");
* a reply still owed for an address that the station gave up may not go any more (RFC 826: "?Am I the
  target protocol address?"), so it is dropped;
* a neighbour the program names is an entry of the translation table, merged now, and the address
  has no other. -/

open Machines

set_option autoImplicit false

namespace StackAccept

noncomputable section

/-- The hardware address of the station: its octets, and the same as one address. -/
structure Station where
  hw : _root_.Link.Bytes
  mac : _root_.Link.Eth.Mac
  individual : _root_.Link.Eth.isGroup mac = false

/-- Link's state, with the settings that change. -/
structure LinkHost where
  broadcasts : List _root_.Link.Bytes
  station : Station
  state : _root_.Link.Calls.State

inductive LinkEvent where
  /-- An event of Link's own rules. -/
  | rule (e : _root_.Link.Calls.Ev)
  /-- The interface takes or gives up an IPv4 address. -/
  | address4 (asked : StackBoundary.Address4Request)
  /-- The same for IPv6, at `t`: Duplicate Address Detection starts. -/
  | address6 (t : Nat) (asked : StackBoundary.AddressRequest) (own : List _root_.Link.Nd.Host.OwnAddress)
      (reports : List StackBoundary.AddressReport)
  /-- The broadcast addresses of the interface's networks. -/
  | broadcasts (all : List _root_.Link.Bytes)
  | station (new : Station)
  | neighbour (address mac : _root_.Link.Bytes)
  /-- The replies owed for an address that was given up are dropped. -/
  | dropped (address : _root_.Link.Bytes)

/-- The settings in force. -/
def LinkHost.settings (c : _root_.Link.Calls.Config) (q : LinkHost) : _root_.Link.Calls.Config :=
  { c with station := { c.station with
      ipv4Broadcasts := q.broadcasts
      st := { c.station.st with hw := q.station.hw }
      recog := { c.station.recog with station := q.station.mac, station_individual := q.station.individual } } }

def LinkHost.first (c : _root_.Link.Calls.Config) : LinkHost where
  broadcasts := c.station.ipv4Broadcasts
  station := ⟨c.station.st.hw, c.station.recog.station, c.station.recog.station_individual⟩
  state := .initial c

open Classical in
/-- No ARP question about a broadcast address is open. The times of the requests stay: the address may stop being one within the
second, and "The recommended maximum rate is 1 per second per destination" (RFC 1122 2.3.2.1). -/
def noBroadcast (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  let single := fun row : _root_.Link.Bytes × Nat => decide (¬ c.station.isIpv4Broadcast row.1)
  { q with
    arp := { q.arp with unanswered := q.arp.unanswered.filter single }
    failed4 := q.failed4.filter single }

/-- Every reply owed goes from the hardware address `hw`. -/
def fromStation (hw : _root_.Link.Bytes) (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  { q with arp := { q.arp with owed := q.arp.owed.map fun owed => { owed with
      st := { owed.st with hw }
      reply := { owed.reply with packet := { owed.reply.packet with sha := hw } } } } }

/-- No reply that says `address` is ours is owed. -/
def withoutReplies (address : _root_.Link.Bytes) (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  { q with arp := { q.arp with owed := q.arp.owed.filter fun owed => decide (owed.reply.packet.spa ≠ address) } }

/-- `address` is at `mac`, as of now. The pair ends the count of the requests for `address` and the hold after a failed lookup
of it, as one that a packet gives does (`Link.Station.State.learns`): the next lookup counts its own. -/
def withNeighbour (address mac : _root_.Link.Bytes) (q : _root_.Link.Calls.State) : _root_.Link.Calls.State :=
  { q with
    arp := { q.arp with
      table := q.arp.table.filter (fun entry => decide (entry.1.spa ≠ address)) ++
        [(⟨_root_.Link.Eth.etherTypeIPv4, address, mac⟩, ⟨q.arp.clock, q.arp.clock, true⟩)]
      unanswered := q.arp.unanswered.filter fun request => decide (request.1 ≠ address) }
    failed4 := q.failed4.filter fun row => decide (row.1 ≠ address) }

/-- The event is the program's call that gives or takes an address: it has a form of its own here. -/
def _root_.Link.Calls.Ev.asks : _root_.Link.Calls.Ev → Bool
  | .address4 _ | .request .. => true
  | _ => false

def LinkStep (c : _root_.Link.Calls.Config) (q : LinkHost) (e : LinkEvent) (q' : LinkHost) : Prop :=
  match e with
  | .rule e => e.asks = false ∧ ∃ state, _root_.Link.Calls.Step (q.settings c) q.state e state ∧ q' = { q with state }
  | .address4 asked => ∃ state, _root_.Link.Calls.Step (q.settings c) q.state (.address4 asked) state ∧ q' = { q with state }
  | .address6 t asked own reports =>
    ∃ state, _root_.Link.Calls.Step (q.settings c) q.state (.request t asked own reports) state ∧ q' = { q with state }
  | .broadcasts all => q' = { q with broadcasts := all, state := noBroadcast ({ q with broadcasts := all }.settings c) q.state }
  | .station new => q' = { q with station := new, state := fromStation new.hw q.state }
  | .neighbour address mac => q' = { q with state := withNeighbour address mac q.state }
  | .dropped address => address ∉ q.state.addrs4.map Prod.snd ∧ q' = { q with state := withoutReplies address q.state }

/-- While no setting changes, Link's rules are the ones of `Link.Calls` at the settings it began with. -/
theorem linkRuns_rules {c : _root_.Link.Calls.Config} {log : List _root_.Link.Calls.Ev} (none_ : ∀ e ∈ log, e.asks = false) (x : LinkHost) :
    Rfc.Runs (· = LinkHost.first c) (LinkStep c) (log.map .rule) x ↔
      ∃ q, Rfc.Runs (· = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) log q ∧
        x = { LinkHost.first c with state := q } := by
  induction log using List.reverseRecOn generalizing x with
  | nil =>
    constructor
    · intro runs
      generalize is : List.map LinkEvent.rule [] = all at runs
      cases runs with
      | nil first => exact ⟨_, .nil rfl, first⟩
      | snoc => simp at is
    · rintro ⟨q, runs, rfl⟩
      generalize is : ([] : List _root_.Link.Calls.Ev) = all at runs
      cases runs with
      | nil first => subst first; exact .nil rfl
      | snoc => simp at is
  | append_singleton log e ih =>
    have before := ih fun e mem => none_ e (List.mem_append_left _ mem)
    constructor
    · intro runs
      generalize is : List.map LinkEvent.rule (log ++ [e]) = all at runs
      cases runs with
      | nil => simp at is
      | snoc runs step =>
        rw [List.map_append] at is
        obtain ⟨rfl, same⟩ := List.append_inj' is rfl
        cases same
        obtain ⟨q, ran, rfl⟩ := (before _).mp runs
        obtain ⟨_, state, took, rfl⟩ := step
        exact ⟨state, .snoc ran took, rfl⟩
    · rintro ⟨q, runs, rfl⟩
      generalize is : log ++ [e] = all at runs
      cases runs with
      | nil => simp at is
      | snoc runs step =>
        obtain ⟨rfl, same⟩ := List.append_inj' is rfl
        cases same
        rw [List.map_append]
        exact .snoc ((before _).mpr ⟨_, runs, rfl⟩) ⟨none_ e (by simp), q, step, rfl⟩

/-- The event is a setting the program asked for, and nothing Link may do by itself. -/
def LinkEvent.asked : LinkEvent → Bool
  | .address4 _ | .address6 .. | .broadcasts _ | .station _ | .neighbour .. => true
  | .rule _ | .dropped _ => false

/-- An event of Link's own rules; a setting has nothing to show of them. -/
def LinkEvent.own {A : Type} (read : _root_.Link.Calls.Ev → List A) : LinkEvent → List A
  | .rule e => read e
  | _ => []

/-- Link's rules, from a host with the settings `c` and nothing learned. -/
def linkForm (c : _root_.Link.Calls.Config) :
    Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up _root_.Link.Calls.Above _root_.Link.Calls.Down :=
  let own := _root_.Link.Calls.rfc c
  Rfc.ofSteps (· = LinkHost.first c) (LinkStep c) (fun q => _root_.Link.Calls.Done (q.settings c) q.state)
    (LinkEvent.own own.below) (LinkEvent.own own.above) (LinkEvent.own own.up) (LinkEvent.own own.down)
    (fun
      | .rule e => own.time e
      | .address6 t .. => some t
      | _ => none)
    (controlOnly := fun _ b => own.controlOnly [] b)
    (Defers := fun
      | .rule e => own.Defers e
      | _ => False)
    (Waits := fun
      | .rule d, .rule e => own.Waits d e
      | _, _ => False)

end

end StackAccept
