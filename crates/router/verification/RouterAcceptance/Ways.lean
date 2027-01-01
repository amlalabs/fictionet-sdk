import RouterAcceptance.Packets

/-! # Where a packet may go

`View` is what a caller knows of a router: what it has set, and the packets that came in and have not left. `Way` is
the hop the addresses and routes in force give a packet; the router's rule is asked about it. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept

/-- How far a packet inside the router got. -/
inductive Stage where
  /-- It came in, or the router wrote it. -/
  | came
  /-- The rule let it in, and its hop can be looked up. -/
  | seen
  /-- The rule rejected it: its sender hears of it. -/
  | rejected
  /-- The hop `found` was looked up for the address `stop`, and the rule lets it go to `hop`. -/
  | goes (stop : Octets) (found hop : Hop)
  /-- It waits to leave by `hop`, and `gone` data octets of it left in fragments. When it is `asked`, it waits for a
  lookup of its next hop. -/
  | waits (stop : Octets) (found hop : Hop) (gone : Nat) (asked : Bool)

/-- A packet inside the router. -/
structure Kept where
  /-- The port it came in at, or the `Net`. For a message of the router's own, those of the packet it is about. -/
  source : Origin
  /-- The router wrote it. -/
  made : Bool
  /-- When it came in, or was written. -/
  time : Instant
  octets : Octets
  stage : Stage
  /-- What it was before the rule changed it allows no error about it. -/
  silent : Prop

/-- A lookup of the next hop `hop`, a port and an address, that packets wait for. -/
structure Lookup where
  hop : Nat × Octets
  /-- When it was last asked for, or else when the lookup began, in milliseconds. -/
  last : Nat
  /-- How many questions are left. -/
  left : Nat

structure View (R : Type) where
  ports : List (Option PortSet)
  routes : List RouteBy
  rule : R
  now : Instant
  /-- The frames that came in at each port and are not read yet. -/
  coming : Nat → List Octets
  held : List Kept
  /-- What the `Net` wrote and has not sent, and when it asked for the room. -/
  written : Option (Octets × Instant)
  /-- All frames read at each port since it was set. It never forgets one, so an old answer still counts. -/
  heard : List (Nat × Octets)
  /-- Those of them that the port's link has not answered. -/
  owed : List (Nat × Octets)
  /-- The lookups that each port's link has not ended. -/
  lookups : List Lookup
  /-- The questions that each port's link may still send to next hops that packets went to: an address for each. -/
  wanted : List (Nat × Octets)
  /-- The addresses each port's link asked for, with the times in milliseconds. -/
  asked : List (Nat × Octets × Nat)
  /-- The own addresses that each port's link has not tested. -/
  untested : List (Nat × Octets)
  /-- The own addresses whose Duplicate Address Detection probe went, with the time in milliseconds and optional
  six-octet nonce (RFC 7527 section 4.1). -/
  tested : List (Nat × Octets × Nat × Option Octets)
  /-- The own addresses found duplicate while under test. -/
  failed : List (Nat × Octets)
  /-- Whose packets the router wrote errors and Redirects about, with the times in milliseconds. -/
  told : List (Origin × Nat)
  /-- How many messages the router wrote about packets: the last one's Identification, if it was IPv4. -/
  numbered : Nat

/-- The milliseconds of a time. -/
def msOf (time : Instant) : Nat := (time.micros.val / 1000).toNat

variable {R : Type} (v : View R)

/-- The port of this number is in use, set so. -/
def View.At (p : Nat) (set : PortSet) : Prop := v.ports[p]? = some (some set)

/-- The addresses of the port `p`. -/
def View.own (p : Nat) : List Octets :=
  match v.ports[p]? with
  | some (some set) => set.addrs.map (octetsOf ·.address)
  | _ => []

/-- The time in milliseconds. -/
def View.ms : Nat := msOf v.now

/-- The own address `a` on port `p` is under Duplicate Address Detection: either its probe has not gone yet, or its
probe went less than a second ago (RFC 4862 section 5.4.2) and it has not failed. Used for conflict detection
(`Move.reads`), interface listening (`View.listens6`), and reporting no usable IPv6 source (`View.NoSource6`): an
address that has not been probed yet is not assigned either, and a conflict heard for it counts. -/
def View.underTest (p : Nat) (a : Octets) : Bool :=
  !v.failed.contains (p, a) &&
    if v.tested.any fun t => t.1 == p && t.2.1 == a then
      v.tested.any fun t => t.1 == p && t.2.1 == a && v.ms < t.2.2.1 + 1000
    else
      v.untested.contains (p, a)

/-- The own address `a` on port `p` has a recorded Duplicate Address Detection probe sent less than a second ago
(RFC 4862 section 5.4.2) and has not failed. Unlike `View.underTest`, this never counts an unprobed address. -/
def View.probed (p : Nat) (a : Octets) : Bool :=
  !v.failed.contains (p, a) &&
    v.tested.any fun t => t.1 == p && t.2.1 == a && v.ms < t.2.2.1 + 1000

/-- The port `p` has the address `a`, with a prefix of `n` bits. -/
def View.Has (p : Nat) (a : Octets) (n : Nat) : Prop :=
  ∃ set, v.At p set ∧ ∃ own ∈ set.addrs, octetsOf own.address = a ∧ own.length.val = n

/-- The address `a` is the router's for a packet from `source`, its own or the anycast address of a network of its: a
link-local one only on its own port. -/
def View.Mine (source : Origin) (a : Octets) : Prop :=
  ∃ p own n, v.Has p own n ∧ (a = own ∨ AnycastOf own n a) ∧
    (LinkLocal a → ∃ port, source = .Port port ∧ port.val = p)

/-- A network of `n` bits on the port `p` has the address `a`. -/
def View.Near (p : Nat) (a : Octets) (n : Nat) : Prop := ∃ own, v.Has p own n ∧ Covers own n a

/-- `a` is the broadcast address of a network on the port `p`. -/
def View.Broadcast (p : Nat) (a : Octets) : Prop := ∃ own n, v.Has p own n ∧ BroadcastOf own n a

def View.BroadcastAnywhere (a : Octets) : Prop := ∃ p, v.Broadcast p a

/-- Whether a route is in force at `now`: through the moment it expires. -/
def inForce (now : Instant) (r : RouteBy) : Bool :=
  match r.2.expires_at with
  | some ends => decide (now.micros.val ≤ ends.micros.val)
  | none => true

/-- The route `r` is in force and has the address `a`. -/
def View.Leads (r : RouteBy) (a : Octets) : Prop :=
  r ∈ v.routes ∧ inForce v.now r = true ∧ (∃ set, v.At r.1.val set) ∧
    Covers (octetsOf r.2.cidr.address) r.2.cidr.length.val a ∧ (octetsOf r.2.via_router).length = a.length

/-- It is the first in the program's order among the routes in force with the longest prefix (Longest Match,
RFC 1812 section 5.2.4.3). -/
def View.Longest (r : RouteBy) (a : Octets) : Prop :=
  v.Leads r a ∧ (∀ r', v.Leads r' a → r'.2.cidr.length.val ≤ r.2.cidr.length.val) ∧
    ∃ before after, v.routes = before ++ r :: after ∧
      ∀ r' ∈ before, v.Leads r' a → r'.2.cidr.length.val < r.2.cidr.length.val

/-- `a` is one address of another machine that is not only of one link. -/
def View.Far (source : Origin) (a : Octets) : Prop := ¬ LinkLocal a ∧ ¬ Group a ∧ ¬ v.Mine source a

/-- A hop to `a` out of the port `p`. -/
def Out (hop : Hop) (p : Nat) (a : Octets) : Prop := ∃ port ip, hop = .Port port ip ∧ port.val = p ∧ octetsOf ip = a

/-- The hop for a packet to `a` that came from `source`, or that the router wrote about one from there. -/
inductive View.Way (source : Origin) (made : Bool) (a : Octets) : Hop → Prop where
  /-- The router itself. -/
  | mine (own : v.Mine source a) : View.Way source made a .Host
  /-- A group or a broadcast on the packet's own link is for the router too. -/
  | group {port : Usize} (came : source = .Port port ∧ made = false) (many : Group a ∨ v.Broadcast port.val a) :
      View.Way source made a .Host
  /-- A link-local address of another machine is on the link that the packet came from, or the one a message is about.
  An IPv4 packet for one goes nowhere (RFC 3927 section 7). -/
  | back {port : Usize} {hop : Hop} (came : source = .Port port) (link : LinkLocal a) (other : ¬ v.Mine source a)
      (may : made = true ∨ a.length = 16) (out : Out hop port.val a) : View.Way source made a hop
  /-- A network of a port, unless a route has a longer prefix. -/
  | near {p n : Nat} {hop : Hop} (far : v.Far source a) (net : v.Near p a n)
      (longest : ∀ q m, v.Near q a m → m ≤ n) (over : ∀ r, v.Leads r a → r.2.cidr.length.val ≤ n)
      (one : ¬ v.BroadcastAnywhere a) (out : Out hop p a) : View.Way source made a hop
  /-- A route, unless a port's network has a prefix as long, by its next hop. -/
  | route {r : RouteBy} {hop : Hop} (far : v.Far source a) (best : v.Longest r a)
      (over : ∀ q m, v.Near q a m → m < r.2.cidr.length.val) (one : ¬ v.BroadcastAnywhere a)
      (out : Out hop r.1.val (octetsOf r.2.via_router)) : View.Way source made a hop
  /-- The same, by a next hop that is the router. -/
  | toItself {r : RouteBy} (far : v.Far source a) (best : v.Longest r a)
      (over : ∀ q m, v.Near q a m → m < r.2.cidr.length.val) (one : ¬ v.BroadcastAnywhere a)
      (own : v.Mine (.Port r.1) (octetsOf r.2.via_router)) : View.Way source made a .Host
  /-- A route for this broadcast address alone (RFC 1812 section 5.3.5.2). -/
  | broadcast {r : RouteBy} {hop : Hop} (many : v.BroadcastAnywhere a) (best : v.Longest r a)
      (alone : r.2.cidr.length.val = 32) (out : Out hop r.1.val a) : View.Way source made a hop
  /-- A route for groups, to a group that is not of one link (RFC 1812 section 5.2.1.2). -/
  | groupRoute {r : RouteBy} {hop : Hop} (many : Group a ∧ ¬ GroupOfLink a) (best : v.Longest r a)
      (groups : Group (octetsOf r.2.cidr.address)) (out : Out hop r.1.val a) : View.Way source made a hop

/-- The packet is on its way through the router: it came in at a port. -/
def Kept.Passes (k : Kept) : Prop := k.made = false ∧ k.source ≠ .Host

/-- Four octets of time: the clock's milliseconds, marked as no time of day (RFC 791 section 3.1). -/
def View.clock : Octets := Wire.beBytes 4 (0x80000000 + v.ms % 0x80000000)

/-- What the router writes into the options of `k`, a packet on its way: its own addresses, and the time. -/
def View.writer (k : Kept) : Writer :=
  ⟨v.Mine k.source, fun me => me.length = 4 ∧ ∃ p n, v.Has p me n, v.clock⟩

open Classical in
/-- Where `k` goes next: its destination, or where its source route leads a packet on its way. -/
def View.Next (k : Kept) (a : Octets) : Prop :=
  if k.Passes ∧ IsV4 k.octets then ∃ after, Options (some (v.writer k)) false (destination k.octets)
    (part k.octets 20 (headerLength k.octets - 20)) a after
  else a = destination k.octets

/-- `k` may pass on to `hop`: with a link-local address in it only when it is IPv6, and stays on its link (RFC 3927
section 7, RFC 4291 section 2.5.6). -/
def StaysOnLink (k : Kept) (hop : Hop) : Prop :=
  LinkLocal (source k.octets) ∨ LinkLocal (destination k.octets) →
    ¬ IsV4 k.octets ∧ ∃ port a, k.source = .Port port ∧ Out hop port.val a

open Classical in
/-- `out` is `k` as it waits for `hop`: a packet on its way to another machine has gone a hop, and every other one is
as it was. -/
def View.Leaves (k : Kept) (hop : Hop) (out : Octets) : Prop :=
  if k.Passes ∧ hop ≠ .Host then StaysOnLink k hop ∧ ∃ last, HopLess (v.writer k) k.octets last out
  else out = k.octets

end RouterAccept
