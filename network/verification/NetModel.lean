module

public import NetSetup
public import NetHeap
public import NetRankedOps
public import NetReach

@[expose] public section

/-! # The machine and the model

What ties a translated `fictionet_network.Network` to a state of the network spec between
two calls (`Inv`). Every theorem about a `Network` function is stated with
it: a call on a machine that stands for a model state leaves a machine that
stands for the model's next state.

The relation only reads the machine. A link's heap holds the model's rows
for that port that have a due time; a pair's rows hold, in the order taken,
the model's rows a window holds between its two ports; the two `Ranked`
heaps hold each link's first due time and each holding pair's next window
start or stop; the counters are the model's. The configuration is the one
the setup calls built (`CInv`), which is what the routes and windows are
proved against.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild NetLookupBuild
open NetHeap NetRanked

namespace NetModel

/-- A packet: a vector of bytes, as a Rust `Vec<u8>`. -/
abbrev Packet := alloc.vec.Vec U8

/-- A packet's bytes as the spec's. -/
def bytesOf (p : Packet) : NetworkSpec.Bytes := NetHeader.specBytes p.val

/-- A packet read as a slice: the same bytes. -/
def asRef : core.convert.AsRef Packet (Slice U8) where
  as_ref p := ok (Slice.from p.val p.property)

/-- A step's packets, handed over in order. -/
def listSource : Source (List Packet) Packet where
  next l := match l with
    | [] => ok (none, [])
    | x :: xs => ok (some x, xs)
  ready := Source.ready.default Packet
  skip := Source.skip.default Packet
  front l := ok l.head?
  discard l := ok l.tail
  octets := Source.octets.default Packet

/-- A step's drop notes, collected in order. -/
def collect : core.ops.function.FnMut (List (fictionet_network.Dropped Packet)) (fictionet_network.Dropped Packet) Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut notes d := ok ((), notes ++ [d])

def reasonOf : fictionet_network.Reason → NetworkSpec.DropReason
  | .Malformed => .malformed
  | .Unrouted => .unrouted
  | .Full => .full
  | .Condition => .condition

def countsOf (c : fictionet_network.Counts) : NetworkSpec.Counts :=
  ⟨c.malformed.val, c.unrouted.val, c.full.val, c.condition.val⟩

/-- A drop note as the spec shows it: bytes and reason. -/
def noteOf (d : fictionet_network.Dropped Packet) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (bytesOf d.packet, reasonOf d.reason)

/-- The spec's note, as shown. -/
def shown (d : NetworkSpec.DropNote) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (d.packet.bytes, d.reason)

/-! ## Orders of the heaps -/

/-- Earliest due first, first taken among equals: `Due::before`. -/
def dueLt (a b : fictionet_network.Due Packet) : Bool :=
  decide (a.deadline.val < b.deadline.val ∨ (a.deadline.val = b.deadline.val ∧ a.ordinal.val < b.ordinal.val))

/-- First taken first: `Head::before`. -/
def headLt (a b : fictionet_network.Head) : Bool := decide (a.ordinal.val < b.ordinal.val)

/-! ## Rows -/

def deliveryOf (d : fictionet_network.Delivery Packet) : NetworkSpec.VisibleDelivery :=
  ⟨d.source.val, d.ordinal.val, bytesOf d.packet⟩

/-- A scheduled row: occurrence number, bytes, due time. -/
def dueRow (d : fictionet_network.Due Packet) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (d.ordinal.val, bytesOf d.packet, d.deadline.val, d.source.val)

/-- A waiting row: occurrence number, bytes, the time due by the links. -/
def waitRow (w : fictionet_network.Waiting Packet) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (w.ordinal.val, bytesOf w.packet, w.base.val, w.source.val)


def dueModel (h : NetworkSpec.Held) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (h.packet.ordinal, h.packet.bytes, h.due.getD 0, h.packet.source)

def waitModel (h : NetworkSpec.Held) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (h.packet.ordinal, h.packet.bytes, h.baseDue, h.packet.source)

/-- A link's heap stands for the model's due rows at port `t`, its count
for the port's occupancy, and `first` (the link's key in `firsts`) is the
due time of its first row. -/
structure LaneInv (s : NetworkSpec.State) (t : Nat) (l : fictionet_network.Lane Packet) (first : Option U128) :
    Prop where
  heap : Heap dueLt l.rows.val l.scheduled.val
  rows : ((contents l.rows.val l.scheduled.val).map dueRow).Perm ((dueOf s t).map dueModel)
  held : l.held.val = NetworkSpec.occupancy s t
  first : first.map (·.val) = (get l.rows.val 0).map (fun d => d.deadline.val)

/-- A pair's rows stand for the model's rows held between its ports, in the
order taken, and `edge` (the pair's key in `edges`) is the next start or
stop of one of its windows while it holds any. -/
structure HoldInv (c : NetworkSpec.Config) (s : NetworkSpec.State) (k : fictionet_network.timeline.Key)
    (h : fictionet_network.Hold Packet) (edge : Option U128) : Prop where
  le : h.len.val ≤ h.rows.val.length
  next : h.next.val = 0
  rows : (h.rows.val.take h.len.val).map (Option.map waitRow) =
    (heldOf s k.from.val k.to.val).map (fun x => some (waitModel x))
  edge : edge.map (·.val) =
    if heldOf s k.from.val k.to.val = [] then none
    else nextBoundary (pairOf c.windows k.from.val k.to.val) s.now

/-- How many packets the link at port `t` holds, by configuration. -/
def roomOf (c : NetworkSpec.Config) (t : Nat) : Nat := ((c.links[t]?).map (·.holds)).getD 0

/-- The machine `m` stands for the model state `s` of configuration `c`.
The last three fields are the memory bound: the stores that grow (a link's
rows, a pair's rows, the pairs being dropped) never grow past what the
configuration fixes. The two `Ranked` heaps are bounded by `RInv`. -/
structure Inv (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State) : Prop where
  config : CInv m.config c
  room : ∀ l ∈ c.links, l.holds ≤ Usize.max
  lanes_len : m.lanes.val.length = c.links.length
  holds_len : m.holds.val.length = m.config.windows.pairs.val.length
  firsts : RInv u128Lt m.firsts c.links.length
  edges : RInv u128Lt m.edges m.config.windows.pairs.val.length
  now : tval m.now = s.now
  taken : m.taken.val = s.taken
  delivered : m.delivered.val = s.delivered
  drops : countsOf m.drops = s.drops
  held : m.held.val = s.held.length
  lanes : ∀ t (ht : t < m.lanes.val.length), LaneInv s t (m.lanes.val[t]) (keyOf m.firsts t)
  holds : ∀ k ∈ m.config.windows.keys.val, ∀ (hp : k.pair.val < m.holds.val.length),
    HoldInv c s k (m.holds.val[k.pair.val]) (keyOf m.edges k.pair.val)
  marked : Heap headLt m.drops_due.val 0 ∧ m.dropping.val = 0
  lane_cap : ∀ t (ht : t < m.lanes.val.length),
    (m.lanes.val[t]).rows.val.length ≤ roomOf c t
  hold_cap : ∀ k ∈ m.config.windows.keys.val, ∀ (hp : k.pair.val < m.holds.val.length),
    (m.holds.val[k.pair.val]).rows.val.length ≤ roomOf c k.to.val
  marked_cap : m.drops_due.val.length ≤ m.config.windows.pairs.val.length

end NetModel
