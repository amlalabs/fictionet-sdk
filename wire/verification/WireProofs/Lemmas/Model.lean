module

public import WireProofs.Lemmas.Setup
public import WireProofs.Lemmas.Heap
public import WireProofs.Lemmas.Ranked
public import WireProofs.Lemmas.Reach

@[expose] public section

/-! # The machine and the model

What ties a translated `fictionet_network.Network` over memory given as
slices to a state of the network spec between two calls (`Inv`). Every
theorem about a `Network` function is stated with it: a call on a machine
that stands for a model state leaves a machine that stands for the model's
next state.

The relation only reads the machine. A link's heap holds the model's rows for
that port, as many as the port holds; `firsts` holds each link's first due
time; the counters are the model's. The configuration is the one the setup
calls built (`CInv`), which is what the routes are proved against. The
memory is the configuration's: a lane per link, each with a row per packet
its link holds, and a row per link in each part of `firsts`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild
open fictionet_codec.machine
open NetHeap NetRanked

namespace NetModel

/-- A packet: its bytes in a slice. -/
abbrev Packet := NetSetup.Bytes

/-- A packet's bytes as the spec's. -/
def bytesOf (p : Packet) : NetworkSpec.Bytes := NetHeader.specBytes p.val

/-- A network over memory given as slices. -/
abbrev Net := fictionet_network.Network Unit Packet (Slice fictionet_network.setup.Link)
  (Slice Bool) (Slice (fictionet_core.addresses.Prefix × Usize)) (Slice NetLookup.Node) Rows
  (Slice (fictionet_network.Lane Rows)) (Slice Usize) (Slice (Option Usize)) (Slice (Option U128))

/-- A link's lane over its rows. -/
abbrev Lane := fictionet_network.Lane Rows

/-- The network's own memory, as slices. -/
abbrev Tables := fictionet_network.Tables Unit Packet (Slice fictionet_network.setup.Link)
  (Slice Bool) (Slice (fictionet_core.addresses.Prefix × Usize)) (Slice NetLookup.Node) Rows
  (Slice (fictionet_network.Lane Rows)) (Slice Usize) (Slice (Option Usize)) (Slice (Option U128))

/-- A moment of the world's clock as a number. -/
def tval (t : Time) : Nat := @UScalar.val UScalarTy.U64 t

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
def collect : core.ops.function.FnMut (List (fictionet_network.Dropped Packet))
    (fictionet_network.Dropped Packet) Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut notes d := ok ((), notes ++ [d])

def reasonOf : fictionet_network.Reason → NetworkSpec.DropReason
  | .Malformed => .malformed
  | .Unrouted => .unrouted
  | .Full => .full

def countsOf (c : fictionet_network.Counts) : NetworkSpec.Counts :=
  ⟨c.malformed.val, c.unrouted.val, c.full.val⟩

/-- A drop note as the spec shows it: bytes and reason. -/
def noteOf (d : fictionet_network.Dropped Packet) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (bytesOf d.packet, reasonOf d.reason)

/-- The spec's note, as shown. -/
def shown (d : NetworkSpec.DropNote) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (d.packet.bytes, d.reason)

/-- Earliest due first, first taken among equals: `Due::before`. -/
def dueLt (a b : fictionet_network.Due Packet) : Bool :=
  decide (a.deadline.val < b.deadline.val ∨
    (a.deadline.val = b.deadline.val ∧ a.ordinal.val < b.ordinal.val))

def deliveryOf (d : fictionet_network.Delivery Packet) : NetworkSpec.VisibleDelivery :=
  ⟨d.source.val, d.ordinal.val, bytesOf d.packet⟩

/-- A scheduled row: occurrence number, bytes, due time, source. -/
def dueRow (d : fictionet_network.Due Packet) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (d.ordinal.val, bytesOf d.packet, d.deadline.val, d.source.val)

def dueModel (h : NetworkSpec.Held) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (h.packet.ordinal, h.packet.bytes, h.due, h.packet.source)

/-- How many packets the link at port `t` holds, by configuration. -/
def roomOf (c : NetworkSpec.Config) (t : Nat) : Nat := ((c.links[t]?).map (·.holds)).getD 0

/-- A link's heap stands for the model's rows at port `t`, its count for the
port's occupancy, and `first` (the link's key in `firsts`) is the due time of
its first row. -/
structure LaneInv (s : NetworkSpec.State) (t : Nat) (l : Lane) (first : Option U128) : Prop where
  heap : Heap dueLt l.rows.val l.scheduled.val
  rows : ((contents l.rows.val l.scheduled.val).map dueRow).Perm ((dueOf s t).map dueModel)
  count : l.scheduled.val = NetworkSpec.occupancy s t
  first : first.map (·.val) = (get l.rows.val 0).map (fun d => d.deadline.val)

/-- The machine `m` stands for the model state `s` of configuration `c`. The
memory fields say the machine keeps exactly the memory the configuration
needs, which no call changes. -/
structure Inv (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State) : Prop where
  config : CInv m.config c
  lanes_len : m.lanes.val.length = c.links.length
  lane_len : ∀ t (ht : t < m.lanes.val.length), (m.lanes.val[t]).rows.val.length = roomOf c t
  firsts : RInv u128Lt m.firsts c.links.length
  now : tval m.now = s.now
  taken : m.taken.val = s.taken
  delivered : m.delivered.val = s.delivered
  drops : countsOf m.drops = s.drops
  held : m.held.val = s.held.length
  lanes : ∀ t (ht : t < m.lanes.val.length), LaneInv s t (m.lanes.val[t]) (keyOf m.firsts t)

/-- Postcondition of `Network::schedule`: one lane gains `row`, its key in
`firsts` becomes its first due time, and every other field is unchanged. -/
structure SchedulePost (m : Net) (target : Usize) (row : fictionet_network.Due Packet) (n : Nat)
    (ht : target.val < m.lanes.val.length) (m' : Net) (lane : Lane) : Prop where
  lanes_eq : m'.lanes.val = m.lanes.val.set target.val lane
  sched_eq : lane.scheduled.val = (m.lanes.val[target.val]).scheduled.val + 1
  rows_len : lane.rows.val.length = (m.lanes.val[target.val]).rows.val.length
  heap : Heap dueLt lane.rows.val lane.scheduled.val
  perm : (contents lane.rows.val lane.scheduled.val).Perm
    (contents (m.lanes.val[target.val]).rows.val (m.lanes.val[target.val]).scheduled.val ++ [row])
  firsts : RInv u128Lt m'.firsts n
  keys_eq : ∀ j, keyOf m'.firsts j =
    if j = target.val then (get lane.rows.val 0).map (fun d => d.deadline) else keyOf m.firsts j
  config_eq : m'.config = m.config
  at_eq : m'.«at» = m.«at»
  now_eq : m'.now = m.now
  held_eq : m'.held = m.held
  taken_eq : m'.taken = m.taken
  delivered_eq : m'.delivered = m.delivered
  drops_eq : m'.drops = m.drops

/-- The machine's fixed memory footprint, determined solely by `c`. -/
structure MemoryBound (c : NetworkSpec.Config) (m : Net) : Prop where
  lanes_len : m.lanes.val.length = c.links.length
  lane_len : ∀ t (ht : t < m.lanes.val.length), (m.lanes.val[t]).rows.val.length = roomOf c t
  firsts_order : m.firsts.order.val.length = c.links.length
  firsts_rows : m.firsts.rows.val.length = c.links.length
  firsts_times : m.firsts.times.val.length = c.links.length
  config_links : m.config.links.val.length = c.links.length
  config_gateways : m.config.gateways.val.length = c.links.length
  config_routes : m.config.routing.routes.val.length = c.routes.length
  config_v4 : m.config.routing.v4.val.length = 1 + 32 * routesOf false c.routes
  config_v6 : m.config.routing.v6.val.length = 1 + 128 * routesOf true c.routes

end NetModel
