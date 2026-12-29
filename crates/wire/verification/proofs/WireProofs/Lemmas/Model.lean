module

public import WireProofs.Lemmas.Setup
public import WireProofs.Lemmas.Heap
public import WireProofs.Lemmas.Reach

@[expose] public section

/-! # The machine and the model

What ties a translated `fictionet_wire.Network` over memory given as
slices to a state of the network spec between two calls (`Inv`). Every
theorem about a `Network` function is stated with it: a call on a machine
that stands for a model state leaves a machine that stands for the model's
next state.

The relation only reads the machine. A link's heap holds the model's rows for
its port, as many as the port holds; its rank holds its first due time; the
counters are the model's. The links and routes stand for the configuration
(`CInv`), and what they were made with (`fixed`) is what no call changes.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetLookupBuild
open NetHeap NetRanked

namespace NetModel

/-- A packet: its bytes in a slice. -/
abbrev Packet := NetSetup.Bytes

/-- A packet's bytes as the spec's. -/
def bytesOf (p : Packet) : NetworkSpec.Bytes := NetHeader.specBytes p.val

/-- A network over memory given as slices. -/
abbrev Net := fictionet_wire.Network Unit Packet Rows (Slice Link) Routes (Slice NetLookup.Node)
  (Slice NetLookup.Node)

/-- A moment of the world's clock as a number. -/
def tval (t : Time) : Nat := @UScalar.val UScalarTy.U64 t

/-- A step's packets, handed over in order. -/
def listSource : core.iter.traits.iterator.Iterator (List Packet) Packet where
  next l := match l with
    | [] => ok (none, [])
    | x :: xs => ok (some x, xs)

/-- A step's drop notes, collected in order. -/
def collect : core.ops.function.FnMut (List (fictionet_wire.Dropped Packet))
    (fictionet_wire.Dropped Packet) Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut notes d := ok ((), notes ++ [d])

def reasonOf : fictionet_wire.Reason → NetworkSpec.DropReason
  | .Malformed => .malformed
  | .Unrouted => .unrouted
  | .Full => .full

def countsOf (c : fictionet_wire.Counts) : NetworkSpec.Counts :=
  ⟨c.malformed.val, c.unrouted.val, c.full.val⟩

/-- A drop note as the spec shows it: bytes and reason. -/
def noteOf (d : fictionet_wire.Dropped Packet) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (bytesOf d.packet, reasonOf d.reason)

/-- The spec's note, as shown. -/
def shown (d : NetworkSpec.DropNote) : NetworkSpec.Bytes × NetworkSpec.DropReason :=
  (d.packet.bytes, d.reason)

/-- Earliest due first, first taken among equals: `Due::before`. -/
def dueLt (a b : fictionet_wire.Due Packet) : Bool :=
  decide (a.deadline.val < b.deadline.val ∨
    (a.deadline.val = b.deadline.val ∧ a.ordinal.val < b.ordinal.val))

def deliveryOf (d : fictionet_wire.Delivery Packet) : NetworkSpec.VisibleDelivery :=
  ⟨d.source.val, d.ordinal.val, bytesOf d.packet⟩

/-- A scheduled row: occurrence number, bytes, due time, source. -/
def dueRow (d : fictionet_wire.Due Packet) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (d.ordinal.val, bytesOf d.packet, d.deadline.val, d.source.val)

def dueModel (h : NetworkSpec.Held) : Nat × NetworkSpec.Bytes × Nat × Nat :=
  (h.packet.ordinal, h.packet.bytes, h.due, h.packet.source)

/-- How many packets the link at port `t` holds, by configuration. -/
def roomOf (c : NetworkSpec.Config) (t : Nat) : Nat := ((c.links[t]?).map (·.holds)).getD 0

/-- What a machine was made with and no call changes: each link's delay,
gateway mark and room, and the routes with their lookup trees. -/
def fixed (m : Net) : List (U64 × Bool × Nat) × NetLookup.Routing :=
  (m.links.val.map fixedLink, m.routing)

/-- The machine is made with the configuration `c`: its links and routes stand
for it, its lookup answers for its routes, and each goes to a link. -/
structure CInv (m : Net) (c : NetworkSpec.Config) : Prop where
  stands : Stands m.links.val m.routing.routes.val c
  routing : Answers m.routing m.routing.routes.val
  ports : ∀ r ∈ c.routes, r.port < c.links.length

theorem CInv.of_fixed {m m' : Net} {c : NetworkSpec.Config} (h : CInv m c)
    (e : fixed m' = fixed m) : CInv m' c := by
  simp only [fixed, Prod.mk.injEq] at e
  exact { stands := e.2 ▸ h.stands.of_fixed e.1, routing := e.2 ▸ h.routing, ports := h.ports }

/-- The first due time of a link's rows. -/
def firstOf (l : Link) : Option U128 := (get l.rows.val 0).map (·.deadline)

/-- A link's heap stands for the model's rows at port `t`, and its count for
the port's occupancy. -/
structure LinkInv (s : NetworkSpec.State) (t : Nat) (l : Link) : Prop where
  heap : Heap dueLt l.rows.val l.scheduled.val
  rows : ((contents l.rows.val l.scheduled.val).map dueRow).Perm ((dueOf s t).map dueModel)
  count : l.scheduled.val = NetworkSpec.occupancy s t

/-- The machine `m` stands for the model state `s` of configuration `c`. -/
structure Inv (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State) : Prop where
  config : CInv m c
  ranking : RInv u128Lt (ranksOf m.links.val) m.ranked.val
  now : tval m.now = s.now
  taken : m.taken.val = s.taken
  delivered : m.delivered.val = s.delivered
  drops : countsOf m.drops = s.drops
  held : m.held.val = s.held.length
  links : ∀ t (ht : t < m.links.val.length), LinkInv s t m.links.val[t]
  firsts : ∀ t (ht : t < m.links.val.length), m.links.val[t].rank.time = firstOf m.links.val[t]

theorem Inv.links_len {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) : m.links.val.length = c.links.length := inv.config.stands.len

/-- A link has a row for each packet its configuration says it holds. -/
theorem Inv.link_len {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}
    (inv : Inv c m s) (t : Nat) (ht : t < m.links.val.length) :
    m.links.val[t].rows.val.length = roomOf c t := by
  simp [roomOf, ← inv.config.stands.links, ht, specLink]

/-- The machine's fixed memory footprint, determined solely by `c`. -/
structure MemoryBound (c : NetworkSpec.Config) (m : Net) : Prop where
  links_len : m.links.val.length = c.links.length
  link_len : ∀ t (ht : t < m.links.val.length), m.links.val[t].rows.val.length = roomOf c t
  routes_len : m.routing.routes.val.length = c.routes.length
  v4_len : m.routing.v4.val.length = 1 + 32 * routesOf false c.routes
  v6_len : m.routing.v6.val.length = 1 + 128 * routesOf true c.routes

/-- A machine made with the same values has the same footprint. -/
theorem MemoryBound.of_fixed {c : NetworkSpec.Config} {m m' : Net} (h : MemoryBound c m)
    (e : fixed m' = fixed m) : MemoryBound c m' := by
  simp only [fixed, Prod.mk.injEq] at e
  obtain ⟨links, routing⟩ := e
  have len : m'.links.val.length = m.links.val.length := by simpa using congrArg List.length links
  exact
    { links_len := len.trans h.links_len
      link_len := fun t ht => by
        have at_ := congrArg (·[t]?) links
        simp only [List.getElem?_map, List.getElem?_eq_getElem ht,
          List.getElem?_eq_getElem (len ▸ ht), Option.map_some, Option.some.injEq, fixedLink,
          Prod.mk.injEq] at at_
        exact at_.2.2.trans (h.link_len t (len ▸ ht))
      routes_len := routing ▸ h.routes_len
      v4_len := routing ▸ h.v4_len
      v6_len := routing ▸ h.v6_len }

end NetModel
