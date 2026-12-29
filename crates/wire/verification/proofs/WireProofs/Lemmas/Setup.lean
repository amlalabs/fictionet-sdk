module

public import WireProofs.Lemmas.Links
public import WireProofs.Lemmas.LookupBuild

@[expose] public section

/-! # The network's memory, links and routes

The memory the theorems are stated over (`mem`, every part a slice), and when
links and routes in it stand for a configuration of the spec (`Stands`).
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetLookupBuild

namespace NetSetup

/-- A packet: its bytes in a slice, read in place. -/
abbrev Bytes := Slice U8

/-- The rows of one link. -/
abbrev Rows := Slice (Option (fictionet_wire.Due Bytes))

/-- A link over its rows. -/
abbrev Link := fictionet_wire.setup.Link Rows

/-- The routes, in order. -/
abbrev Routes := Slice (fictionet_core.addresses.Cidr × Usize)

/-- The network's memory, every part a slice read and written in place. -/
def mem : fictionet_wire.Memory Unit Bytes Rows (Slice Link) Routes (Slice NetLookup.Node)
    (Slice NetLookup.Node) where
  coreconvertAsRefSelf_PacketSliceU8Inst := asRef _
  coreconvertAsRefSelf_RowsSliceOptionDueInst := asRef _
  coreconvertAsMutSelf_RowsSliceOptionDueInst := asMut _
  coreconvertAsRefSelf_LinksSliceLinkInst := asRef _
  coreconvertAsMutSelf_LinksSliceLinkInst := asMut _
  coreconvertAsRefSelf_RoutesSlicePairCidrUsizeInst := asRef _
  coreconvertAsRefSelf_V4NodesSliceNodeInst := asRef _
  coreconvertAsMutSelf_V4NodesSliceNodeInst := asMut _
  coreconvertAsRefSelf_V6NodesSliceNodeInst := asRef _
  coreconvertAsMutSelf_V6NodesSliceNodeInst := asMut _

/-! Each part of `mem` is a slice's own view of itself. -/

@[simp] theorem mem_packet_ref : mem.coreconvertAsRefSelf_PacketSliceU8Inst = asRef _ := rfl
@[simp] theorem mem_rows_ref : mem.coreconvertAsRefSelf_RowsSliceOptionDueInst = asRef _ := rfl
@[simp] theorem mem_rows_mut : mem.coreconvertAsMutSelf_RowsSliceOptionDueInst = asMut _ := rfl
@[simp] theorem mem_links_ref : mem.coreconvertAsRefSelf_LinksSliceLinkInst = asRef _ := rfl
@[simp] theorem mem_links_mut : mem.coreconvertAsMutSelf_LinksSliceLinkInst = asMut _ := rfl
@[simp] theorem mem_routes_ref : mem.coreconvertAsRefSelf_RoutesSlicePairCidrUsizeInst = asRef _ := rfl
@[simp] theorem mem_v4_ref : mem.coreconvertAsRefSelf_V4NodesSliceNodeInst = asRef _ := rfl
@[simp] theorem mem_v4_mut : mem.coreconvertAsMutSelf_V4NodesSliceNodeInst = asMut _ := rfl
@[simp] theorem mem_v6_ref : mem.coreconvertAsRefSelf_V6NodesSliceNodeInst = asRef _ := rfl
@[simp] theorem mem_v6_mut : mem.coreconvertAsMutSelf_V6NodesSliceNodeInst = asMut _ := rfl

/-- What a network is made from, as slices. -/
abbrev Setup := fictionet_wire.setup.Setup Unit Bytes Rows (Slice Link) Routes
  (Slice NetLookup.Node) (Slice NetLookup.Node)

/-- The translation's link as the spec's: it holds a packet in each row. -/
def specLink (l : Link) : NetworkSpec.Link := ⟨l.delay.val, l.rows.val.length⟩

/-- What a link is made with, and no call changes: its delay, whether it is a
gateway, and how many rows it has. -/
def fixedLink (l : Link) : U64 × Bool × Nat := (l.delay, l.gateway, l.rows.val.length)

/-- Links and routes stand for the spec's configuration: port by port and in
order, with its gateways. -/
structure Stands (links : List Link) (routes : List (fictionet_core.addresses.Cidr × Usize))
    (c : NetworkSpec.Config) : Prop where
  gateways : ∀ p, p ∈ c.gateways ↔ links[p]?.map (·.gateway) = some true
  links : links.map specLink = c.links
  routes : routes.map specRoute = c.routes

theorem Stands.len {links : List Link} {routes : List (fictionet_core.addresses.Cidr × Usize)}
    {c : NetworkSpec.Config} (h : Stands links routes c) : links.length = c.links.length := by
  rw [← h.links, List.length_map]

/-- Links made with the same values stand for the same configuration. -/
theorem Stands.of_fixed {links links' : List Link}
    {routes : List (fictionet_core.addresses.Cidr × Usize)} {c : NetworkSpec.Config}
    (h : Stands links routes c) (e : links'.map fixedLink = links.map fixedLink) :
    Stands links' routes c := by
  have spec : ∀ ls : List Link, ls.map specLink =
      (ls.map fixedLink).map fun f => (⟨f.1.val, f.2.2⟩ : NetworkSpec.Link) := fun ls => by
    rw [List.map_map]; rfl
  have gate : ∀ (ls : List Link) (p : Nat), ls[p]?.map (·.gateway) =
      (ls.map fixedLink)[p]?.map (·.2.1) := fun ls p => by
    rw [List.getElem?_map, Option.map_map]; rfl
  exact
    { links := by rw [spec, e, ← spec]; exact h.links
      routes := h.routes
      gateways := fun p => by rw [gate, e, ← gate]; exact h.gateways p }

end NetSetup
