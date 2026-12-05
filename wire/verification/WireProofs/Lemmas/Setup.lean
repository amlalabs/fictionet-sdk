module

public import WireProofs.Lemmas.LookupBuild

@[expose] public section

/-! # Pure configuration definitions and invariants

Pure definitions (`mem`, `Config`, `Setup`, `specLink`, `routesOf`, `CInv`,
`SameMemory`, `empty`, `RouteRoom`, `ConfigNewPost`) for `network/src/setup.rs`.
Field-indexed frame lemmas live in `WireProofs.Inv.Config.Frame`; translated
function proofs live in `WireProofs.Effect.Setup.Config`.
-/

open Aeneas Aeneas.Std
open fictionet_core NetBasic NetLookupBuild
open fictionet_codec.machine

namespace NetSetup

/-- A packet: its bytes in a slice, read in place. -/
abbrev Bytes := Slice U8

/-- The rows of one link. -/
abbrev Rows := Slice (Option (fictionet_network.Due Bytes))

/-- The network's memory, every part a slice read and written in place. -/
def mem : fictionet_network.Memory Unit Bytes (Slice fictionet_network.setup.Link) (Slice Bool)
    (Slice (fictionet_core.addresses.Prefix × Usize)) (Slice NetLookup.Node) Rows
    (Slice (fictionet_network.Lane Rows)) (Slice Usize) (Slice (Option Usize))
    (Slice (Option U128)) where
  coreconvertAsRefSelf_PacketSliceU8Inst := asRef _
  coreconvertAsRefSelf_LinksSliceLinkInst := asRef _
  coreconvertAsMutSelf_LinksSliceLinkInst := asMut _
  coreconvertAsRefSelf_GatewaysSliceBoolInst := asRef _
  coreconvertAsMutSelf_GatewaysSliceBoolInst := asMut _
  coreconvertAsRefSelf_RoutesSlicePairPrefixUsizeInst := asRef _
  coreconvertAsMutSelf_RoutesSlicePairPrefixUsizeInst := asMut _
  coreconvertAsRefSelf_NodesSliceNodeInst := asRef _
  coreconvertAsMutSelf_NodesSliceNodeInst := asMut _
  coreconvertAsRefSelf_RowsSliceOptionDueInst := asRef _
  coreconvertAsMutSelf_RowsSliceOptionDueInst := asMut _
  coreconvertAsRefSelf_LanesSliceLaneInst := asRef _
  coreconvertAsMutSelf_LanesSliceLaneInst := asMut _
  coreconvertAsRefSelf_OrderSliceUsizeInst := asRef _
  coreconvertAsMutSelf_OrderSliceUsizeInst := asMut _
  coreconvertAsRefSelf_PlacesSliceOptionUsizeInst := asRef _
  coreconvertAsMutSelf_PlacesSliceOptionUsizeInst := asMut _
  coreconvertAsRefSelf_TimesSliceOptionU128Inst := asRef _
  coreconvertAsMutSelf_TimesSliceOptionU128Inst := asMut _

/-! Each part of `mem` is a slice's own view of itself. -/

@[simp] theorem mem_packet_ref : mem.coreconvertAsRefSelf_PacketSliceU8Inst = asRef _ := rfl
@[simp] theorem mem_links_ref : mem.coreconvertAsRefSelf_LinksSliceLinkInst = asRef _ := rfl
@[simp] theorem mem_links_mut : mem.coreconvertAsMutSelf_LinksSliceLinkInst = asMut _ := rfl
@[simp] theorem mem_gateways_ref : mem.coreconvertAsRefSelf_GatewaysSliceBoolInst = asRef _ := rfl
@[simp] theorem mem_gateways_mut : mem.coreconvertAsMutSelf_GatewaysSliceBoolInst = asMut _ := rfl
@[simp] theorem mem_routes_ref : mem.coreconvertAsRefSelf_RoutesSlicePairPrefixUsizeInst = asRef _ := rfl
@[simp] theorem mem_routes_mut : mem.coreconvertAsMutSelf_RoutesSlicePairPrefixUsizeInst = asMut _ := rfl
@[simp] theorem mem_nodes_ref : mem.coreconvertAsRefSelf_NodesSliceNodeInst = asRef _ := rfl
@[simp] theorem mem_nodes_mut : mem.coreconvertAsMutSelf_NodesSliceNodeInst = asMut _ := rfl
@[simp] theorem mem_rows_ref : mem.coreconvertAsRefSelf_RowsSliceOptionDueInst = asRef _ := rfl
@[simp] theorem mem_rows_mut : mem.coreconvertAsMutSelf_RowsSliceOptionDueInst = asMut _ := rfl
@[simp] theorem mem_lanes_ref : mem.coreconvertAsRefSelf_LanesSliceLaneInst = asRef _ := rfl
@[simp] theorem mem_lanes_mut : mem.coreconvertAsMutSelf_LanesSliceLaneInst = asMut _ := rfl
@[simp] theorem mem_order_ref : mem.coreconvertAsRefSelf_OrderSliceUsizeInst = asRef _ := rfl
@[simp] theorem mem_order_mut : mem.coreconvertAsMutSelf_OrderSliceUsizeInst = asMut _ := rfl
@[simp] theorem mem_places_ref : mem.coreconvertAsRefSelf_PlacesSliceOptionUsizeInst = asRef _ := rfl
@[simp] theorem mem_places_mut : mem.coreconvertAsMutSelf_PlacesSliceOptionUsizeInst = asMut _ := rfl
@[simp] theorem mem_times_ref : mem.coreconvertAsRefSelf_TimesSliceOptionU128Inst = asRef _ := rfl
@[simp] theorem mem_times_mut : mem.coreconvertAsMutSelf_TimesSliceOptionU128Inst = asMut _ := rfl

/-- A configuration over slices. -/
abbrev Config := fictionet_network.setup.Config Unit Bytes (Slice fictionet_network.setup.Link)
  (Slice Bool) (Slice (fictionet_core.addresses.Prefix × Usize)) (Slice NetLookup.Node) Rows
  (Slice (fictionet_network.Lane Rows)) (Slice Usize) (Slice (Option Usize)) (Slice (Option U128))

/-- The memory a configuration is made from, as slices. -/
abbrev Setup := fictionet_network.setup.Setup Unit Bytes (Slice fictionet_network.setup.Link)
  (Slice Bool) (Slice (fictionet_core.addresses.Prefix × Usize)) (Slice NetLookup.Node) Rows
  (Slice (fictionet_network.Lane Rows)) (Slice Usize) (Slice (Option Usize)) (Slice (Option U128))

/-- The translation's link as the spec's. -/
def specLink (l : fictionet_network.setup.Link) : NetworkSpec.Link := ⟨l.delay.val, l.holds.val⟩

/-- How many routes are of the family `six` names (IPv6 when true). -/
def routesOf (six : Bool) (rs : List NetworkSpec.Route) : Nat :=
  (rs.filter (fun r => Fam six r.network.address)).length

theorem routesOf_append (six : Bool) (rs : List NetworkSpec.Route) (r : NetworkSpec.Route) :
    routesOf six (rs ++ [r]) = routesOf six rs + if Fam six r.network.address then 1 else 0 := by
  unfold routesOf
  rw [List.filter_append, List.length_append]
  split <;> simp_all

/-- The translated configuration is the spec's. -/
structure CInv (cfg : Config) (c : NetworkSpec.Config) : Prop where
  ports : cfg.ports.val = c.links.length
  links_len : c.links.length ≤ cfg.links.val.length
  links : (cfg.links.val.take c.links.length).map specLink = c.links
  gw_len : c.links.length ≤ cfg.gateways.val.length
  gateways : ∀ p, p ∈ c.gateways ↔ p < c.links.length ∧ cfg.gateways.val[p]? = some true
  routing : Answers cfg.routing
  routes : (addedOf cfg.routing).map specRoute = c.routes
  v4 : cfg.routing.v4_len.val ≤ 1 + 32 * routesOf false c.routes
  v6 : cfg.routing.v6_len.val ≤ 1 + 128 * routesOf true c.routes

/-- Two configurations over memory of the same size. -/
structure SameMemory (a b : Config) : Prop where
  links : a.links.val.length = b.links.val.length
  gateways : a.gateways.val.length = b.gateways.val.length
  routes : a.routing.routes.val.length = b.routing.routes.val.length
  v4 : a.routing.v4.val.length = b.routing.v4.val.length
  v6 : a.routing.v6.val.length = b.routing.v6.val.length

theorem SameMemory.refl (a : Config) : SameMemory a a :=
  { links := rfl, gateways := rfl, routes := rfl, v4 := rfl, v6 := rfl }

theorem SameMemory.trans {a b c : Config} (h1 : SameMemory a b) (h2 : SameMemory b c) :
    SameMemory a c :=
  { links := h1.links.trans h2.links
    gateways := h1.gateways.trans h2.gateways
    routes := h1.routes.trans h2.routes
    v4 := h1.v4.trans h2.v4
    v6 := h1.v6.trans h2.v6 }

/-- The link at a port the configuration has. -/
theorem link_at {cfg : Config} {c : NetworkSpec.Config} (h : CInv cfg c) {p : Nat}
    (hp : p < c.links.length) :
    c.links[p]? = some (specLink (cfg.links.val[p]'(by have := h.links_len; omega))) := by
  rw [← h.links, List.getElem?_map, List.getElem?_take, iteT hp,
    List.getElem?_eq_getElem (by have := h.links_len; omega)]
  rfl

/-- The empty configuration. -/
def empty : NetworkSpec.Config := ⟨[], [], []⟩

/-- Room in the route memory for one more route of `p`'s family. -/
def RouteRoom (cfg : Config) (p : fictionet_core.addresses.Prefix) : Prop :=
  cfg.routing.added.val < cfg.routing.routes.val.length ∧
    (Fam false (NetHeader.specAddress p.address) →
      cfg.routing.v4_len.val + 32 ≤ cfg.routing.v4.val.length) ∧
    (Fam true (NetHeader.specAddress p.address) →
      cfg.routing.v6_len.val + 128 ≤ cfg.routing.v6.val.length)

/-- Postcondition of `Config::new` when it returns `some cfg`. -/
structure ConfigNewPost (memory : Setup) (cfg : Config) : Prop where
  inv : CInv cfg empty
  links_eq : cfg.links = memory.links
  gateways_eq : cfg.gateways = memory.gateways
  routes_eq : cfg.routing.routes = memory.routes
  v4_cap : cfg.routing.v4.val.length = memory.v4.val.length
  v6_cap : cfg.routing.v6.val.length = memory.v6.val.length

end NetSetup
