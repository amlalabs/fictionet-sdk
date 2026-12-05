module

public import WireProofs.Lemmas.LookupBuild

@[expose] public section

/-! # The configuration

Theorems about the Aeneas translation of `network/src/setup.rs`, one per
translated function, over memory given as slices (`mem`). `CInv cfg c` says
the translated configuration `cfg` is the spec's configuration `c`: its first
`ports` links are the same links in order, the same gateways as a set, and
route trees that answer for the same routes in order. Each call that builds a
configuration keeps it the spec's configuration with the item added, or
refuses and changes nothing, as `setup.rs` documents; it refuses only when
the memory has no row for the item. No call changes how much memory the
configuration has (`SameMemory`). Each call that reads one answers in the
spec's terms.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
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

theorem SameMemory.refl (a : Config) : SameMemory a a := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameMemory.trans {a b c : Config} (h1 : SameMemory a b) (h2 : SameMemory b c) :
    SameMemory a c :=
  ⟨h1.links.trans h2.links, h1.gateways.trans h2.gateways, h1.routes.trans h2.routes,
    h1.v4.trans h2.v4, h1.v6.trans h2.v6⟩

/-- The link at a port the configuration has. -/
theorem link_at {cfg : Config} {c : NetworkSpec.Config} (h : CInv cfg c) {p : Nat}
    (hp : p < c.links.length) :
    c.links[p]? = some (specLink (cfg.links.val[p]'(by have := h.links_len; omega))) := by
  rw [← h.links, List.getElem?_map, List.getElem?_take, iteT hp,
    List.getElem?_eq_getElem (by have := h.links_len; omega)]
  rfl

/-- The empty configuration. -/
def empty : NetworkSpec.Config := ⟨[], [], []⟩

/-- `new` refuses memory with no row for a route tree's root, and otherwise
makes the empty configuration over the memory it was given. -/
theorem new_spec (memory : Setup) :
    fictionet_network.setup.Config.new mem memory ⦃ r =>
      (r.isSome ↔ 0 < memory.v4.val.length ∧ 0 < memory.v6.val.length) ∧
      ∀ cfg, r = some cfg → CInv cfg empty ∧ cfg.links = memory.links ∧
        cfg.gateways = memory.gateways ∧ cfg.routing.routes = memory.routes ∧
        cfg.routing.v4.val.length = memory.v4.val.length ∧
        cfg.routing.v6.val.length = memory.v6.val.length ⦄ := by
  unfold fictionet_network.setup.Config.new
  simp only [mem]
  step with NetLookupBuild.new_spec memory.routes memory.v4 memory.v6 as ⟨o, hs, ho⟩
  cases o with
  | none =>
    rw [spec_ok]
    exact ⟨by simpa using hs, fun cfg e => by cases e⟩
  | some routing =>
    rw [spec_ok]
    refine ⟨by simpa using hs, fun cfg e => ?_⟩
    cases e
    obtain ⟨hr, hadded, hroutes, h4, h6, hl4, hl6⟩ := ho routing rfl
    refine ⟨⟨rfl, by simp [empty], by simp [empty], by simp [empty], fun p => by simp [empty],
      hr, by simp [hadded, empty], by simp [hl4, empty], by simp [hl6, empty]⟩,
      rfl, rfl, hroutes, h4, h6⟩

/-- `attach` adds a link at the next port, or refuses, changing nothing,
when the memory has no row for another port. -/
theorem attach_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (link : fictionet_network.setup.Link) :
    fictionet_network.setup.Config.attach mem cfg link ⦃ r =>
      SameMemory r.2 cfg ∧
      (r.1 = none → r.2 = cfg) ∧
      (∀ port, r.1 = some port → port.val = c.links.length ∧
        CInv r.2 { c with links := c.links ++ [specLink link] }) ∧
      (c.links.length < cfg.links.val.length → c.links.length < cfg.gateways.val.length →
        r.1.isSome) ⦄ := by
  unfold fictionet_network.setup.Config.attach
  simp only [mem, asMut_ok, bind_ok, uncurry_apply_pair]
  have hp := h.ports
  split
  · rename_i hfull
    rw [spec_ok]
    refine ⟨SameMemory.refl _, fun _ => rfl, fun _ e => by simp at e, fun hl _ => ?_⟩
    have : cfg.links.val.length ≤ cfg.ports.val := by scalar_tac
    omega
  · rename_i hlink
    split
    · rename_i hfull
      rw [spec_ok]
      refine ⟨SameMemory.refl _, fun _ => rfl, fun _ e => by simp at e, fun _ hg => ?_⟩
      have : cfg.gateways.val.length ≤ cfg.ports.val := by scalar_tac
      omega
    · rename_i hgate
      have hl : cfg.ports.val < cfg.links.val.length := by scalar_tac
      have hg : cfg.ports.val < cfg.gateways.val.length := by scalar_tac
      step as ⟨gw1, hgw1⟩
      step as ⟨links1, hlinks1⟩
      step as ⟨i2, hi2⟩
      subst hgw1 hlinks1
      refine ⟨⟨by simp, by simp, rfl, rfl, rfl⟩, fun e => by simp at e, fun port e => ?_,
        fun _ _ => rfl⟩
      simp only [Option.some.injEq] at e
      subst e
      refine ⟨hp, ⟨by simp [hi2, hp], by simp; omega, ?_, by simp; omega, fun q => ?_,
        h.routing, h.routes, h.v4, h.v6⟩⟩
      · simp only [Slice.set_val_eq, List.length_append, List.length_singleton]
        rw [List.take_add_one, List.take_set_of_le (by omega), List.map_append, h.links, ← hp,
          List.getElem?_set_self hl]
        simp
      · rw [h.gateways q]
        simp only [Slice.set_val_eq, List.length_append, List.length_singleton, List.getElem?_set]
        by_cases hq : q = c.links.length
        · subst hq; simp [hp]
        · have hne : cfg.ports.val ≠ q := by rw [hp]; exact Ne.symm hq
          simp only [hne, ↓reduceIte]
          constructor
          · rintro ⟨hq', hg'⟩; exact ⟨Nat.lt_succ_of_lt hq', hg'⟩
          · rintro ⟨hq', hg'⟩; exact ⟨Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq') hq, hg'⟩

/-- `attached` says whether a port has a link. -/
theorem attached_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.attached mem cfg port ⦃ b =>
      b = decide (port.val < c.links.length) ⦄ := by
  unfold fictionet_network.setup.Config.attached
  simp only [spec_ok, ← h.ports, decide_eq_decide]
  constructor <;> intro <;> scalar_tac

/-- Room in the route memory for one more route of `p`'s family. -/
def RouteRoom (cfg : Config) (p : fictionet_core.addresses.Prefix) : Prop :=
  cfg.routing.added.val < cfg.routing.routes.val.length ∧
    (Fam false (NetHeader.specAddress p.address) →
      cfg.routing.v4_len.val + 32 ≤ cfg.routing.v4.val.length) ∧
    (Fam true (NetHeader.specAddress p.address) →
      cfg.routing.v6_len.val + 128 ≤ cfg.routing.v6.val.length)

/-- `route` adds a route to an attached port, or refuses, changing nothing,
when the port has no link or the memory has no row for the route. -/
theorem route_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (p : fictionet_core.addresses.Prefix) (port : Usize)
    (hp : (specRoute (p, port)).network.Valid) :
    fictionet_network.setup.Config.route mem cfg p port ⦃ r =>
      SameMemory r.2 cfg ∧
      (r.1 = false → r.2 = cfg) ∧
      (r.1 = true → port.val < c.links.length ∧
        CInv r.2 { c with routes := c.routes ++ [specRoute (p, port)] }) ∧
      (port.val < c.links.length → RouteRoom cfg p → r.1 = true) ⦄ := by
  unfold fictionet_network.setup.Config.route
  step with attached_spec cfg c h port as ⟨b, hb⟩
  have hlen : (addedOf cfg.routing).length = c.routes.length := by
    rw [← h.routes, List.length_map]
  split
  · rename_i hbt
    have hlt : port.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    simp only [mem]
    step with add_spec cfg.routing h.routing p port hp as ⟨added, routing, hfalse, htrue, hroom⟩
    refine ⟨?_, fun e => ?_, fun e => ?_, fun _ room => hroom room.1 room.2.1 room.2.2⟩
    · cases added
      · rw [hfalse rfl]; exact SameMemory.refl _
      · obtain ⟨_, _, hr, h4, h6, _, _⟩ := htrue rfl
        exact ⟨rfl, rfl, hr, h4, h6⟩
    · subst e; rw [hfalse rfl]
    · subst e
      obtain ⟨hans, hadd, _, _, _, h4, h6⟩ := htrue rfl
      have hadded : (addedOf cfg.routing).length + 1 = (addedOf routing).length := by
        rw [hadd]; simp
      refine ⟨hlt, h.ports, h.links_len, h.links, h.gw_len, h.gateways, hans, ?_, ?_, ?_⟩
      · simp only; rw [hadd, List.map_append, h.routes]; rfl
      · rw [routesOf_append]; have := h.v4
        simp only [specRoute] at h4 ⊢
        by_cases hf : Fam false (NetHeader.specAddress p.address) = true <;> simp_all <;> omega
      · rw [routesOf_append]; have := h.v6
        simp only [specRoute] at h6 ⊢
        by_cases hf : Fam true (NetHeader.specAddress p.address) = true <;> simp_all <;> omega
  · rename_i hbf
    have hge : c.links.length ≤ port.val := by rw [hb] at hbf; simpa using hbf
    rw [spec_ok]
    exact ⟨SameMemory.refl _, fun _ => rfl, fun e => by simp at e, fun hlt => absurd hlt (by omega)⟩

/-- `mark_gateway` adds an attached port to the gateways, or refuses. -/
theorem mark_gateway_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.mark_gateway mem cfg port ⦃ r =>
      SameMemory r.2 cfg ∧
      (port.val < c.links.length → r.1 = true ∧
        CInv r.2 { c with gateways := c.gateways ++ [port.val] }) ∧
      (c.links.length ≤ port.val → r.1 = false ∧ r.2 = cfg) ⦄ := by
  unfold fictionet_network.setup.Config.mark_gateway
  step with attached_spec cfg c h port as ⟨b, hb⟩
  split
  · rename_i hbt
    have hlt : port.val < c.links.length := by rw [hb] at hbt; simpa using hbt
    have hglt : port.val < cfg.gateways.val.length := by have := h.gw_len; omega
    simp only [mem, asMut_ok, bind_ok, uncurry_apply_pair]
    step as ⟨g1, hg1⟩
    subst hg1
    refine ⟨⟨rfl, by simp, rfl, rfl, rfl⟩, fun _ => ?_, fun hge => absurd hlt (by omega)⟩
    refine ⟨h.ports, h.links_len, h.links, by simpa using h.gw_len, fun q => ?_, h.routing,
      h.routes, h.v4, h.v6⟩
    simp only [List.mem_append, List.mem_singleton, Slice.set_val_eq]
    rw [h.gateways q, List.getElem?_set]
    by_cases hq : q = port.val
    · subst hq; simp [hlt, hglt]
    · rw [iteF (Ne.symm hq)]
      constructor
      · rintro (hq' | hq')
        · exact hq'
        · exact absurd hq' hq
      · intro hq'; exact Or.inl hq'
  · rename_i hbf
    have hge : c.links.length ≤ port.val := by rw [hb] at hbf; simpa using hbf
    rw [spec_ok]
    exact ⟨SameMemory.refl _, fun hlt => absurd hlt (by omega), fun _ => ⟨rfl, rfl⟩⟩

/-- `link` reads the link at a port. -/
theorem link_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.link mem cfg port ⦃ l =>
      l.map specLink = c.links[port.val]? ⦄ := by
  unfold fictionet_network.setup.Config.link
  have hp := h.ports
  split
  · rename_i hge
    have hge' : c.links.length ≤ port.val := by scalar_tac
    simp only [spec_ok, Option.map_none]
    exact (List.getElem?_eq_none hge').symm
  · rename_i hlt
    have hlt' : port.val < c.links.length := by scalar_tac
    have hll := h.links_len
    simp only [mem, asRef_ok, bind_ok]
    step as ⟨l, hl⟩
    simp only [Option.map_some, link_at h hlt', hl]

/-- `is_gateway` says whether a port is a gateway. -/
theorem is_gateway_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) (port : Usize) :
    fictionet_network.setup.Config.is_gateway mem cfg port ⦃ b =>
      (b = true ↔ port.val ∈ c.gateways) ⦄ := by
  unfold fictionet_network.setup.Config.is_gateway
  rw [h.gateways]
  have hp := h.ports
  split
  · rename_i hge
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro hlt; exact absurd hlt (by scalar_tac)
  · rename_i hlt
    have hlt' : port.val < c.links.length := by scalar_tac
    have hgl : port.val < cfg.gateways.val.length := by have := h.gw_len; omega
    simp only [mem, asRef_ok, bind_ok]
    step as ⟨b, hb⟩
    rw [hb, List.getElem?_eq_getElem hgl]
    simp [hlt']

theorem ports_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c) :
    fictionet_network.setup.Config.impl.ports mem cfg ⦃ n => n.val = c.links.length ⦄ := by
  unfold fictionet_network.setup.Config.impl.ports
  simp [h.ports]

/-- `port_for` answers the spec's route. -/
theorem config_port_for_spec (cfg : Config) (c : NetworkSpec.Config) (h : CInv cfg c)
    (wanted : fictionet_core.addresses.Address) :
    fictionet_network.setup.Config.port_for mem cfg wanted ⦃ p =>
      p.map (·.val) = NetworkSpec.route c.routes (NetHeader.specAddress wanted) ⦄ := by
  unfold fictionet_network.setup.Config.port_for
  rw [← h.routes]
  exact port_for_route cfg.routing h.routing wanted

#print axioms new_spec
#print axioms attach_spec
#print axioms attached_spec
#print axioms route_spec
#print axioms mark_gateway_spec
#print axioms link_spec
#print axioms is_gateway_spec
#print axioms ports_spec
#print axioms config_port_for_spec

end NetSetup
