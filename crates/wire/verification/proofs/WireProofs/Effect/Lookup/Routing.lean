module

public import WireProofs.Effect.Lookup.Grow
import all FictionetWire.Groups.lookup_Routing_add
import all FictionetWire.Groups.lookup_Routing_add_all_loop_body
import all FictionetWire.Groups.lookup_Routing_impl_routes
import all FictionetWire.Groups.lookup_Routing_new
import all FictionetWire.Groups.lookup_root

@[expose] public section

/-! # Effect lemmas for `Routing`

`Routing::new` puts every route into the tree of its family, and
`Routing::port_for` answers the spec's route over them.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core fictionet_core.addresses NetLookup NetRouteFacts NetBasic

namespace NetLookupBuild

/-- `add` with room for a whole prefix grows the tree of the route's family. -/
theorem add_spec (r : NetLookup.Routing) (rs : List (Cidr × Usize)) (h : Answers r rs) (p : Cidr)
    (port : Usize) (hp : (specRoute (p, port)).network.Valid) (room : RouteRoom r p) :
    fictionet_wire.lookup.Routing.add (asRef _) (asRef _) (asMut _) (asRef _) (asMut _) r p port
      ⦃ res => res.1 = true ∧ RoutingAddPost r rs p port res.2 ⦄ := by
  unfold fictionet_wire.lookup.Routing.add
  simp only [asMut_ok, bind_ok, CidrFacts.address_eq, uncurry_apply_pair]
  have hvalid : ∀ e ∈ rs ++ [(p, port)], (specRoute e).network.Valid := by
    intro e he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact h.valid e he
    · subst he; exact hp
  obtain ⟨_, hplen⟩ := hp
  cases hpa : p.address with
  | V4 network =>
    simp only [specRoute, hpa, NetHeader.specAddress, NetworkSpec.Address.width] at hplen
    step with grow_spec false (rs.map specRoute) r.v4 r.v4_len p port (specRoute (p, port))
      (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
      (by rw [← alignedOf_spec]; simp [specRoute, hpa]) rfl rfl (by omega) h.v4_len h.v4
      as ⟨grown, nodes, hl, hg⟩
    cases grown with
    | none =>
      have := room.1 (by simp [hpa, NetHeader.specAddress, Fam])
      obtain ⟨_, hshort⟩ := hg
      omega
    | some len =>
      have hfresh := hg.fresh_le_bound
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      exact
        { answers :=
            { v4_len := hg.fresh_le_nodes
              v6_len := h.v6_len
              v4 := by rw [List.map_append]; exact hg.inv
              v6 := by
                rw [List.map_append]
                exact inv_other true _ _ _ h.v6 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
              valid := hvalid }
          routes_eq := rfl
          v4_cap := hl
          v6_cap := rfl
          v4_len_le := by simp [specRoute, hpa, NetHeader.specAddress, Fam]; omega
          v6_len_le := by simp }
  | V6 network =>
    simp only [specRoute, hpa, NetHeader.specAddress, NetworkSpec.Address.width] at hplen
    step with grow_spec true (rs.map specRoute) r.v6 r.v6_len p port (specRoute (p, port))
      (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
      (by rw [← alignedOf_spec]; simp [specRoute, hpa]) rfl rfl (by omega) h.v6_len h.v6
      as ⟨grown, nodes, hl, hg⟩
    cases grown with
    | none =>
      have := room.2 (by simp [hpa, NetHeader.specAddress, Fam])
      obtain ⟨_, hshort⟩ := hg
      omega
    | some len =>
      have hfresh := hg.fresh_le_bound
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      exact
        { answers :=
            { v6_len := hg.fresh_le_nodes
              v4_len := h.v4_len
              v6 := by rw [List.map_append]; exact hg.inv
              v4 := by
                rw [List.map_append]
                exact inv_other false _ _ _ h.v4 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
              valid := hvalid }
          routes_eq := rfl
          v6_cap := hl
          v4_cap := rfl
          v6_len_le := by simp [specRoute, hpa, NetHeader.specAddress, Fam]; omega
          v4_len_le := by simp }

/-- The routes before `route` are in the trees, which have grown by no more
than those routes need, over the memory they were given. -/
structure AddedTo (routes : Slice (Cidr × Usize)) (v4 v6 : Slice Node) (route : Nat)
    (r : NetLookup.Routing) : Prop where
  answers : Answers r (routes.val.take route)
  routes_eq : r.routes = routes
  v4_cap : r.v4.val.length = v4.val.length
  v6_cap : r.v6.val.length = v6.val.length
  v4_len : r.v4_len.val ≤ 1 + 32 * routesOf false ((routes.val.map specRoute).take route)
  v6_len : r.v6_len.val ≤ 1 + 128 * routesOf true ((routes.val.map specRoute).take route)

/-- What the trees of `routes` are made from: valid prefixes to ports there
are, and in each tree's memory a root and room for its family's routes. -/
structure Loadable (routes : Slice (Cidr × Usize)) (v4 v6 : Slice Node) (ports : Nat) : Prop where
  valid : ∀ e ∈ routes.val, (specRoute e).network.Valid ∧ e.2.val < ports
  v4 : 1 + 32 * routesOf false (routes.val.map specRoute) ≤ v4.val.length
  v6 : 1 + 128 * routesOf true (routes.val.map specRoute) ≤ v6.val.length

theorem add_all_loop_unfold (r : NetLookup.Routing) (ports route : Usize) :
    fictionet_wire.lookup.Routing.add_all_loop (asRef _) (asRef _) (asMut _) (asRef _) (asMut _)
      r ports route =
      Std.bind (fictionet_wire.lookup.Routing.add_all_loop.body (asRef _) (asRef _) (asMut _)
        (asRef _) (asMut _) ports r route) (fun x =>
        match x with
        | cont y => fictionet_wire.lookup.Routing.add_all_loop (asRef _) (asRef _) (asMut _)
            (asRef _) (asMut _) y.1 ports y.2
        | done y => ok y) := by
  unfold fictionet_wire.lookup.Routing.add_all_loop
  conv_lhs => rw [loop]
  congr 1
  funext x
  rcases x with ⟨a, b⟩ | y <;> rfl

theorem add_all_loop_spec {routes : Slice (Cidr × Usize)} {v4 v6 : Slice Node} {ports : Usize}
    (can : Loadable routes v4 v6 ports.val) :
    ∀ (n : Nat) (r : NetLookup.Routing) (route : Usize), routes.val.length - route.val = n →
      route.val ≤ routes.val.length → AddedTo routes v4 v6 route.val r →
      fictionet_wire.lookup.Routing.add_all_loop (asRef _) (asRef _) (asMut _) (asRef _) (asMut _)
        r ports route ⦃ res => res.1 = .Ok () ∧ AddedTo routes v4 v6 routes.val.length res.2 ⦄ := by
  intro n
  induction n with
  | zero =>
    intro r route hn hle h
    rw [add_all_loop_unfold]
    simp only [fictionet_wire.lookup.Routing.add_all_loop.body,
      fictionet_wire.lookup.Routing.impl.routes, asRef_ok, bind_ok, h.routes_eq]
    rw [iteF (by scalar_tac)]
    simp only [bind_ok, spec_ok, true_and]
    rwa [show route.val = routes.val.length by omega] at h
  | succ n ih =>
    intro r route hn hle h
    have hlt : route.val < routes.val.length := by omega
    rw [add_all_loop_unfold]
    simp only [fictionet_wire.lookup.Routing.add_all_loop.body,
      fictionet_wire.lookup.Routing.impl.routes, asRef_ok, bind_ok, h.routes_eq]
    rw [iteT (by scalar_tac)]
    step as ⟨e, he⟩
    obtain ⟨hvalid, hport⟩ := can.valid e (by rw [he]; exact List.getElem_mem hlt)
    obtain ⟨p, port⟩ := e
    have hnext := fun six => routesOf_take_succ six routes.val route.val hlt
    rw [← he] at hnext
    have h4 := routesOf_take false (routes.val.map specRoute) (route.val + 1)
    have h6 := routesOf_take true (routes.val.map specRoute) (route.val + 1)
    rw [hnext] at h4 h6
    have room : RouteRoom r p := by
      have := h.v4_len
      have := h.v6_len
      have := h.v4_cap
      have := h.v6_cap
      have := can.v4
      have := can.v6
      constructor <;> intro f
      · rw [iteT (show Fam false (specRoute (p, port)).network.address = true from f)] at h4
        omega
      · rw [iteT (show Fam true (specRoute (p, port)).network.address = true from f)] at h6
        omega
    simp only [uncurry_apply_pair] at hport ⊢
    rw [iteF (by scalar_tac)]
    step with add_spec r _ h.answers p port hvalid room as ⟨added, hb, ha⟩
    obtain ⟨b, r'⟩ := added
    dsimp only at hb ha
    subst hb
    simp only [uncurry_apply_pair, ↓reduceIte]
    step as ⟨route1, hroute1⟩
    refine ih r' route1 (by omega) (by omega)
      { answers := by
          have := ha.answers
          rwa [he, ← List.take_succ_eq_append_getElem hlt, ← hroute1] at this
        routes_eq := ha.routes_eq.trans h.routes_eq
        v4_cap := ha.v4_cap.trans h.v4_cap
        v6_cap := ha.v6_cap.trans h.v6_cap
        v4_len := ?_
        v6_len := ?_ }
    · have := ha.v4_len_le
      have := h.v4_len
      rw [hroute1, hnext]
      omega
    · have := ha.v6_len_le
      have := h.v6_len
      rw [hroute1, hnext]
      omega

/-- `root` writes a tree of one leaf over memory with a row for it. -/
theorem root_spec (nodes : Slice Node) (h : 0 < nodes.val.length) :
    fictionet_wire.lookup.root nodes ⦃ r =>
      r.1 = true ∧ r.2.val.length = nodes.val.length ∧ tree r.2.val 1 = [.LEAF] ⦄ := by
  unfold fictionet_wire.lookup.root
  simp only [core.slice.Slice.is_empty, Slice.length, bind_ok]
  rw [iteF (by simpa using List.ne_nil_of_length_pos h)]
  step as ⟨nodes1, h1⟩
  subst h1
  exact ⟨by simp, by simpa [Slice.set_val_eq] using tree_leaf nodes.val h⟩

/-- `Routing::new` over enough memory answers for every route. -/
theorem new_spec (routes : Slice (Cidr × Usize)) (v4 v6 : Slice Node) (ports : Usize)
    (can : Loadable routes v4 v6 ports.val) :
    fictionet_wire.lookup.Routing.new (asRef _) (asRef _) (asMut _) (asRef _) (asMut _)
      routes v4 v6 ports ⦃ res => ∃ r, res = .Ok r ∧ RoutingPost routes v4 v6 r ⦄ := by
  unfold fictionet_wire.lookup.Routing.new
  have h4 := can.v4
  have h6 := can.v6
  simp only [asMut_ok, bind_ok, uncurry_apply_pair]
  step with root_spec v4 (by omega) as ⟨b, n4, hb, l4, t4⟩
  subst hb
  simp only [↓reduceIte]
  step with root_spec v6 (by omega) as ⟨b, n6, hb, l6, t6⟩
  subst hb
  simp only [↓reduceIte]
  apply WP.spec_bind (add_all_loop_spec can _ _ 0#usize rfl (by simp)
    { answers :=
        { v4_len := by simp; omega
          v6_len := by simp; omega
          v4 := by simpa [t4] using inv_leaf false
          v6 := by simpa [t6] using inv_leaf true
          valid := by simp }
      routes_eq := rfl
      v4_cap := l4
      v6_cap := l6
      v4_len := by simp
      v6_len := by simp })
  rintro ⟨res, r⟩ ⟨hres, hr⟩
  dsimp only at hres hr
  subst hres
  refine (spec_ok _).2 ⟨r, rfl, ?_⟩
  exact
    { answers := by simpa using hr.answers
      routes_eq := hr.routes_eq
      v4_cap := hr.v4_cap
      v6_cap := hr.v6_cap }

/-- The lookup answers the spec's route over the routes it answers for, in order. -/
theorem port_for_route {r : NetLookup.Routing} {rs : List (Cidr × Usize)} (h : Answers r rs)
    (wanted : Address) :
    fictionet_wire.lookup.Routing.port_for (asRef _) (asRef _) (asMut _) (asRef _) (asMut _) r wanted ⦃ p =>
      p.map (·.val) = NetworkSpec.route (rs.map specRoute) (NetHeader.specAddress wanted) ⦄ := by
  have hT4 := tree_length h.v4_len
  have hT6 := tree_length h.v6_len
  have hw4 : WellFormed (tree r.v4.val r.v4_len.val) r.v4_len.val := by have := h.v4.wf; rwa [hT4] at this
  have hw6 : WellFormed (tree r.v6.val r.v6_len.val) r.v6_len.val := by have := h.v6.wf; rwa [hT6] at this
  apply WP.spec_mono (port_for_spec r wanted (wf_of_tree hw4) (wf_of_tree hw6))
  intro p hp
  have hR : ∀ q ∈ rs.map specRoute, q.network.Valid := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    exact h.valid e he
  cases wanted with
  | V4 v =>
    have ha : (NetHeader.specAddress (.V4 v)).Valid := by
      simp only [NetHeader.specAddress, NetworkSpec.Address.Valid, NetworkSpec.Address.value,
        NetworkSpec.Address.width]
      have := (core.num.U32.from_be_bytes v).hBounds; simp_all
    rw [hp, ← deepest_route]
    simp only [treeOf, widthOf]
    rw [best_tree hw4, ← alignedOf_spec]
    exact best_deepest false _ _ h.v4 (NetHeader.specAddress (.V4 v))
      (firstAt_spec false _ _ ha rfl hR) 32
  | V6 v =>
    have ha : (NetHeader.specAddress (.V6 v)).Valid := by
      simp only [NetHeader.specAddress, NetworkSpec.Address.Valid, NetworkSpec.Address.value,
        NetworkSpec.Address.width]
      have := (core.num.U128.from_be_bytes v).hBounds; simp_all
    rw [hp, ← deepest_route]
    simp only [treeOf, widthOf]
    rw [best_tree hw6, ← alignedOf_spec]
    exact best_deepest true _ _ h.v6 (NetHeader.specAddress (.V6 v))
      (firstAt_spec true _ _ ha rfl hR) 128

end NetLookupBuild
