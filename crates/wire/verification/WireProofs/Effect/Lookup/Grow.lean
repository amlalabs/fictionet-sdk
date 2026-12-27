module

public import WireProofs.Lemmas.LookupBuild
public import WireProofs.Effect.Core.Address
import all FictionetNetwork.Groups.lookup_Routing_add
import all FictionetNetwork.Groups.lookup_Routing_new
import all FictionetNetwork.Groups.lookup_grow_loop_body
import all FictionetNetwork.Groups.lookup_missing_loop_body

@[expose] public section

/-! # Effect lemmas for building route trees

Effect lemmas for `missing`, `grow_loop`, `grow`, `Routing::new`, `Routing::add`,
and `port_for_route` in `network/src/lookup.rs`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetLookup NetRouteFacts NetBasic

namespace NetLookupBuild

theorem missing_loop_unfold (nodes : Slice Node) (aligned : U128) (length : U8) (node : Usize)
    (at' : U32) :
    fictionet_network.lookup.missing_loop nodes aligned length node at' =
      Std.bind (fictionet_network.lookup.missing_loop.body nodes aligned length node at') (fun r =>
        match r with
        | cont x => fictionet_network.lookup.missing_loop nodes aligned length x.1 x.2
        | done x => ok x) := by
  unfold fictionet_network.lookup.missing_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b⟩ | x <;> rfl

theorem missing_loop_spec (nodes : Slice Node) (len : Nat) (hw : WellFormed (tree nodes.val len) len)
    (aligned : U128) (length : U8) (hlen : length.val ≤ 128) :
    ∀ (k : Nat) (node : Usize) (at' : U32), length.val - at'.val = k → at'.val ≤ length.val →
      walk (tree nodes.val len) aligned.val at'.val = some node.val →
      fictionet_network.lookup.missing_loop nodes aligned length node at' ⦃ r =>
        r.val = need (tree nodes.val len) aligned.val length.val at'.val ⦄ := by
  intro k
  induction k with
  | zero =>
    intro node at' hk hle hwalk
    rw [missing_loop_unfold]
    simp only [fictionet_network.lookup.missing_loop.body, lift, from_u8, bind_ok]
    have hc : ¬ at' < UScalar.cast UScalarTy.U32 length := by
      intro h; have := cast_u8_u32 length; scalar_tac
    simp only [hc, ↓reduceIte, bind_ok, spec_ok]
    rw [need, iteF (by omega)]
    rfl
  | succ k ih =>
    intro node at' hk hle hwalk
    rw [missing_loop_unfold]
    simp only [fictionet_network.lookup.missing_loop.body, lift, from_u8, bind_ok]
    have hc : at' < UScalar.cast UScalarTy.U32 length := by
      have := cast_u8_u32 length; scalar_tac
    simp only [hc, ↓reduceIte]
    have hnode := walk_lt aligned.val hw _ _ hwalk
    have hnode' : node.val < nodes.val.length := Nat.lt_of_lt_of_le hnode (wf_of_tree hw).2.1
    step with bit_spec aligned at' (by omega) as ⟨side, hside, hside2⟩
    step as ⟨n, hn⟩
    step as ⟨c, hcv⟩
    have hchild : c.val = child (tree nodes.val len) node.val (bitOf aligned.val at'.val) := by
      rw [child_tree hnode]
      simp [child, List.getElem?_eq_getElem hnode', ← hn, hcv, ← hside,
        List.getElem?_eq_getElem (show side.val < n.next.val.length by simp; omega)]
    have hstep : walk (tree nodes.val len) aligned.val (at'.val + 1) =
        if c.val = 0 then none else some c.val := by
      simp [walk, hwalk, hchild]
    by_cases h0 : c = 0#usize
    · have hz : c.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte]
      step as ⟨d, hd⟩
      rw [need, iteT (by omega), iteT (by rw [hstep, iteT hz]), UScalar.cast_val_eq, hd, cast_u8_u32]
      apply Nat.mod_eq_of_lt
      have : length.val - at'.val ≤ 128 := by omega
      have := System.Platform.numBits_eq
      rcases this with h | h <;> simp [UScalarTy.numBits, h] <;> omega
    · have hz : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [h0, ↓reduceIte]
      step as ⟨at1, hat1⟩
      have hneed : need (tree nodes.val len) aligned.val length.val at'.val =
          need (tree nodes.val len) aligned.val length.val at1.val := by
        rw [need, iteT (by omega), iteF (by rw [hstep, iteF hz]; simp), hat1]
      rw [hneed]
      exact ih c at1 (by rw [hat1]; omega) (by rw [hat1]; omega) (by rw [hat1, hstep, iteF hz])

/-- `missing` is what the path of the prefix lacks in the tree. -/
theorem missing_spec (nodes : Slice Node) (len : Nat) (hw : WellFormed (tree nodes.val len) len)
    (aligned : U128) (length : U8) (hlen : length.val ≤ 128) :
    fictionet_network.lookup.missing nodes aligned length ⦃ r =>
      r.val = need (tree nodes.val len) aligned.val length.val 0 ⦄ :=
  missing_loop_spec nodes len hw aligned length hlen _ 0#usize 0#u32 rfl (by simp) (by simp [walk])

theorem grow_loop_unfold (nodes : Slice Node) (aligned : U128) (length : U8) (node : Usize)
    (at' : U32) (fresh : Usize) :
    fictionet_network.lookup.grow_loop nodes aligned length node at' fresh =
      Std.bind (fictionet_network.lookup.grow_loop.body aligned length nodes node at' fresh) (fun r =>
        match r with
        | cont x => fictionet_network.lookup.grow_loop x.1 aligned length x.2.1 x.2.2.1 x.2.2.2
        | done x => ok x) := by
  unfold fictionet_network.lookup.grow_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b, c, d⟩ | x <;> rfl

/-- The loop of `grow`: the tree, the first `fresh` nodes, gains the path of
the prefix, a fresh node for each depth the path lacks. -/
theorem grow_loop_spec (six : Bool) (R : List Route) (aligned : U128) (length : U8)
    (hlen : length.val ≤ 128) :
    ∀ (k : Nat) (nodes : Slice Node) (node : Usize) (at' : U32) (fresh : Usize),
      length.val - at'.val = k → at'.val ≤ length.val → fresh.val ≤ nodes.val.length →
      Inv six R (tree nodes.val fresh.val) →
      walk (tree nodes.val fresh.val) aligned.val at'.val = some node.val →
      fresh.val + need (tree nodes.val fresh.val) aligned.val length.val at'.val ≤ nodes.val.length →
      fictionet_network.lookup.grow_loop nodes aligned length node at' fresh ⦃ r =>
        GrowLoopPost six R nodes aligned length at' fresh r.1 r.2.1 r.2.2 ⦄ := by
  intro k
  induction k with
  | zero =>
    intro nodes node at' fresh hk hle hfr inv hwalk hroom
    have he : at'.val = length.val := by omega
    rw [grow_loop_unfold]
    simp only [fictionet_network.lookup.grow_loop.body, lift, from_u8, bind_ok]
    have hc : ¬ at' < UScalar.cast UScalarTy.U32 length := by
      intro h; have := cast_u8_u32 length; scalar_tac
    simp only [hc, ↓reduceIte, bind_ok, spec_ok]
    exact
      { nodes_len := rfl
        fresh_le_nodes := hfr
        fresh_ge := Nat.le_refl _
        fresh_le_bound := by omega
        inv := inv
        walk_eq := by rw [← he]; exact hwalk }
  | succ k ih =>
    intro nodes node at' fresh hk hle hfr inv hwalk hroom
    rw [grow_loop_unfold]
    simp only [fictionet_network.lookup.grow_loop.body, lift, from_u8, bind_ok]
    have hc : at' < UScalar.cast UScalarTy.U32 length := by
      have := cast_u8_u32 length; scalar_tac
    simp only [hc, ↓reduceIte]
    have hT := tree_length hfr
    have hw : WellFormed (tree nodes.val fresh.val) fresh.val := by have := inv.wf; rwa [hT] at this
    have hnode := walk_lt aligned.val hw _ _ hwalk
    have hnode' : node.val < nodes.val.length := by omega
    step with bit_spec aligned at' (by omega) as ⟨side, hside, hside2⟩
    step as ⟨n, hn⟩
    step as ⟨c, hcv⟩
    have hchild : c.val = child (tree nodes.val fresh.val) node.val (bitOf aligned.val at'.val) := by
      rw [child_tree hnode]
      simp [child, List.getElem?_eq_getElem hnode', ← hn, hcv, ← hside,
        List.getElem?_eq_getElem (show side.val < n.next.val.length by simp; omega)]
    have hstep : walk (tree nodes.val fresh.val) aligned.val (at'.val + 1) =
        if c.val = 0 then none else some c.val := by
      simp [walk, hwalk, hchild]
    by_cases h0 : c = 0#usize
    · have hz : c.val = 0 := by rw [h0]; rfl
      simp only [h0, ↓reduceIte]
      have hneed : need (tree nodes.val fresh.val) aligned.val length.val at'.val =
          length.val - at'.val := by
        rw [need, iteT (by omega), iteT (by rw [hstep, iteT hz])]
      have hfl : fresh.val < nodes.val.length := by omega
      step as ⟨nodes1, hnodes1⟩
      step as ⟨nb, hn1, hback⟩
      obtain ⟨n1, back⟩ := nb
      simp only [uncurry_apply_pair] at hn1 hback ⊢
      have hn1v : n1 = n := by
        subst hnodes1
        simp [hn1, hn, Slice.set_val_eq, show fresh.val ≠ node.val by omega]
      subst hn1v
      step as ⟨a, ha⟩
      step as ⟨fresh1, hfresh1⟩
      step as ⟨at1, hat1⟩
      have hset : (back { n1 with next := a }).val =
          (nodes.val.set fresh.val fictionet_network.lookup.Node.LEAF).set node.val { n1 with next := a } := by
        rw [hback, hnodes1]; simp [Slice.set_val_eq]
      have hT1 : tree (back { n1 with next := a }).val fresh1.val =
          (tree nodes.val fresh.val ++ [fictionet_network.lookup.Node.LEAF]).set node.val { n1 with next := a } := by
        rw [hset, hfresh1]
        exact tree_edge _ _ _ _ hnode hfl
      have hnT : (tree nodes.val fresh.val)[node.val]? = some n1 := by
        simp [tree, hnode, List.getElem?_eq_getElem hnode', hn]
      obtain ⟨inv1, hwalk1⟩ := inv_grow_edge six R (tree nodes.val fresh.val) aligned.val at'.val
        node.val side.val n1 a fresh inv hwalk hside hside2 hnT (by rw [hside, ← hchild, hz])
        (by rw [hT]) (by rw [ha]; simp [Array.set_val_eq])
      rw [← hT1] at inv1 hwalk1
      have hlen1 : (back { n1 with next := a }).val.length = nodes.val.length := by
        rw [hset]; simp
      have hroom1 : fresh1.val + need (tree (back { n1 with next := a }).val fresh1.val)
          aligned.val length.val at1.val ≤ (back { n1 with next := a }).val.length := by
        have := need_le (tree (back { n1 with next := a }).val fresh1.val) aligned.val length.val at1.val
        rw [hlen1, hfresh1, hat1] at *
        omega
      apply WP.spec_mono (ih (back { n1 with next := a }) fresh at1 fresh1 (by omega) (by omega)
        (by omega) inv1 (by rw [hat1]; rw [hT] at hwalk1; exact hwalk1) hroom1)
      intro r hr
      exact
        { nodes_len := hr.nodes_len.trans hlen1
          fresh_le_nodes := hr.fresh_le_nodes
          fresh_ge := by have := hr.fresh_ge; omega
          fresh_le_bound := by have := hr.fresh_le_bound; omega
          inv := hr.inv
          walk_eq := hr.walk_eq }
    · have hz : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [h0, ↓reduceIte]
      step as ⟨at1, hat1⟩
      have hneed : need (tree nodes.val fresh.val) aligned.val length.val at'.val =
          need (tree nodes.val fresh.val) aligned.val length.val at1.val := by
        rw [need, iteT (by omega), iteF (by rw [hstep, iteF hz]; simp), hat1]
      apply WP.spec_mono (ih nodes c at1 fresh (by omega) (by omega) hfr inv
        (by rw [hat1, hstep, iteF hz]) (by rw [← hneed]; exact hroom))
      intro r hr
      exact
        { nodes_len := hr.nodes_len
          fresh_le_nodes := hr.fresh_le_nodes
          fresh_ge := hr.fresh_ge
          fresh_le_bound := by have := hr.fresh_le_bound; omega
          inv := hr.inv
          walk_eq := hr.walk_eq }

/-- `grow` adds the path of the prefix to the tree of the first `len` nodes
and marks its last node with the port, unless a port is there already. It
refuses, changing nothing, only when the memory after the tree has fewer
rows than the prefix has bits. -/
theorem grow_spec (six : Bool) (R : List Route) (nodes : Slice Node) (len : Usize)
    (p : fictionet_core.addresses.Prefix) (port : Usize) (r : Route)
    (hfam : Fam six r.network.address = true)
    (hal : alignedOf r.network.address = NetLookup.aligned p.address)
    (hrl : r.network.length = p.length.val) (hrp : r.port = port.val) (hlen : p.length.val ≤ 128)
    (hle : len.val ≤ nodes.val.length) (inv : Inv six R (tree nodes.val len.val)) :
    fictionet_network.lookup.grow nodes len p port ⦃ res =>
      res.2.val.length = nodes.val.length ∧
      match res.1 with
      | none => res.2 = nodes ∧ nodes.val.length - len.val < p.length.val
      | some fresh => GrowOk six R len p r res.2 fresh ⦄ := by
  unfold fictionet_network.lookup.grow
  simp only [WireEffectCore.prefix_address_eq, WireEffectCore.prefix_length_eq, bind_ok]
  have hT := tree_length hle
  have hw : WellFormed (tree nodes.val len.val) len.val := by have := inv.wf; rwa [hT] at this
  step with aligned_spec as ⟨bits, hbits⟩
  step with missing_spec nodes len.val hw bits p.length hlen as ⟨lacking, hlack⟩
  have hneed := need_le (tree nodes.val len.val) bits.val p.length.val 0
  step as ⟨i1, hi1⟩
  have hlenv : (Slice.len nodes).val = nodes.val.length := Slice.len_val nodes
  split
  · rename_i hshort
    simp only [spec_ok, true_and]
    have : i1.val < lacking.val := by scalar_tac
    omega
  · rename_i hroom
    have hroom' : lacking.val ≤ i1.val := by scalar_tac
    apply WP.spec_bind (grow_loop_spec six R bits p.length hlen _ nodes 0#usize 0#u32 len rfl
      (by simp) hle inv (by simp [walk]) (by simp; omega))
    intro gl hgl
    rcases gl with ⟨nodes1, node, fresh⟩
    dsimp only at hgl
    have hT1 := tree_length hgl.fresh_le_nodes
    have hw1 : WellFormed (tree nodes1.val fresh.val) fresh.val := by
      have := hgl.inv.wf; rwa [hT1] at this
    have hnode := walk_lt bits.val hw1 _ _ hgl.walk_eq
    have hnode' : node.val < nodes1.val.length := by have := hgl.fresh_le_nodes; omega
    have hm : walk (tree nodes1.val fresh.val) (alignedOf r.network.address) r.network.length =
        some node.val := by
      rw [hal, hrl, ← hbits]; exact hgl.walk_eq
    have hTnode : (tree nodes1.val fresh.val)[node.val]? = nodes1.val[node.val]? := by
      simp [tree, hnode]
    step as ⟨n, hn⟩
    cases hp : n.port with
    | none =>
      rw [index_mut_eq nodes1 node hnode']
      simp only [bind_ok, uncurry_apply_pair, spec_ok]
      have hv : (Slice.set nodes1 node { nodes1.val[node.val] with port := some port }).val =
          nodes1.val.set node.val { nodes1.val[node.val] with port := some port } := by
        simp [Slice.set_val_eq]
      refine ⟨by rw [hv]; simp; exact hgl.nodes_len, ?_⟩
      refine
        { fresh_ge := hgl.fresh_ge
          fresh_le_bound := by have := hgl.fresh_le_bound; simp at this; exact this
          fresh_le_nodes := by rw [hv]; simp; exact hgl.fresh_le_nodes
          inv := ?_ }
      have hlt : node.val < (tree nodes1.val fresh.val).length := by omega
      have hsame : (tree nodes1.val fresh.val)[node.val] = nodes1.val[node.val] := by
        simp [tree]
      rw [hv, tree_setPort, ← hsame]
      refine inv_mark six R r (tree nodes1.val fresh.val) _ node.val hgl.inv hfam hm (by simp)
        (fun n i => child_setPort _ _ n i hlt _) (fun m => ?_)
      rw [portAt_setPort _ _ _ hlt]
      by_cases hmn : m = node.val
      · subst hmn
        simp [portAt, hTnode, List.getElem?_eq_getElem hnode', ← hn, hp, hrp]
      · rw [iteF hmn, iteF hmn]
    | some q =>
      simp only [spec_ok]
      refine ⟨hgl.nodes_len, ?_⟩
      refine
        { fresh_ge := hgl.fresh_ge
          fresh_le_bound := by have := hgl.fresh_le_bound; simp at this; exact this
          fresh_le_nodes := hgl.fresh_le_nodes
          inv := ?_ }
      refine inv_mark six R r (tree nodes1.val fresh.val) _ node.val hgl.inv hfam hm rfl
        (fun _ _ => rfl) (fun m => ?_)
      by_cases hmn : m = node.val
      · subst hmn
        simp [portAt, hTnode, List.getElem?_eq_getElem hnode', ← hn, hp]
      · rw [iteF hmn]

/-- `Routing::new` refuses memory with no row for a tree's root, and
otherwise has no routes and two trees of one leaf each. -/
theorem new_spec (routes : Slice (fictionet_core.addresses.Prefix × Usize)) (v4 v6 : Slice Node) :
    fictionet_network.lookup.Routing.new (asRef _) (asMut _) (asRef _) (asMut _) routes v4 v6 ⦃ res =>
      (res.isSome ↔ 0 < v4.val.length ∧ 0 < v6.val.length) ∧
      ∀ r, res = some r → RoutingNewPost routes v4 v6 r ⦄ := by
  unfold fictionet_network.lookup.Routing.new
  simp only [asMut_ok, bind_ok, core.slice.Slice.is_empty, uncurry_apply_pair]
  by_cases h4 : v4.val.length = 0
  · simp only [Slice.length, h4, decide_true, ↓reduceIte, spec_ok]
    exact ⟨by simp, fun _ e => by cases e⟩
  · simp only [Slice.length, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [index_mut_eq v4 0#usize (by simp; omega)]
    simp only [bind_ok, uncurry_apply_pair]
    by_cases h6 : v6.val.length = 0
    · simp only [h6, decide_true, ↓reduceIte, spec_ok]
      exact ⟨by simp, fun _ e => by cases e⟩
    · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨v62, hv62⟩
      refine ⟨by simp; omega, fun r e => ?_⟩
      cases e
      subst hv62
      have t4 : tree (v4.val.set (0#usize).val fictionet_network.lookup.Node.LEAF) (1#usize).val =
          [fictionet_network.lookup.Node.LEAF] := tree_leaf v4.val (by omega)
      have t6 : tree (v6.val.set (0#usize).val fictionet_network.lookup.Node.LEAF) (1#usize).val =
          [fictionet_network.lookup.Node.LEAF] := tree_leaf v6.val (by omega)
      have hans : Answers
          (fictionet_network.lookup.Routing.mk routes 0#usize
            (v4.set 0#usize fictionet_network.lookup.Node.LEAF) 1#usize
            (v6.set 0#usize fictionet_network.lookup.Node.LEAF) 1#usize) :=
        { added := by simp
          v4_len := by simp [Slice.set_val_eq]; omega
          v6_len := by simp [Slice.set_val_eq]; omega
          v4 := by simp only [Slice.set_val_eq]; rw [t4]; simpa [addedOf] using inv_leaf false
          v6 := by simp only [Slice.set_val_eq]; rw [t6]; simpa [addedOf] using inv_leaf true
          valid := by simp [addedOf] }
      exact
        { answers := hans
          added_empty := by simp [addedOf]
          routes_eq := rfl
          v4_cap := by simp [Slice.set_val_eq]
          v6_cap := by simp [Slice.set_val_eq]
          v4_len_one := rfl
          v6_len_one := rfl }

/-- `add` appends the route and grows its family's tree. It refuses, changing
nothing, only when the memory has no row for the route or the nodes its
prefix adds: with a row for the route and room for a whole prefix in each
tree it never refuses. -/
theorem add_spec (r : NetLookup.Routing) (h : Answers r) (p : fictionet_core.addresses.Prefix)
    (port : Usize) (hp : (specRoute (p, port)).network.Valid) :
    fictionet_network.lookup.Routing.add (asRef _) (asMut _) (asRef _) (asMut _) r p port ⦃ res =>
      (res.1 = false → res.2 = r) ∧
      (res.1 = true → RoutingAddPost r p port res.2) ∧
      (r.added.val < r.routes.val.length →
        (Fam false (NetHeader.specAddress p.address) → r.v4_len.val + 32 ≤ r.v4.val.length) →
        (Fam true (NetHeader.specAddress p.address) → r.v6_len.val + 128 ≤ r.v6.val.length) →
        res.1 = true) ⦄ := by
  unfold fictionet_network.lookup.Routing.add
  simp only [asMut_ok, bind_ok, WireEffectCore.prefix_address_eq, uncurry_apply_pair]
  have hsame : ∀ (q : NetLookup.Routing), q = r →
      ({ q with routes := r.routes, v4 := r.v4, v6 := r.v6 } : NetLookup.Routing) = r := by
    intro q e; subst e; rfl
  by_cases hfull : r.added ≥ Slice.len r.routes
  · have hfull' : r.routes.val.length ≤ r.added.val := by scalar_tac
    simp only [hfull, ↓reduceIte]
    rw [spec_ok]
    refine ⟨fun _ => hsame r rfl, fun e => by simp at e, fun hlt => by omega⟩
  · have hroom' : r.added.val < r.routes.val.length := by scalar_tac
    simp only [hfull, ↓reduceIte]
    obtain ⟨hpa_valid, hplen⟩ := hp
    have hvalid : ∀ e ∈ addedOf r ++ [(p, port)], (specRoute e).network.Valid := by
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact h.valid e he
      · subst he; exact ⟨hpa_valid, hplen⟩
    cases hpa : p.address with
    | V4 network =>
      simp only [specRoute, hpa, NetHeader.specAddress, NetworkSpec.Address.width] at hplen
      step with grow_spec false ((addedOf r).map specRoute) r.v4 r.v4_len p port (specRoute (p, port))
        (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
        (by rw [← alignedOf_spec]; simp [specRoute, hpa]) rfl rfl (by omega) h.v4_len h.v4
        as ⟨g, hl, hg⟩
      rcases g with ⟨grown, nodes⟩
      cases grown with
      | none =>
        obtain ⟨hn, hshort⟩ := hg
        subst hn
        simp only [uncurry_apply_pair, bind_ok, spec_ok]
        refine ⟨by simp, by simp, fun _ h4 _ => by
          have := h4 (by simp [NetHeader.specAddress, Fam]); omega⟩
      | some len =>
        step as ⟨routes2, hroutes2⟩
        step as ⟨added1, hadded1⟩
        refine ⟨by simp, ?_, by simp⟩
        intro _
        have hadd : addedOf { r with routes := routes2, added := added1, v4 := nodes, v4_len := len } =
            addedOf r ++ [(p, port)] := by
          simp only [addedOf, hroutes2, Slice.set_val_eq, hadded1]
          exact take_set_succ _ _ _ hroom'
        have hans : Answers { r with routes := routes2, added := added1, v4 := nodes, v4_len := len } :=
          { added := by rw [hadded1, hroutes2]; simp [Slice.set_val_eq]; omega
            v4_len := hg.fresh_le_nodes
            v6_len := h.v6_len
            v4 := by simp only; rw [hadd, List.map_append]; exact hg.inv
            v6 := by
              simp only; rw [hadd, List.map_append]
              exact inv_other true _ _ _ h.v6 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
            valid := by rw [hadd]; exact hvalid }
        exact
          { answers := hans
            added_eq := hadd
            routes_cap := by rw [hroutes2]; simp [Slice.set_val_eq]
            v4_cap := hl
            v6_cap := rfl
            v4_len_le := by have := hg.fresh_le_bound; simp [hpa, NetHeader.specAddress, Fam]; omega
            v6_len_le := by simp [hpa, NetHeader.specAddress, Fam] }
    | V6 network =>
      simp only [specRoute, hpa, NetHeader.specAddress, NetworkSpec.Address.width] at hplen
      step with grow_spec true ((addedOf r).map specRoute) r.v6 r.v6_len p port (specRoute (p, port))
        (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
        (by rw [← alignedOf_spec]; simp [specRoute, hpa]) rfl rfl (by omega) h.v6_len h.v6
        as ⟨g, hl, hg⟩
      rcases g with ⟨grown, nodes⟩
      cases grown with
      | none =>
        obtain ⟨hn, hshort⟩ := hg
        subst hn
        simp only [uncurry_apply_pair, bind_ok, spec_ok]
        refine ⟨by simp, by simp, fun _ _ h6 => by
          have := h6 (by simp [NetHeader.specAddress, Fam]); omega⟩
      | some len =>
        step as ⟨routes2, hroutes2⟩
        step as ⟨added1, hadded1⟩
        refine ⟨by simp, ?_, by simp⟩
        intro _
        have hadd : addedOf { r with routes := routes2, added := added1, v6 := nodes, v6_len := len } =
            addedOf r ++ [(p, port)] := by
          simp only [addedOf, hroutes2, Slice.set_val_eq, hadded1]
          exact take_set_succ _ _ _ hroom'
        have hans : Answers { r with routes := routes2, added := added1, v6 := nodes, v6_len := len } :=
          { added := by rw [hadded1, hroutes2]; simp [Slice.set_val_eq]; omega
            v4_len := h.v4_len
            v6_len := hg.fresh_le_nodes
            v4 := by
              simp only; rw [hadd, List.map_append]
              exact inv_other false _ _ _ h.v4 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
            v6 := by simp only; rw [hadd, List.map_append]; exact hg.inv
            valid := by rw [hadd]; exact hvalid }
        exact
          { answers := hans
            added_eq := hadd
            routes_cap := by rw [hroutes2]; simp [Slice.set_val_eq]
            v4_cap := rfl
            v6_cap := hl
            v4_len_le := by simp [hpa, NetHeader.specAddress, Fam]
            v6_len_le := by have := hg.fresh_le_bound; simp [hpa, NetHeader.specAddress, Fam]; omega }

/-- The lookup answers the spec's route over the routes added, in order. -/
theorem port_for_route (r : NetLookup.Routing) (h : Answers r) (wanted : fictionet_core.addresses.Address) :
    fictionet_network.lookup.Routing.port_for (asRef _) (asMut _) (asRef _) (asMut _) r wanted ⦃ p =>
      p.map (·.val) = NetworkSpec.route ((addedOf r).map specRoute) (NetHeader.specAddress wanted) ⦄ := by
  have hT4 := tree_length h.v4_len
  have hT6 := tree_length h.v6_len
  have hw4 : WellFormed (tree r.v4.val r.v4_len.val) r.v4_len.val := by have := h.v4.wf; rwa [hT4] at this
  have hw6 : WellFormed (tree r.v6.val r.v6_len.val) r.v6_len.val := by have := h.v6.wf; rwa [hT6] at this
  apply WP.spec_mono (port_for_spec r wanted (wf_of_tree hw4) (wf_of_tree hw6))
  intro p hp
  have hR : ∀ q ∈ (addedOf r).map specRoute, q.network.Valid := by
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
