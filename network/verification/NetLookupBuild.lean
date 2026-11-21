module

public import NetLookup
public import NetBasic
public import NetRouteFacts
public import NetHeader

@[expose] public section

/-! # Building the route trees

Theorems about the build side of `network/src/lookup.rs` (`grow_loop`,
`grow`, `Routing.add`), and the link from the read side to the spec:
`port_for_route` says the lookup answers `NetworkSpec.route` over the routes
added, in order.

`Inv six R nodes` says the tree `nodes` answers for the routes `R` of one
family (`six` is false for IPv4): the node reached by the first `d` bits of
`x` carries the port of the first route of that family whose prefix is `d`
long and agrees with `x` on those bits, and a path that leaves the tree has no
such route at its length or deeper. Each node is reached by one depth and one
path of bits.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetLookup NetRouteFacts NetBasic

namespace NetLookupBuild

abbrev Route := NetworkSpec.Route

/-- Whether an address is of the tree's family. -/
def Fam (six : Bool) : NetworkSpec.Address → Bool
  | .v4 _ => !six
  | .v6 _ => six

/-- The port of the first route of the family, `d` long, that agrees with `x`
on its first `d` bits. -/
def firstAt (six : Bool) (R : List Route) (x d : Nat) : Option Nat :=
  (R.find? (fun r => Fam six r.network.address && r.network.length == d &&
    decide (Agree (alignedOf r.network.address) x d))).map NetworkSpec.Route.port

structure Inv (six : Bool) (R : List Route) (nodes : List Node) : Prop where
  wf : WellFormed nodes
  unique : ∀ x y d e n, walk nodes x d = some n → walk nodes y e = some n → d = e ∧ Agree x y d
  port : ∀ x d n, walk nodes x d = some n → portAt nodes n = firstAt six R x d
  gap : ∀ x d, walk nodes x d = none → ∀ r ∈ R, Fam six r.network.address = true →
    d ≤ r.network.length → ¬ Agree (alignedOf r.network.address) x d

/-! ## Bits and walks -/

theorem agree_succ (x y d : Nat) : Agree x y (d + 1) ↔ Agree x y d ∧ bitOf x d = bitOf y d := by
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h d (by omega)⟩
  · intro h i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact h.1 i hi
    · subst hi; exact h.2

theorem agree_mono {x y d e : Nat} (h : Agree x y d) (he : e ≤ d) : Agree x y e :=
  fun i hi => h i (by omega)

theorem agree_symm {x y d : Nat} (h : Agree x y d) : Agree y x d := fun i hi => (h i hi).symm

theorem agree_trans {x y z d : Nat} (h1 : Agree x y d) (h2 : Agree y z d) : Agree x z d :=
  fun i hi => (h1 i hi).trans (h2 i hi)

theorem agree_refl (x d : Nat) : Agree x x d := fun _ _ => rfl

theorem walk_congr (nodes : List Node) (x y : Nat) :
    ∀ d, Agree x y d → walk nodes x d = walk nodes y d := by
  intro d
  induction d with
  | zero => intro; rfl
  | succ d ih =>
    intro h
    have h' := (agree_succ x y d).mp h
    simp only [walk, ih h'.1]
    have hb : bitOf x d = bitOf y d := h'.2
    rw [hb]

theorem walk_prefix (nodes : List Node) (x : Nat) :
    ∀ e d n, walk nodes x e = some n → d ≤ e → walk nodes x d ≠ none := by
  intro e
  induction e with
  | zero => intro d n _ hd; rw [show d = 0 by omega]; simp [walk]
  | succ e ih =>
    intro d n h hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hd) with hd | hd
    · simp only [walk, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, _⟩ := h
      exact ih d m hm (by omega)
    · rw [hd, h]; simp

/-- Walks only read children. -/
theorem walk_ext (a b : List Node) (h : ∀ n i, child a n i = child b n i) (x : Nat) :
    ∀ d, walk a x d = walk b x d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => simp only [walk, ih, h]

theorem child_out (nodes : List Node) (n i : Nat) (h : nodes.length ≤ n) : child nodes n i = 0 := by
  simp [child, List.getElem?_eq_none h]

theorem portAt_out (nodes : List Node) (n : Nat) (h : nodes.length ≤ n) : portAt nodes n = none := by
  simp [portAt, List.getElem?_eq_none h]

theorem firstAt_append (six : Bool) (R : List Route) (r : Route) (x d : Nat) :
    firstAt six (R ++ [r]) x d = (firstAt six R x d).or
      (if Fam six r.network.address && r.network.length == d &&
        decide (Agree (alignedOf r.network.address) x d) then some r.port else none) := by
  simp only [firstAt, List.find?_append, List.find?_singleton]
  cases (R.find? _) <;> split <;> simp_all

theorem firstAt_none (six : Bool) (R : List Route) (x d : Nat)
    (h : ∀ r ∈ R, Fam six r.network.address = true → r.network.length = d →
      ¬ Agree (alignedOf r.network.address) x d) : firstAt six R x d = none := by
  simp only [firstAt, Option.map_eq_none_iff, List.find?_eq_none]
  intro r hr hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  exact h r hr hc.1.1 hc.1.2 hc.2

/-! ## The empty tree -/

theorem inv_leaf (six : Bool) : Inv six [] [fictionet_network.lookup.LEAF] := by
  have hc : ∀ n i, child [fictionet_network.lookup.LEAF] n i = 0 := by
    intro n i
    rcases Nat.lt_or_ge n 1 with h | h
    · simp [child, show n = 0 by omega, fictionet_network.lookup.LEAF, Array.repeat]
      rcases i with _ | _ | i <;> simp
    · exact child_out _ _ _ (by simpa using h)
  have hw : ∀ x d, walk [fictionet_network.lookup.LEAF] x d = if d = 0 then some 0 else none := by
    intro x d
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [walk, ih, hc]
      split <;> simp
  refine ⟨leaf_wellFormed, ?_, ?_, ?_⟩
  · intro x y d e n h1 h2
    rw [hw] at h1 h2
    split at h1 <;> split at h2 <;> simp_all [Agree]
  · intro x d n h
    rw [hw] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp [portAt, fictionet_network.lookup.LEAF, firstAt]
    · cases h
  · intro x d _ r hr
    cases hr

/-! ## Adding a fresh node on the path -/

/-- The tree after `grow_loop` hangs a fresh leaf `f` (the old length) under
node `m`, after bit `s`. -/
theorem walk_edge (nodes nodes' : List Node) (y at' m s : Nat) (hw : WellFormed nodes)
    (hu : ∀ x y d e n, walk nodes x d = some n → walk nodes y e = some n → d = e ∧ Agree x y d)
    (hm : walk nodes y at' = some m) (hs : s = bitOf y at') (hc0 : child nodes m s = 0)
    (hchild : ∀ n i, child nodes' n i = if n = m ∧ i = s then nodes.length else child nodes n i) :
    ∀ x d, walk nodes' x d =
      if d = at' + 1 ∧ Agree x y (at' + 1) then some nodes.length else walk nodes x d := by
  have hmlt := walk_lt nodes y hw _ _ hm
  have hnone : walk nodes y (at' + 1) = none := by simp [walk, hm, ← hs, hc0]
  intro x d
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    rw [walk, ih]
    by_cases hA : d = at' + 1 ∧ Agree x y (at' + 1)
    · rw [iteT hA]
      have hne : ¬ (d + 1 = at' + 1 ∧ Agree x y (at' + 1)) := by omega
      rw [iteF hne]
      have hcf : child nodes' nodes.length (bitOf x d) = 0 := by
        rw [hchild, iteF (by omega), child_out _ _ _ (Nat.le_refl _)]
      simp only [Option.bind_some, hcf, ↓reduceIte]
      have hx : walk nodes x (at' + 1) = none := by rw [walk_congr nodes x y _ hA.2, hnone]
      show none = walk nodes x (d + 1)
      rw [hA.1, walk, hx]
      rfl
    · rw [iteF hA]
      cases hwx : walk nodes x d with
      | none =>
        have hne : ¬ (d + 1 = at' + 1 ∧ Agree x y (at' + 1)) := by
          intro h
          have hd : d = at' := by omega
          subst hd
          rw [walk_congr nodes x y _ (agree_mono h.2 (by omega)), hm] at hwx
          cases hwx
        rw [iteF hne]
        simp [walk, hwx]
      | some n =>
        simp only [Option.bind_some]
        have hnlt := walk_lt nodes x hw _ _ hwx
        by_cases hnm : n = m
        · subst hnm
          obtain ⟨hd, hag⟩ := hu x y d at' n hwx hm
          subst hd
          by_cases hb : bitOf x d = s
          · have hag' : Agree x y (d + 1) := (agree_succ x y d).mpr ⟨hag, by rw [hb, hs]⟩
            have hcx : child nodes' n (bitOf x d) = nodes.length := by
              rw [hchild, iteT (show n = n ∧ bitOf x d = s from ⟨rfl, hb⟩)]
            rw [iteT (show d + 1 = d + 1 ∧ Agree x y (d + 1) from ⟨rfl, hag'⟩), hcx]
            have : nodes.length ≠ 0 := by omega
            simp [this]
          · have hnag : ¬ (d + 1 = d + 1 ∧ Agree x y (d + 1)) := by
              intro h
              exact hb (by rw [hs]; exact ((agree_succ x y d).mp h.2).2)
            have hcx : child nodes' n (bitOf x d) = child nodes n (bitOf x d) := by
              rw [hchild, iteF (show ¬ (n = n ∧ bitOf x d = s) from fun h => hb h.2)]
            rw [iteF hnag, hcx]
            simp [walk, hwx]
        · have hne : ¬ (d + 1 = at' + 1 ∧ Agree x y (at' + 1)) := by
            intro h
            have hd : d = at' := by omega
            subst hd
            rw [walk_congr nodes x y _ (agree_mono h.2 (by omega)), hm] at hwx
            exact hnm (Option.some.inj hwx).symm
          rw [iteF hne, hchild, iteF (show ¬ (n = m ∧ bitOf x d = s) from fun h => hnm h.1)]
          simp [walk, hwx]

theorem inv_edge (six : Bool) (R : List Route) (nodes nodes' : List Node) (y at' m s : Nat)
    (inv : Inv six R nodes) (hm : walk nodes y at' = some m) (hs : s = bitOf y at')
    (hc0 : child nodes m s = 0) (hlen : nodes'.length = nodes.length + 1)
    (hchild : ∀ n i, child nodes' n i = if n = m ∧ i = s then nodes.length else child nodes n i)
    (hport : ∀ n, portAt nodes' n = portAt nodes n) :
    Inv six R nodes' ∧ walk nodes' y (at' + 1) = some nodes.length := by
  have hW := walk_edge nodes nodes' y at' m s inv.wf inv.unique hm hs hc0 hchild
  have hmlt := walk_lt nodes y inv.wf _ _ hm
  have hnone : walk nodes y (at' + 1) = none := by simp [walk, hm, ← hs, hc0]
  refine ⟨⟨⟨by omega, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro n i hn
    rw [hchild]
    split
    · omega
    · rcases Nat.lt_or_ge n nodes.length with h | h
      · have := inv.wf.2 n i h; omega
      · rw [child_out _ _ _ h]; omega
  · intro x z d e n h1 h2
    rw [hW] at h1 h2
    split at h1 <;> split at h2
    · rename_i hx hz
      simp only [Option.some.injEq] at h1 h2
      exact ⟨by omega, agree_trans hx.2 (agree_symm hz.2) |> fun h => agree_mono h (by omega)⟩
    · simp only [Option.some.injEq] at h1
      subst h1
      exact absurd (walk_lt nodes z inv.wf _ _ h2) (by omega)
    · simp only [Option.some.injEq] at h2
      subst h2
      exact absurd (walk_lt nodes x inv.wf _ _ h1) (by omega)
    · exact inv.unique x z d e n h1 h2
  · intro x d n h
    rw [hW] at h
    rw [hport]
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h
      subst h
      rw [portAt_out _ _ (Nat.le_refl _), hx.1]
      symm
      apply firstAt_none
      intro r hr hf hl hag
      exact inv.gap y (at' + 1) hnone r hr hf (by omega) (agree_trans hag hx.2)
    · exact inv.port x d n h
  · intro x d h
    rw [hW] at h
    split at h
    · cases h
    · exact inv.gap x d h
  · rw [hW, iteT ⟨rfl, agree_refl _ _⟩]

/-! ## Marking the last node of a route -/

theorem inv_mark (six : Bool) (R : List Route) (r : Route) (nodes nodes' : List Node) (m : Nat)
    (inv : Inv six R nodes) (hfam : Fam six r.network.address = true)
    (hm : walk nodes (alignedOf r.network.address) r.network.length = some m)
    (hlen : nodes'.length = nodes.length)
    (hchild : ∀ n i, child nodes' n i = child nodes n i)
    (hport : ∀ n, portAt nodes' n = if n = m then (portAt nodes m).or (some r.port) else portAt nodes n) :
    Inv six (R ++ [r]) nodes' := by
  have hW := walk_ext nodes' nodes hchild
  have y := alignedOf r.network.address
  refine ⟨⟨by rw [hlen]; exact inv.wf.1, fun n i hn => by
      rw [hchild, hlen]; exact inv.wf.2 n i (by omega)⟩, ?_, ?_, ?_⟩
  · intro x z d e n h1 h2
    rw [hW] at h1 h2
    exact inv.unique x z d e n h1 h2
  · intro x d n h
    rw [hW] at h
    rw [hport, firstAt_append]
    by_cases hnm : n = m
    · subst hnm
      obtain ⟨hd, hag⟩ := inv.unique x _ d _ n h hm
      subst hd
      rw [iteT rfl, inv.port x _ n h]
      simp [hfam, agree_symm hag]
    · rw [iteF hnm, inv.port x d n h]
      cases hf : firstAt six R x d with
      | some p => rfl
      | none =>
        simp only [Option.none_or]
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨_, hl⟩, hag⟩ := hc
          subst hl
          rw [walk_congr nodes x _ _ (agree_symm hag), hm] at h
          exact absurd (Option.some.inj h).symm hnm
        · rfl
  · intro x d h
    rw [hW] at h
    intro q hq hf hd
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | hq
    · exact inv.gap x d h q hq hf hd
    · subst hq
      intro hag
      rw [walk_congr nodes x _ _ (agree_symm hag)] at h
      exact walk_prefix nodes _ _ d m hm hd h

/-- A route of the other family leaves a tree's answers as they were. -/
theorem inv_other (six : Bool) (R : List Route) (r : Route) (nodes : List Node)
    (inv : Inv six R nodes) (hfam : Fam six r.network.address = false) :
    Inv six (R ++ [r]) nodes := by
  refine ⟨inv.wf, inv.unique, fun x d n h => ?_, fun x d h q hq hf => ?_⟩
  · rw [firstAt_append, inv.port x d n h]
    simp [hfam]
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | hq
    · exact inv.gap x d h q hq hf
    · subst hq; rw [hfam] at hf; cases hf

/-! ## Answers -/

/-- A tree answers with the deepest covering length's first route. -/
theorem best_deepest (six : Bool) (R : List Route) (nodes : List Node) (inv : Inv six R nodes)
    (a : NetworkSpec.Address) (hfirst : ∀ d, firstAt six R (alignedOf a) d = firstOfLength R a d) :
    ∀ w, best nodes (alignedOf a) w = deepest R a w := by
  intro w
  induction w with
  | zero =>
    simp only [best, deepest]
    rw [inv.port _ 0 0 (by simp [walk]), hfirst]
  | succ w ih =>
    simp only [best, deepest]
    cases hw : walk nodes (alignedOf a) (w + 1) with
    | some n =>
      simp only
      rw [inv.port _ _ n hw, hfirst]
      cases firstOfLength R a (w + 1) with
      | some p => rfl
      | none => simpa using ih
    | none =>
      simp only
      have : firstAt six R (alignedOf a) (w + 1) = none := by
        apply firstAt_none
        intro r hr hf hl hag
        exact inv.gap _ _ hw r hr hf (by omega) hag
      rw [← hfirst, this, Option.none_or, ih]

/-- For a valid address of the family and valid routes, the tree's per-length
answer is the spec's. -/
theorem firstAt_spec (six : Bool) (R : List Route) (a : NetworkSpec.Address)
    (ha : a.Valid) (hfam : Fam six a = true) (hR : ∀ r ∈ R, r.network.Valid) :
    ∀ d, firstAt six R (alignedOf a) d = firstOfLength R a d := by
  intro d
  simp only [firstAt, firstOfLength]
  congr 1
  apply find?_congr'
  intro r hr
  obtain ⟨hv, hlen⟩ := hR r hr
  have hsame : Fam six r.network.address = decide (r.network.address.width = a.width) := by
    cases r.network.address <;> cases a <;> cases six <;> simp_all [Fam, NetworkSpec.Address.width]
  rw [hsame]
  by_cases hw : r.network.address.width = a.width
  · simp only [hw, decide_true, Bool.true_and, NetworkSpec.prefixMatches]
    by_cases hl : r.network.length = d
    · subst hl
      have hle : r.network.length ≤ a.width := by omega
      have hag := agree_prefix r.network.address a hv ha _ hw hle
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_true, true_and, hle, decide_eq_decide]
      exact hag
    · have hl' : (r.network.length == d) = false := by simpa using hl
      simp [hl']
  · simp [hw, NetworkSpec.prefixMatches]

/-! ## The translated build functions -/

/-- The translation's route as the spec's. -/
def specRoute (e : fictionet_core.addresses.Prefix × Usize) : Route :=
  ⟨⟨NetHeader.specAddress e.1.address, e.1.length.val⟩, e.2.val⟩

theorem cast_u8_u32 (v : U8) : (UScalar.cast UScalarTy.U32 v).val = v.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := v.hBounds; simp_all; omega

theorem child_spec (six : Bool) (R : List Route) (nodes : alloc.vec.Vec Node)
    (aligned : U128) (at' : U32) (node side : Usize) (inv : Inv six R nodes.val)
    (hwalk : walk nodes.val aligned.val at'.val = some node.val)
    (hside : side.val = bitOf aligned.val at'.val) (hside2 : side.val < 2)
    (hcap : nodes.val.length < Usize.max) :
    fictionet_network.lookup.child nodes node side ⦃ r =>
      Inv six R r.2.val ∧ walk r.2.val aligned.val (at'.val + 1) = some r.1.val ∧
      r.2.val.length ≤ nodes.val.length + 1 ⦄ := by
  unfold fictionet_network.lookup.child
  have hnode := walk_lt nodes.val aligned.val inv.wf _ _ hwalk
  step as ⟨n, hn⟩
  have hlen2 : n.next.val.length = 2 := by simp
  step as ⟨c, hcv⟩
  have hchild : c.val = child nodes.val node.val (bitOf aligned.val at'.val) := by
    simp [child, List.getElem?_eq_getElem hnode, ← hn, hcv, ← hside,
      List.getElem?_eq_getElem (show side.val < n.next.val.length by omega)]
  by_cases h0 : c = 0#usize
  · have hz : c.val = 0 := by rw [h0]; rfl
    have hzero : (c != 0#usize) = false := by simp [h0]
    simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    step as ⟨nodes1, hnodes1⟩
    step as ⟨n1, back, hn1, hback⟩
    step as ⟨a, ha⟩
    have hn1v : n1 = n := by
      rw [hn1, hn]; simp [hnodes1, List.getElem_append_left hnode]
    subst hn1v
    have hnew : (back { n1 with next := a }).val =
        (nodes.val ++ [fictionet_network.lookup.LEAF]).set node.val { n1 with next := a } := by
      rw [hback]; simp [hnodes1]
    have hav : a.val = n1.next.val.set side.val (alloc.vec.Vec.len nodes) := by rw [ha]; simp
    have hchild' : ∀ m i, child (back { n1 with next := a }).val m i =
        if m = node.val ∧ i = bitOf aligned.val at'.val then nodes.val.length
        else child nodes.val m i := by
      intro m i
      rw [hnew]
      by_cases hm : m = node.val
      · subst hm
        have hlt : node.val < (nodes.val ++ [fictionet_network.lookup.LEAF]).length := by simp; omega
        have hnd : nodes.val[node.val]? = some n1 := by rw [List.getElem?_eq_getElem hnode, hn]
        simp only [child, List.getElem?_set_self hlt, hav, true_and, hnd, ← hside]
        by_cases hi : i = side.val
        · subst hi
          simp [List.getElem?_set_self (show side.val < n1.next.val.length by omega)]
        · rw [iteF hi]
          simp [List.getElem?_set_ne (Ne.symm hi)]
      · rw [iteF (fun h => hm h.1)]
        simp only [child, List.getElem?_set_ne (Ne.symm hm)]
        rcases Nat.lt_or_ge m nodes.val.length with hl | hl
        · rw [List.getElem?_append_left hl]
        · rw [List.getElem?_append_right hl, List.getElem?_eq_none hl]
          rcases Nat.lt_or_ge m (nodes.val.length + 1) with hl2 | hl2
          · simp [show m - nodes.val.length = 0 by omega, fictionet_network.lookup.LEAF, Array.repeat]
            rcases i with _ | _ | i <;> simp
          · simp [List.getElem?_eq_none (show [fictionet_network.lookup.LEAF].length ≤ m - nodes.val.length by
              simp; omega)]
    have hport' : ∀ m, portAt (back { n1 with next := a }).val m = portAt nodes.val m := by
      intro m
      rw [hnew]
      by_cases hm : m = node.val
      · subst hm
        have hlt : node.val < (nodes.val ++ [fictionet_network.lookup.LEAF]).length := by simp; omega
        have hnd : nodes.val[node.val]? = some n1 := by rw [List.getElem?_eq_getElem hnode, hn]
        simp [portAt, List.getElem?_set_self hlt, hnd]
      · simp only [portAt, List.getElem?_set_ne (Ne.symm hm)]
        rcases Nat.lt_or_ge m nodes.val.length with hl | hl
        · rw [List.getElem?_append_left hl]
        · rw [List.getElem?_append_right hl, List.getElem?_eq_none hl]
          rcases Nat.lt_or_ge m (nodes.val.length + 1) with hl2 | hl2
          · simp [show m - nodes.val.length = 0 by omega, fictionet_network.lookup.LEAF]
          · simp [List.getElem?_eq_none (show [fictionet_network.lookup.LEAF].length ≤ m - nodes.val.length by
              simp; omega)]
    obtain ⟨inv', hwalk'⟩ := inv_edge six R nodes.val (back { n1 with next := a }).val
      aligned.val at'.val node.val (bitOf aligned.val at'.val) inv hwalk rfl
      (by rw [← hchild, hz]) (by rw [hnew]; simp) hchild' hport'
    exact ⟨inv', by rw [alloc.vec.Vec.len_val]; exact hwalk', by rw [hnew]; simp⟩
  · have hz : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hnz : (c != 0#usize) = true := by simp [h0]
    simp only [hnz, ↓reduceIte, spec_ok]
    exact ⟨inv, by simp [walk, hwalk, ← hchild, hz], by omega⟩

theorem grow_loop_unfold (nodes : alloc.vec.Vec Node) (aligned : U128) (length : U8) (node : Usize)
    (at' : U32) :
    fictionet_network.lookup.grow_loop nodes aligned length node at' =
      Std.bind (fictionet_network.lookup.grow_loop.body aligned length nodes node at') (fun r =>
        match r with
        | cont x => fictionet_network.lookup.grow_loop x.1 aligned length x.2.1 x.2.2
        | done x => ok x) := by
  unfold fictionet_network.lookup.grow_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b, c⟩ | x <;> rfl

theorem grow_loop_spec (six : Bool) (R : List Route) (aligned : U128) (length : U8)
    (hlen : length.val ≤ 128) (B : Nat) (hB : B ≤ Usize.max) :
    ∀ (k : Nat) (nodes : alloc.vec.Vec Node) (node : Usize) (at' : U32),
      length.val - at'.val = k → at'.val ≤ length.val → Inv six R nodes.val →
      walk nodes.val aligned.val at'.val = some node.val →
      nodes.val.length + (length.val - at'.val) ≤ B →
      fictionet_network.lookup.grow_loop nodes aligned length node at' ⦃ r =>
        Inv six R r.1.val ∧ walk r.1.val aligned.val length.val = some r.2.val ∧
        r.1.val.length ≤ B ⦄ := by
  intro k
  induction k with
  | zero =>
    intro nodes node at' hk hle inv hwalk hsize
    have he : at'.val = length.val := by omega
    rw [grow_loop_unfold]
    simp only [fictionet_network.lookup.grow_loop.body, lift, from_u8, bind_ok]
    have hc : ¬ at' < UScalar.cast UScalarTy.U32 length := by
      intro h; have := cast_u8_u32 length; scalar_tac
    simp only [hc, ↓reduceIte, bind_ok, spec_ok]
    rw [← he]
    exact ⟨inv, hwalk, by omega⟩
  | succ k ih =>
    intro nodes node at' hk hle inv hwalk hsize
    rw [grow_loop_unfold]
    simp only [fictionet_network.lookup.grow_loop.body, lift, from_u8, bind_ok]
    have hc : at' < UScalar.cast UScalarTy.U32 length := by
      have := cast_u8_u32 length; scalar_tac
    simp only [hc, ↓reduceIte]
    step with bit_spec aligned at' (by omega) as ⟨side, hside, hside2⟩
    step with child_spec six R nodes aligned at' node side inv hwalk hside hside2
      (by omega) as ⟨res, hinv, hwalk1, hsize1⟩
    rcases res with ⟨next, nodes1⟩
    dsimp only at hinv hwalk1 hsize1
    step as ⟨at1, hat1⟩
    exact ih nodes1 next at1 (by omega) (by omega) hinv
      (by rw [hat1]; exact hwalk1) (by omega)

/-- Setting a node's port leaves every child. -/
theorem child_setPort (l : List Node) (m n i : Nat) (h : m < l.length) (p : Option Usize) :
    child (l.set m { l[m] with port := p }) n i = child l n i := by
  by_cases hm : n = m
  · subst hm; simp [child, List.getElem?_set_self h, List.getElem?_eq_getElem h]
  · simp [child, List.getElem?_set_ne (Ne.symm hm)]

theorem portAt_setPort (l : List Node) (m n : Nat) (h : m < l.length) (p : Option Usize) :
    portAt (l.set m { l[m] with port := p }) n = if n = m then p.map (·.val) else portAt l n := by
  by_cases hm : n = m
  · subst hm; simp [portAt, List.getElem?_set_self h]
  · rw [iteF hm]; simp [portAt, List.getElem?_set_ne (Ne.symm hm)]

theorem grow_spec (six : Bool) (R : List Route) (nodes : alloc.vec.Vec Node) (aligned : U128)
    (length : U8) (port : Usize) (r : Route) (hfam : Fam six r.network.address = true)
    (hal : alignedOf r.network.address = aligned.val) (hrl : r.network.length = length.val)
    (hrp : r.port = port.val) (hlen : length.val ≤ 128) (inv : Inv six R nodes.val) (B : Nat)
    (hB : B ≤ Usize.max) (hsize : nodes.val.length + length.val ≤ B) :
    fictionet_network.lookup.grow nodes aligned length port ⦃ v => Inv six (R ++ [r]) v.val ∧ v.val.length ≤ B ⦄ := by
  unfold fictionet_network.lookup.grow
  step with grow_loop_spec six R aligned length hlen B hB _ nodes 0#usize 0#u32 rfl (by simp) inv
    (by simp [walk]) (by simpa using hsize) as ⟨nodes1, node, h1, h2, h3⟩
  have hnode := walk_lt nodes1.val aligned.val h1.wf _ _ h2
  have hm : walk nodes1.val (alignedOf r.network.address) r.network.length = some node.val := by
    rw [hal, hrl]; exact h2
  step as ⟨n, hn⟩
  cases hp : n.port with
  | none =>
    step as ⟨n1, back, hn1, hback⟩
    have hv : (back { next := n1.next, port := some port }).val =
        nodes1.val.set node.val { nodes1.val[node.val] with port := some port } := by
      rw [hback, hn1]; simp
    rw [hv]
    refine ⟨inv_mark six R r nodes1.val _ node.val h1 hfam hm (by simp)
      (fun n i => child_setPort _ _ _ _ hnode _) (fun m => ?_), by simp; exact h3⟩
    rw [portAt_setPort _ _ _ hnode]
    by_cases hmn : m = node.val
    · subst hmn
      simp [portAt, List.getElem?_eq_getElem hnode, ← hn, hp, hrp]
    · rw [iteF hmn, iteF hmn]
  | some q =>
    simp only [spec_ok]
    refine ⟨inv_mark six R r nodes1.val _ node.val h1 hfam hm rfl (fun _ _ => rfl) (fun m => ?_), h3⟩
    by_cases hmn : m = node.val
    · subst hmn
      simp [portAt, List.getElem?_eq_getElem hnode, ← hn, hp]
    · rw [iteF hmn]

/-- `Prefix::new` makes exactly the valid prefixes. -/
theorem prefix_new_spec (address : fictionet_core.addresses.Address) (length : U8) :
    fictionet_core.addresses.Prefix.new address length ⦃ p =>
      p = if length.val ≤ (NetHeader.specAddress address).width then some ⟨address, length⟩ else none ⦄ := by
  unfold fictionet_core.addresses.Prefix.new
  cases address with
  | V4 v =>
    simp only [fictionet_core.addresses.width, bind_ok, NetHeader.specAddress, NetworkSpec.Address.width]
    split
    · simp only [spec_ok]; simp [show ¬ length.val ≤ 32 by scalar_tac]
    · simp only [spec_ok]; simp [show length.val ≤ 32 by scalar_tac]
  | V6 v =>
    simp only [fictionet_core.addresses.width, bind_ok, NetHeader.specAddress, NetworkSpec.Address.width]
    split
    · simp only [spec_ok]; simp [show ¬ length.val ≤ 128 by scalar_tac]
    · simp only [spec_ok]; simp [show length.val ≤ 128 by scalar_tac]

theorem prefix_valid (address : fictionet_core.addresses.Address) (length : U8) (port : Usize)
    (h : length.val ≤ (NetHeader.specAddress address).width) :
    (specRoute (⟨address, length⟩, port)).network.Valid := by
  refine ⟨?_, h⟩
  cases address with
  | V4 v => have := v.hBounds; simp_all [specRoute, NetHeader.specAddress, NetworkSpec.Address.Valid,
      NetworkSpec.Address.value, NetworkSpec.Address.width]
  | V6 v => have := v.hBounds; simp_all [specRoute, NetHeader.specAddress, NetworkSpec.Address.Valid,
      NetworkSpec.Address.value, NetworkSpec.Address.width]

/-! ## The routing table -/

/-- The trees answer for the routes added, in order, and every route added is
a valid prefix. -/
structure Answers (r : fictionet_network.lookup.Routing) : Prop where
  v4 : Inv false (r.added.val.map specRoute) r.v4.val
  v6 : Inv true (r.added.val.map specRoute) r.v6.val
  valid : ∀ e ∈ r.added.val, (specRoute e).network.Valid

theorem new_answers : fictionet_network.lookup.Routing.new ⦃ r => Answers r ∧ r.added.val = [] ∧
    r.v4.val.length = 1 ∧ r.v6.val.length = 1 ⦄ := by
  apply WP.spec_mono new_spec
  intro r ⟨ha, h4, h6⟩
  refine ⟨⟨?_, ?_, ?_⟩, ha, by simp [h4], by simp [h6]⟩
  · rw [ha, h4]; exact inv_leaf false
  · rw [ha, h6]; exact inv_leaf true
  · rw [ha]; simp

theorem shift_v4 (v : U32) (i i1 : U128) (hi : i = UScalar.cast UScalarTy.U128 v)
    (hi1 : i1.val = i.val <<< 96 % U128.size) : i1.val = v.val * 2 ^ 96 := by
  rw [hi1, hi]
  simp only [U32.cast_U128_val_eq, Nat.shiftLeft_eq]
  have := v.hBounds
  apply Nat.mod_eq_of_lt
  simp only [U128.size] at *
  scalar_tac

theorem add_spec (r : fictionet_network.lookup.Routing) (h : Answers r) (p : fictionet_core.addresses.Prefix) (port : Usize)
    (hp : (specRoute (p, port)).network.Valid) (hadded : r.added.val.length < Usize.max)
    (h4 : r.v4.val.length + 32 ≤ Usize.max) (h6 : r.v6.val.length + 128 ≤ Usize.max) :
    fictionet_network.lookup.Routing.add r p port ⦃ r' => Answers r' ∧ r'.added.val = r.added.val ++ [(p, port)] ∧
      r'.v4.val.length ≤ r.v4.val.length + 32 ∧ r'.v6.val.length ≤ r.v6.val.length + 128 ⦄ := by
  unfold fictionet_network.lookup.Routing.add
  simp only [fictionet_core.addresses.Prefix.impl.address, fictionet_core.addresses.Prefix.impl.length, bind_ok]
  step as ⟨added, hadd⟩
  have hR : added.val.map specRoute = r.added.val.map specRoute ++ [specRoute (p, port)] := by
    rw [hadd]; simp
  have hvalid : ∀ e ∈ added.val, (specRoute e).network.Valid := by
    intro e he
    rw [hadd] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact h.valid e he
    · subst he; exact hp
  obtain ⟨_, hplen⟩ := hp
  cases hpa : p.address with
  | V4 network =>
    simp only [from_u32]
    simp only [specRoute, hpa, NetHeader.specAddress, NetworkSpec.Address.width] at hplen
    step as ⟨i, hi⟩
    step as ⟨i1, hi1, _⟩
    have hv := shift_v4 network i i1 hi hi1
    step with grow_spec false (r.added.val.map specRoute) r.v4 i1 p.length port (specRoute (p, port))
      (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
      (by simp [specRoute, hpa, NetHeader.specAddress, alignedOf, hv]) rfl rfl (by omega) h.v4
      (r.v4.val.length + 32) h4 (by omega) as ⟨v1, hv1, hl1⟩
    refine ⟨⟨?_, ?_, hvalid⟩, hadd, hl1, by simp⟩
    · simp only; rw [hR]; exact hv1
    · simp only; rw [hR]
      exact inv_other true _ _ _ h.v6 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
  | V6 network =>
    simp only
    simp only [specRoute, hpa, NetHeader.specAddress, NetworkSpec.Address.width] at hplen
    step with grow_spec true (r.added.val.map specRoute) r.v6 network p.length port (specRoute (p, port))
      (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
      (by simp [specRoute, hpa, NetHeader.specAddress, alignedOf]) rfl rfl (by omega) h.v6
      (r.v6.val.length + 128) h6 (by omega) as ⟨v1, hv1, hl1⟩
    refine ⟨⟨?_, ?_, hvalid⟩, hadd, by simp, hl1⟩
    · simp only; rw [hR]
      exact inv_other false _ _ _ h.v4 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
    · simp only; rw [hR]; exact hv1

/-- The lookup answers the spec's route over the routes added, in order. -/
theorem port_for_route (r : fictionet_network.lookup.Routing) (h : Answers r) (wanted : fictionet_core.addresses.Address) :
    fictionet_network.lookup.Routing.port_for r wanted ⦃ p => p.map (·.val) =
      NetworkSpec.route (r.added.val.map specRoute) (NetHeader.specAddress wanted) ⦄ := by
  apply WP.spec_mono (port_for_spec r wanted h.v4.wf h.v6.wf)
  intro p hp
  have hR : ∀ q ∈ r.added.val.map specRoute, q.network.Valid := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨e, he, rfl⟩ := hq
    exact h.valid e he
  cases wanted with
  | V4 v =>
    have ha : (NetHeader.specAddress (.V4 v)).Valid := by
      simp only [NetHeader.specAddress, NetworkSpec.Address.Valid, NetworkSpec.Address.value,
        NetworkSpec.Address.width]
      have := v.hBounds; simp_all
    rw [hp, ← deepest_route]
    exact best_deepest false _ _ h.v4 (NetHeader.specAddress (.V4 v))
      (firstAt_spec false _ _ ha rfl hR) 32
  | V6 v =>
    have ha : (NetHeader.specAddress (.V6 v)).Valid := by
      simp only [NetHeader.specAddress, NetworkSpec.Address.Valid, NetworkSpec.Address.value,
        NetworkSpec.Address.width]
      have := v.hBounds; simp_all
    rw [hp, ← deepest_route]
    exact best_deepest true _ _ h.v6 (NetHeader.specAddress (.V6 v))
      (firstAt_spec true _ _ ha rfl hR) 128

#print axioms grow_loop_spec
#print axioms grow_spec
#print axioms add_spec
#print axioms new_answers
#print axioms port_for_route
#print axioms prefix_new_spec

end NetLookupBuild

