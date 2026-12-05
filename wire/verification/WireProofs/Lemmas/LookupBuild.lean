module

public import WireProofs.Lemmas.Lookup
public import WireProofs.Lemmas.Basic
public import WireProofs.Lemmas.RouteFacts
public import WireProofs.Lemmas.Header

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
  wf : WellFormed nodes nodes.length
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

theorem inv_leaf (six : Bool) : Inv six [] [fictionet_network.lookup.Node.LEAF] := by
  have hc : ∀ n i, child [fictionet_network.lookup.Node.LEAF] n i = 0 := by
    intro n i
    rcases Nat.lt_or_ge n 1 with h | h
    · simp [child, show n = 0 by omega, fictionet_network.lookup.Node.LEAF, Array.repeat]
      rcases i with _ | _ | i <;> simp
    · exact child_out _ _ _ (by simpa using h)
  have hw : ∀ x d, walk [fictionet_network.lookup.Node.LEAF] x d = if d = 0 then some 0 else none := by
    intro x d
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [walk, ih, hc]
      split <;> simp
  have leaf_wf : WellFormed [fictionet_network.lookup.Node.LEAF] 1 := by
    refine ⟨by simp, by simp, fun n b hn => ?_⟩
    rw [hc]
    omega
  refine ⟨leaf_wf, ?_, ?_, ?_⟩
  · intro x y d e n h1 h2
    rw [hw] at h1 h2
    split at h1 <;> split at h2 <;> simp_all [Agree]
  · intro x d n h
    rw [hw] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp [portAt, fictionet_network.lookup.Node.LEAF, firstAt]
    · cases h
  · intro x d _ r hr
    cases hr

/-! ## Adding a fresh node on the path -/

/-- The tree after `grow_loop` hangs a fresh leaf `f` (the old length) under
node `m`, after bit `s`. -/
theorem walk_edge (nodes nodes' : List Node) (y at' m s : Nat) (hw : WellFormed nodes nodes.length)
    (hu : ∀ x y d e n, walk nodes x d = some n → walk nodes y e = some n → d = e ∧ Agree x y d)
    (hm : walk nodes y at' = some m) (hs : s = bitOf y at') (hc0 : child nodes m s = 0)
    (hchild : ∀ n i, child nodes' n i = if n = m ∧ i = s then nodes.length else child nodes n i) :
    ∀ x d, walk nodes' x d =
      if d = at' + 1 ∧ Agree x y (at' + 1) then some nodes.length else walk nodes x d := by
  have hmlt := walk_lt y hw _ _ hm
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
        have hnlt := walk_lt x hw _ _ hwx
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
  have hmlt := walk_lt y inv.wf _ _ hm
  have hnone : walk nodes y (at' + 1) = none := by simp [walk, hm, ← hs, hc0]
  refine ⟨⟨⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro n i hn
    rw [hchild]
    split
    · omega
    · rcases Nat.lt_or_ge n nodes.length with h | h
      · have := inv.wf.2.2 n i h; omega
      · rw [child_out _ _ _ h]; omega
  · intro x z d e n h1 h2
    rw [hW] at h1 h2
    split at h1 <;> split at h2
    · rename_i hx hz
      simp only [Option.some.injEq] at h1 h2
      exact ⟨by omega, agree_trans hx.2 (agree_symm hz.2) |> fun h => agree_mono h (by omega)⟩
    · simp only [Option.some.injEq] at h1
      subst h1
      exact absurd (walk_lt z inv.wf _ _ h2) (by omega)
    · simp only [Option.some.injEq] at h2
      subst h2
      exact absurd (walk_lt x inv.wf _ _ h1) (by omega)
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
  refine ⟨⟨by rw [hlen]; exact inv.wf.1, by omega, fun n i hn => by
      rw [hchild, hlen]; exact inv.wf.2.2 n i (by omega)⟩, ?_, ?_, ?_⟩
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


/-! ## The tree in its memory

A tree is the first `len` nodes of its memory (`tree nodes len`). The rows
after it are the caller's and are never read: every walk stays inside the
tree. -/

/-- The first `len` nodes of the memory. -/
def tree (nodes : List Node) (len : Nat) : List Node := nodes.take len

theorem child_tree {nodes : List Node} {len n : Nat} (h : n < len) (b : Nat) :
    child (tree nodes len) n b = child nodes n b := by
  simp [tree, child, h]

theorem portAt_tree {nodes : List Node} {len n : Nat} (h : n < len) :
    portAt (tree nodes len) n = portAt nodes n := by
  simp [tree, portAt, h]

theorem walk_tree {nodes : List Node} {len : Nat} (hw : WellFormed (tree nodes len) len) (x : Nat) :
    ∀ d, walk nodes x d = walk (tree nodes len) x d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [walk, walk, ih]
    cases hwd : walk (tree nodes len) x d with
    | none => rfl
    | some n => simp only [Option.bind_some, child_tree (walk_lt x hw _ _ hwd)]

theorem best_tree {nodes : List Node} {len : Nat} (hw : WellFormed (tree nodes len) len) (x : Nat) :
    ∀ w, best nodes x w = best (tree nodes len) x w := by
  intro w
  induction w with
  | zero => simp only [best]; rw [portAt_tree hw.1]
  | succ w ih =>
    simp only [best]
    rw [walk_tree hw x (w + 1)]
    cases hwd : walk (tree nodes len) x (w + 1) with
    | none => simp only; exact ih
    | some n =>
      simp only
      rw [portAt_tree (walk_lt x hw _ _ hwd), ih]

/-- A tree well formed as a list is well formed in its memory. -/
theorem wf_of_tree {nodes : List Node} {len : Nat} (hw : WellFormed (tree nodes len) len) :
    WellFormed nodes len := by
  refine ⟨hw.1, ?_, fun n b hn => ?_⟩
  · have := hw.2.1; simp [tree] at this; omega
  · rw [← child_tree hn]; exact hw.2.2 n b hn

theorem tree_length {nodes : List Node} {len : Nat} (h : len ≤ nodes.length) :
    (tree nodes len).length = len := by
  simp [tree]; omega

/-- Hanging a fresh leaf in row `fresh` and pointing node `m` at it is, on the
tree, the old tree with the leaf appended and `m` changed. -/
theorem tree_edge (L : List Node) (fresh m : Nat) (v : Node) (hm : m < fresh) (hf : fresh < L.length) :
    tree ((L.set fresh fictionet_network.lookup.Node.LEAF).set m v) (fresh + 1) =
      (tree L fresh ++ [fictionet_network.lookup.Node.LEAF]).set m v := by
  apply List.ext_getElem?
  intro i
  simp only [tree, List.getElem?_take, List.getElem?_set, List.getElem?_append, List.length_set,
    List.length_take, List.length_append, List.length_singleton]
  by_cases him : m = i
  · subst him
    simp [show m < L.length by omega, Nat.min_eq_left (Nat.le_of_lt hf),
      show m < fresh + 1 by omega]
  · by_cases hif : i = fresh
    · subst hif
      simp [him, hf, Nat.min_eq_left (Nat.le_of_lt hf)]
    · by_cases hil : i < fresh
      · simp [him, hil, show i < fresh + 1 by omega, Nat.min_eq_left (Nat.le_of_lt hf),
          Ne.symm hif]
      · simp [him, hil, show ¬ i < fresh + 1 by omega, Nat.min_eq_left (Nat.le_of_lt hf)]
        omega

/-- The pure step of `grow_loop` that hangs a fresh leaf under node `m`. -/
theorem inv_grow_edge (six : Bool) (R : List Route) (T : List Node) (y at' m s : Nat)
    (n : Node) (a : Array Usize 2#usize) (f : Usize)
    (inv : Inv six R T) (hm : walk T y at' = some m) (hs : s = bitOf y at') (hs2 : s < 2)
    (hn : T[m]? = some n) (hc0 : child T m s = 0) (hf : f.val = T.length)
    (ha : a.val = n.next.val.set s f) :
    Inv six R ((T ++ [fictionet_network.lookup.Node.LEAF]).set m { n with next := a }) ∧
      walk ((T ++ [fictionet_network.lookup.Node.LEAF]).set m { n with next := a }) y (at' + 1) =
        some T.length := by
  have hmlt := walk_lt y inv.wf _ _ hm
  have hlt : m < (T ++ [fictionet_network.lookup.Node.LEAF]).length := by simp; omega
  have hchild' : ∀ k i, child ((T ++ [fictionet_network.lookup.Node.LEAF]).set m { n with next := a }) k i =
      if k = m ∧ i = s then T.length else child T k i := by
    intro k i
    by_cases hk : k = m
    · subst hk
      simp only [child, List.getElem?_set_self hlt, ha, true_and, hn]
      by_cases hi : i = s
      · subst hi
        simp [List.getElem?_set_self (show i < n.next.val.length by simp; omega), hf]
      · rw [iteF hi]
        simp [List.getElem?_set_ne (Ne.symm hi)]
    · rw [iteF (fun h => hk h.1)]
      simp only [child, List.getElem?_set_ne (Ne.symm hk)]
      rcases Nat.lt_or_ge k T.length with hl | hl
      · rw [List.getElem?_append_left hl]
      · rw [List.getElem?_append_right hl, List.getElem?_eq_none hl]
        rcases Nat.lt_or_ge k (T.length + 1) with hl2 | hl2
        · simp [show k - T.length = 0 by omega, fictionet_network.lookup.Node.LEAF, Array.repeat]
          rcases i with _ | _ | i <;> simp
        · simp [List.getElem?_eq_none (show [fictionet_network.lookup.Node.LEAF].length ≤ k - T.length by
            simp; omega)]
  have hport' : ∀ k, portAt ((T ++ [fictionet_network.lookup.Node.LEAF]).set m { n with next := a }) k =
      portAt T k := by
    intro k
    by_cases hk : k = m
    · subst hk
      simp [portAt, List.getElem?_set_self hlt, hn]
    · simp only [portAt, List.getElem?_set_ne (Ne.symm hk)]
      rcases Nat.lt_or_ge k T.length with hl | hl
      · rw [List.getElem?_append_left hl]
      · rw [List.getElem?_append_right hl, List.getElem?_eq_none hl]
        rcases Nat.lt_or_ge k (T.length + 1) with hl2 | hl2
        · simp [show k - T.length = 0 by omega, fictionet_network.lookup.Node.LEAF]
        · simp [List.getElem?_eq_none (show [fictionet_network.lookup.Node.LEAF].length ≤ k - T.length by
            simp; omega)]
  exact inv_edge six R T _ y at' m s inv hm hs hc0 (by simp) hchild' hport'

/-! ## What a path lacks -/

/-- How many nodes the path of the first `len` bits of `x` lacks in `T`,
from depth `at'` on: none once the path is in the tree, else every depth
from where it leaves. -/
def need (T : List Node) (x len : Nat) (at' : Nat) : Nat :=
  if at' < len then
    if walk T x (at' + 1) = none then len - at' else need T x len (at' + 1)
  else 0
termination_by len - at'

theorem need_le (T : List Node) (x len : Nat) : ∀ at', need T x len at' ≤ len - at' := by
  intro at'
  induction h : len - at' using Nat.strong_induction_on generalizing at' with
  | _ k ih =>
    rw [need]
    split
    · split
      · omega
      · have := ih (len - (at' + 1)) (by omega) (at' + 1) rfl
        omega
    · omega

/-! ## The translated build functions -/

/-- The translation's route as the spec's. -/
def specRoute (e : fictionet_core.addresses.Prefix × Usize) : Route :=
  ⟨⟨NetHeader.specAddress e.1.address, e.1.length.val⟩, e.2.val⟩

theorem cast_u8_u32 (v : U8) : (UScalar.cast UScalarTy.U32 v).val = v.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := v.hBounds; simp_all; omega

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
        r.1.val.length = nodes.val.length ∧ r.2.2.val ≤ r.1.val.length ∧
        fresh.val ≤ r.2.2.val ∧ r.2.2.val ≤ fresh.val + (length.val - at'.val) ∧
        Inv six R (tree r.1.val r.2.2.val) ∧
        walk (tree r.1.val r.2.2.val) aligned.val length.val = some r.2.1.val ⦄ := by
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
    rw [← he]
    exact ⟨by simp, hfr, Nat.le_refl _, by omega, inv, hwalk⟩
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
      intro r ⟨r1, r2, r3, r4, r5, r6⟩
      exact ⟨r1.trans hlen1, r2, by omega, by omega, r5, r6⟩
    · have hz : c.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [h0, ↓reduceIte]
      step as ⟨at1, hat1⟩
      have hneed : need (tree nodes.val fresh.val) aligned.val length.val at'.val =
          need (tree nodes.val fresh.val) aligned.val length.val at1.val := by
        rw [need, iteT (by omega), iteF (by rw [hstep, iteF hz]; simp), hat1]
      apply WP.spec_mono (ih nodes c at1 fresh (by omega) (by omega) hfr inv
        (by rw [hat1, hstep, iteF hz]) (by rw [← hneed]; exact hroom))
      intro r ⟨r1, r2, r3, r4, r5, r6⟩
      exact ⟨r1, r2, r3, by omega, r5, r6⟩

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

/-- The tree after setting a node's port inside it. -/
theorem tree_setPort (l : List Node) (len m : Nat) (v : Node) :
    tree (l.set m v) len = (tree l len).set m v := by
  simp [tree, List.take_set]

theorem alignedOf_spec (a : fictionet_core.addresses.Address) :
    alignedOf (NetHeader.specAddress a) = NetLookup.aligned a := by
  cases a <;> rfl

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
      | some fresh => len.val ≤ fresh.val ∧ fresh.val ≤ len.val + p.length.val ∧
          fresh.val ≤ res.2.val.length ∧ Inv six (R ++ [r]) (tree res.2.val fresh.val) ⦄ := by
  unfold fictionet_network.lookup.grow
  simp only [fictionet_core.addresses.Prefix.impl.address, fictionet_core.addresses.Prefix.impl.length,
    bind_ok]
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
    step with grow_loop_spec six R bits p.length hlen _ nodes 0#usize 0#u32 len rfl (by simp) hle inv
      (by simp [walk]) (by simp; omega) as ⟨nodes1, node, fresh, h1, h2, h3, h4, h5, h6⟩
    have hT1 := tree_length h2
    have hw1 : WellFormed (tree nodes1.val fresh.val) fresh.val := by have := h5.wf; rwa [hT1] at this
    have hnode := walk_lt bits.val hw1 _ _ h6
    have hnode' : node.val < nodes1.val.length := by omega
    have hm : walk (tree nodes1.val fresh.val) (alignedOf r.network.address) r.network.length =
        some node.val := by
      rw [hal, hrl, ← hbits]; exact h6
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
      refine ⟨by rw [hv]; simp; exact h1, by omega, by omega, by rw [hv]; simp; omega, ?_⟩
      have hlt : node.val < (tree nodes1.val fresh.val).length := by omega
      have hsame : (tree nodes1.val fresh.val)[node.val] = nodes1.val[node.val] := by
        simp [tree]
      rw [hv, tree_setPort, ← hsame]
      refine inv_mark six R r (tree nodes1.val fresh.val) _ node.val h5 hfam hm (by simp)
        (fun n i => child_setPort _ _ n i hlt _) (fun m => ?_)
      rw [portAt_setPort _ _ _ hlt]
      by_cases hmn : m = node.val
      · subst hmn
        simp [portAt, hTnode, List.getElem?_eq_getElem hnode', ← hn, hp, hrp]
      · rw [iteF hmn, iteF hmn]
    | some q =>
      simp only [spec_ok]
      refine ⟨h1, by omega, by omega, h2, ?_⟩
      refine inv_mark six R r (tree nodes1.val fresh.val) _ node.val h5 hfam hm rfl (fun _ _ => rfl)
        (fun m => ?_)
      by_cases hmn : m = node.val
      · subst hmn
        simp [portAt, hTnode, List.getElem?_eq_getElem hnode', ← hn, hp]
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
  | V4 v => have := (core.num.U32.from_be_bytes v).hBounds; simp_all [specRoute, NetHeader.specAddress, NetworkSpec.Address.Valid,
      NetworkSpec.Address.value, NetworkSpec.Address.width]
  | V6 v => have := (core.num.U128.from_be_bytes v).hBounds; simp_all [specRoute, NetHeader.specAddress, NetworkSpec.Address.Valid,
      NetworkSpec.Address.value, NetworkSpec.Address.width]

/-! ## The routing table -/

/-- The routes added, in order: the first `added` rows of the routes' memory. -/
def addedOf (r : NetLookup.Routing) : List (fictionet_core.addresses.Prefix × Usize) :=
  r.routes.val.take r.added.val

/-- The trees, inside their memory, answer for the routes added, in order,
and every route added is a valid prefix. -/
structure Answers (r : NetLookup.Routing) : Prop where
  added : r.added.val ≤ r.routes.val.length
  v4_len : r.v4_len.val ≤ r.v4.val.length
  v6_len : r.v6_len.val ≤ r.v6.val.length
  v4 : Inv false ((addedOf r).map specRoute) (tree r.v4.val r.v4_len.val)
  v6 : Inv true ((addedOf r).map specRoute) (tree r.v6.val r.v6_len.val)
  valid : ∀ e ∈ addedOf r, (specRoute e).network.Valid

theorem tree_leaf (nodes : List Node) (h : 0 < nodes.length) :
    tree (nodes.set 0 fictionet_network.lookup.Node.LEAF) 1 = [fictionet_network.lookup.Node.LEAF] := by
  cases nodes with
  | nil => simp at h
  | cons x xs => simp [tree]

/-- `Routing::new` refuses memory with no row for a tree's root, and
otherwise has no routes and two trees of one leaf each. -/
theorem new_spec (routes : Slice (fictionet_core.addresses.Prefix × Usize)) (v4 v6 : Slice Node) :
    fictionet_network.lookup.Routing.new (asRef _) (asMut _) (asRef _) (asMut _) routes v4 v6 ⦃ res =>
      (res.isSome ↔ 0 < v4.val.length ∧ 0 < v6.val.length) ∧
      ∀ r, res = some r → Answers r ∧ addedOf r = [] ∧ r.routes = routes ∧
        r.v4.val.length = v4.val.length ∧ r.v6.val.length = v6.val.length ∧
        r.v4_len.val = 1 ∧ r.v6_len.val = 1 ⦄ := by
  unfold fictionet_network.lookup.Routing.new
  simp only [asMut_ok, bind_ok, core.slice.Slice.is_empty, uncurry_apply_pair]
  by_cases h4 : v4.val.length = 0
  · simp only [Slice.length, h4, decide_true, ↓reduceIte, spec_ok]
    exact ⟨by simp, fun r e => by cases e⟩
  · simp only [Slice.length, h4, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [index_mut_eq v4 0#usize (by simp; omega)]
    simp only [bind_ok, uncurry_apply_pair]
    by_cases h6 : v6.val.length = 0
    · simp only [h6, decide_true, ↓reduceIte, spec_ok]
      exact ⟨by simp, fun r e => by cases e⟩
    · simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨v62, hv62⟩
      refine ⟨by simp; omega, fun r e => ?_⟩
      cases e
      subst hv62
      have t4 : tree (v4.val.set (0#usize).val fictionet_network.lookup.Node.LEAF) (1#usize).val =
          [fictionet_network.lookup.Node.LEAF] := tree_leaf v4.val (by omega)
      have t6 : tree (v6.val.set (0#usize).val fictionet_network.lookup.Node.LEAF) (1#usize).val =
          [fictionet_network.lookup.Node.LEAF] := tree_leaf v6.val (by omega)
      refine ⟨⟨by simp, by simp [Slice.set_val_eq]; omega, by simp [Slice.set_val_eq]; omega,
        ?_, ?_, by simp [addedOf]⟩, by simp [addedOf], rfl, by simp [Slice.set_val_eq],
        by simp [Slice.set_val_eq], rfl, rfl⟩
      · simp only [Slice.set_val_eq]; rw [t4]; simpa [addedOf] using inv_leaf false
      · simp only [Slice.set_val_eq]; rw [t6]; simpa [addedOf] using inv_leaf true

theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take, List.getElem?_set, List.getElem?_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt h)]
  by_cases hj : j < i
  · simp [hj, show j < i + 1 by omega, show i ≠ j by omega]
  · by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hj, show ¬ j < i + 1 by omega]
      omega

/-- `add` appends the route and grows its family's tree. It refuses, changing
nothing, only when the memory has no row for the route or the nodes its
prefix adds: with a row for the route and room for a whole prefix in each
tree it never refuses. -/
theorem add_spec (r : NetLookup.Routing) (h : Answers r) (p : fictionet_core.addresses.Prefix)
    (port : Usize) (hp : (specRoute (p, port)).network.Valid) :
    fictionet_network.lookup.Routing.add (asRef _) (asMut _) (asRef _) (asMut _) r p port ⦃ res =>
      (res.1 = false → res.2 = r) ∧
      (res.1 = true → Answers res.2 ∧ addedOf res.2 = addedOf r ++ [(p, port)] ∧
        res.2.routes.val.length = r.routes.val.length ∧ res.2.v4.val.length = r.v4.val.length ∧
        res.2.v6.val.length = r.v6.val.length ∧
        res.2.v4_len.val ≤ r.v4_len.val +
          (if Fam false (NetHeader.specAddress p.address) then 32 else 0) ∧
        res.2.v6_len.val ≤ r.v6_len.val +
          (if Fam true (NetHeader.specAddress p.address) then 128 else 0)) ∧
      (r.added.val < r.routes.val.length →
        (Fam false (NetHeader.specAddress p.address) → r.v4_len.val + 32 ≤ r.v4.val.length) →
        (Fam true (NetHeader.specAddress p.address) → r.v6_len.val + 128 ≤ r.v6.val.length) →
        res.1 = true) ⦄ := by
  unfold fictionet_network.lookup.Routing.add
  simp only [asMut_ok, bind_ok, fictionet_core.addresses.Prefix.impl.address, uncurry_apply_pair]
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
    obtain ⟨_, hplen⟩ := hp
    have hvalid : ∀ e ∈ addedOf r ++ [(p, port)], (specRoute e).network.Valid := by
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · exact h.valid e he
      · subst he; exact ⟨by assumption, hplen⟩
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
        obtain ⟨g1, g2, g3, g4⟩ := hg
        step as ⟨routes2, hroutes2⟩
        step as ⟨added1, hadded1⟩
        refine ⟨by simp, ?_, by simp⟩
        try intro _
        have hadd : addedOf ⟨routes2, added1, nodes, len, r.v6, r.v6_len⟩ = addedOf r ++ [(p, port)] := by
          simp only [addedOf, hroutes2, Slice.set_val_eq, hadded1]
          exact take_set_succ _ _ _ hroom'
        refine ⟨⟨by rw [hadded1, hroutes2]; simp [Slice.set_val_eq]; omega, g3, h.v6_len, ?_, ?_, ?_⟩,
          hadd, by rw [hroutes2]; simp [Slice.set_val_eq], hl,
          by simp [NetHeader.specAddress, Fam]; omega,
          by simp [NetHeader.specAddress, Fam]⟩
        · simp only; rw [hadd, List.map_append]; exact g4
        · simp only; rw [hadd, List.map_append]
          exact inv_other true _ _ _ h.v6 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
        · rw [hadd]; exact hvalid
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
        obtain ⟨g1, g2, g3, g4⟩ := hg
        step as ⟨routes2, hroutes2⟩
        step as ⟨added1, hadded1⟩
        refine ⟨by simp, ?_, by simp⟩
        try intro _
        have hadd : addedOf ⟨routes2, added1, r.v4, r.v4_len, nodes, len⟩ = addedOf r ++ [(p, port)] := by
          simp only [addedOf, hroutes2, Slice.set_val_eq, hadded1]
          exact take_set_succ _ _ _ hroom'
        refine ⟨⟨by rw [hadded1, hroutes2]; simp [Slice.set_val_eq]; omega, h.v4_len, g3, ?_, ?_, ?_⟩,
          hadd, by rw [hroutes2]; simp [Slice.set_val_eq], hl,
          by simp [NetHeader.specAddress, Fam],
          by simp [NetHeader.specAddress, Fam]; omega⟩
        · simp only; rw [hadd, List.map_append]
          exact inv_other false _ _ _ h.v4 (by simp [specRoute, hpa, NetHeader.specAddress, Fam])
        · simp only; rw [hadd, List.map_append]; exact g4
        · rw [hadd]; exact hvalid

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

#print axioms missing_spec
#print axioms grow_loop_spec
#print axioms grow_spec
#print axioms add_spec
#print axioms new_spec
#print axioms port_for_route
#print axioms prefix_new_spec

end NetLookupBuild
