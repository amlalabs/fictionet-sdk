module

public import WireProofs.Effect.Lookup.Find
public import WireProofs.Lemmas.Basic
public import WireProofs.Lemmas.RouteFacts
public import WireProofs.Lemmas.Header

@[expose] public section

/-! # Pure route-tree build invariants and lemmas

Pure tree definitions, invariants (`Inv`, `Answers`), and pure tree-growth
lemmas for the build side of `crates/wire/src/lookup.rs`. Effect lemmas for
the translated build functions are in `WireProofs.Effect.Lookup.Grow` and
`WireProofs.Effect.Lookup.Routing`.
-/

open Aeneas Aeneas.Std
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

theorem inv_leaf (six : Bool) : Inv six [] [fictionet_wire.lookup.Node.LEAF] := by
  have hc : ∀ n i, child [fictionet_wire.lookup.Node.LEAF] n i = 0 := by
    intro n i
    rcases Nat.lt_or_ge n 1 with h | h
    · simp only [child, show n = 0 by omega, List.getElem?_cons_zero, leaf_next_get]
    · exact child_out _ _ _ (by simpa using h)
  have hw : ∀ x d, walk [fictionet_wire.lookup.Node.LEAF] x d = if d = 0 then some 0 else none := by
    intro x d
    induction d with
    | zero => rfl
    | succ d ih =>
      simp only [walk, ih, hc]
      split <;> simp
  have leaf_wf : WellFormed [fictionet_wire.lookup.Node.LEAF] 1 := by
    refine ⟨by simp, by simp, fun n b hn => ?_⟩
    rw [hc]
    omega
  exact
    { wf := leaf_wf
      unique := fun x y d e n h1 h2 => by
        rw [hw] at h1 h2
        split at h1 <;> split at h2 <;> simp_all [Agree]
      port := fun x d n h => by
        rw [hw] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          simp [portAt, leaf_port_eq, firstAt]
        · cases h
      gap := fun _ _ _ _ hr => by cases hr }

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
  have hinv : Inv six R nodes' :=
    { wf := ⟨by omega, by omega, fun n i hn => by
        rw [hchild]
        split
        · omega
        · rcases Nat.lt_or_ge n nodes.length with h | h
          · have := inv.wf.2.2 n i h; omega
          · rw [child_out _ _ _ h]; omega⟩
      unique := fun x z d e n h1 h2 => by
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
      port := fun x d n h => by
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
      gap := fun x d h => by
        rw [hW] at h
        split at h
        · cases h
        · exact inv.gap x d h }
  exact ⟨hinv, by rw [hW, iteT ⟨rfl, agree_refl _ _⟩]⟩

/-! ## Marking the last node of a route -/

theorem inv_mark (six : Bool) (R : List Route) (r : Route) (nodes nodes' : List Node) (m : Nat)
    (inv : Inv six R nodes) (hfam : Fam six r.network.address = true)
    (hm : walk nodes (alignedOf r.network.address) r.network.length = some m)
    (hlen : nodes'.length = nodes.length)
    (hchild : ∀ n i, child nodes' n i = child nodes n i)
    (hport : ∀ n, portAt nodes' n = if n = m then (portAt nodes m).or (some r.port) else portAt nodes n) :
    Inv six (R ++ [r]) nodes' := by
  have hW := walk_ext nodes' nodes hchild
  exact
    { wf := ⟨by rw [hlen]; exact inv.wf.1, by omega, fun n i hn => by
        rw [hchild, hlen]; exact inv.wf.2.2 n i (by omega)⟩
      unique := fun x z d e n h1 h2 => by
        rw [hW] at h1 h2
        exact inv.unique x z d e n h1 h2
      port := fun x d n h => by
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
      gap := fun x d h => by
        rw [hW] at h
        intro q hq hf hd
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | hq
        · exact inv.gap x d h q hq hf hd
        · subst hq
          intro hag
          rw [walk_congr nodes x _ _ (agree_symm hag)] at h
          exact walk_prefix nodes _ _ d m hm hd h }

/-- A route of the other family leaves a tree's answers as they were. -/
theorem inv_other (six : Bool) (R : List Route) (r : Route) (nodes : List Node)
    (inv : Inv six R nodes) (hfam : Fam six r.network.address = false) :
    Inv six (R ++ [r]) nodes :=
  { wf := inv.wf
    unique := inv.unique
    port := fun x d n h => by
      rw [firstAt_append, inv.port x d n h]
      simp [hfam]
    gap := fun x d h q hq hf => by
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | hq
      · exact inv.gap x d h q hq hf
      · subst hq; rw [hfam] at hf; cases hf }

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

/-! ## The tree in its memory -/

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
    tree ((L.set fresh fictionet_wire.lookup.Node.LEAF).set m v) (fresh + 1) =
      (tree L fresh ++ [fictionet_wire.lookup.Node.LEAF]).set m v := by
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
    Inv six R ((T ++ [fictionet_wire.lookup.Node.LEAF]).set m { n with next := a }) ∧
      walk ((T ++ [fictionet_wire.lookup.Node.LEAF]).set m { n with next := a }) y (at' + 1) =
        some T.length := by
  have hmlt := walk_lt y inv.wf _ _ hm
  have hlt : m < (T ++ [fictionet_wire.lookup.Node.LEAF]).length := by simp; omega
  have hchild' : ∀ k i, child ((T ++ [fictionet_wire.lookup.Node.LEAF]).set m { n with next := a }) k i =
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
        · simp only [show k - T.length = 0 by omega, List.getElem?_cons_zero, leaf_next_get]
        · simp [List.getElem?_eq_none (show [fictionet_wire.lookup.Node.LEAF].length ≤ k - T.length by
            simp; omega)]
  have hport' : ∀ k, portAt ((T ++ [fictionet_wire.lookup.Node.LEAF]).set m { n with next := a }) k =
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
        · simp only [show k - T.length = 0 by omega, List.getElem?_cons_zero, Option.bind_some,
            Option.bind_none, leaf_port_eq, Option.map_none]
        · simp [List.getElem?_eq_none (show [fictionet_wire.lookup.Node.LEAF].length ≤ k - T.length by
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

/-! ## Pure route helpers and postcondition structures -/

/-- The translation's route as the spec's. -/
def specRoute (e : fictionet_core.addresses.Cidr × Usize) : Route :=
  ⟨⟨NetHeader.specAddress e.1.address, e.1.length.val⟩, e.2.val⟩

theorem cast_u8_u32 (v : U8) : (UScalar.cast UScalarTy.U32 v).val = v.val := by
  rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := v.hBounds; simp_all; omega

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

/-- The trees, inside their memory, answer for the routes `rs`, in order, and
every one of them is a valid prefix. -/
structure Answers (r : NetLookup.Routing) (rs : List (fictionet_core.addresses.Cidr × Usize)) :
    Prop where
  v4_len : r.v4_len.val ≤ r.v4.val.length
  v6_len : r.v6_len.val ≤ r.v6.val.length
  v4 : Inv false (rs.map specRoute) (tree r.v4.val r.v4_len.val)
  v6 : Inv true (rs.map specRoute) (tree r.v6.val r.v6_len.val)
  valid : ∀ e ∈ rs, (specRoute e).network.Valid

/-- How many routes are of the family `six` names (IPv6 when true). -/
def routesOf (six : Bool) (rs : List Route) : Nat :=
  (rs.filter (fun r => Fam six r.network.address)).length

theorem routesOf_append (six : Bool) (rs : List Route) (r : Route) :
    routesOf six (rs ++ [r]) = routesOf six rs + if Fam six r.network.address then 1 else 0 := by
  unfold routesOf
  rw [List.filter_append, List.length_append]
  split <;> simp_all

/-- One more of the routes counts for its family. -/
theorem routesOf_take_succ (six : Bool) (rs : List (addresses.Cidr × Usize)) (i : Nat)
    (h : i < rs.length) :
    routesOf six ((rs.map specRoute).take (i + 1)) = routesOf six ((rs.map specRoute).take i) +
      if Fam six (specRoute rs[i]).network.address then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), routesOf_append, List.getElem_map]

/-- The first routes are no more than all of them. -/
theorem routesOf_take (six : Bool) (rs : List Route) (n : Nat) :
    routesOf six (rs.take n) ≤ routesOf six rs :=
  ((List.take_sublist n rs).filter _).length_le

theorem tree_leaf (nodes : List Node) (h : 0 < nodes.length) :
    tree (nodes.set 0 fictionet_wire.lookup.Node.LEAF) 1 = [fictionet_wire.lookup.Node.LEAF] := by
  cases nodes with
  | nil => simp at h
  | cons x xs => simp [tree]

/-- Postcondition of `grow_loop`. -/
structure GrowLoopPost (six : Bool) (R : List Route) (nodes : Slice Node) (aligned : U128)
    (length : U8) (at' : U32) (fresh : Usize) (nodes' : Slice Node) (node' fresh' : Usize) : Prop where
  nodes_len : nodes'.val.length = nodes.val.length
  fresh_le_nodes : fresh'.val ≤ nodes'.val.length
  fresh_ge : fresh.val ≤ fresh'.val
  fresh_le_bound : fresh'.val ≤ fresh.val + (length.val - at'.val)
  inv : Inv six R (tree nodes'.val fresh'.val)
  walk_eq : walk (tree nodes'.val fresh'.val) aligned.val length.val = some node'.val

/-- Postcondition of `grow` when a new tree length is returned. -/
structure GrowOk (six : Bool) (R : List Route) (len : Usize) (p : fictionet_core.addresses.Cidr)
    (r : Route) (nodes' : Slice Node) (fresh : Usize) : Prop where
  fresh_ge : len.val ≤ fresh.val
  fresh_le_bound : fresh.val ≤ len.val + p.length.val
  fresh_le_nodes : fresh.val ≤ nodes'.val.length
  inv : Inv six (R ++ [r]) (tree nodes'.val fresh.val)

/-- The room a route of `p`'s family needs in each tree's memory. -/
def RouteRoom (r : NetLookup.Routing) (p : fictionet_core.addresses.Cidr) : Prop :=
  (Fam false (NetHeader.specAddress p.address) → r.v4_len.val + 32 ≤ r.v4.val.length) ∧
    (Fam true (NetHeader.specAddress p.address) → r.v6_len.val + 128 ≤ r.v6.val.length)

/-- Postcondition of `Routing::add` with room: the route is answered for, the
trees grow by no more than its family's width, and the memory stays. -/
structure RoutingAddPost (r : NetLookup.Routing)
    (rs : List (fictionet_core.addresses.Cidr × Usize)) (p : fictionet_core.addresses.Cidr)
    (port : Usize) (r' : NetLookup.Routing) : Prop where
  answers : Answers r' (rs ++ [(p, port)])
  routes_eq : r'.routes = r.routes
  v4_cap : r'.v4.val.length = r.v4.val.length
  v6_cap : r'.v6.val.length = r.v6.val.length
  v4_len_le : r'.v4_len.val ≤ r.v4_len.val +
    32 * if Fam false (specRoute (p, port)).network.address then 1 else 0
  v6_len_le : r'.v6_len.val ≤ r.v6_len.val +
    128 * if Fam true (specRoute (p, port)).network.address then 1 else 0

/-- The lookup of the routes `routes` over node memory `v4` and `v6`. -/
structure RoutingPost (routes : Slice (fictionet_core.addresses.Cidr × Usize))
    (v4 v6 : Slice Node) (r : NetLookup.Routing) : Prop where
  answers : Answers r routes.val
  routes_eq : r.routes = routes
  v4_cap : r.v4.val.length = v4.val.length
  v6_cap : r.v6.val.length = v6.val.length

end NetLookupBuild
