module

public import NetBasics

@[expose] public section

/-! # The wake time

`Network::wake` answers the spec's `wake`: the earliest time at which a held
row can change. The spec folds over the held rows. A row with a due time
asks for that time, or now if it is overdue; a row a window holds asks for
the next start or stop of a window between its ports. The first part of this
file is about the spec alone: `wake` is the least of what the rows ask for,
and nothing when no row asks. The second part reads the same least time off
the machine's two `Ranked` heaps.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeFacts NetTimeline NetTimelineBuild
open NetHeap NetRanked NetModel NetBasics

namespace NetWake

/-! ## The spec's fold -/

section Spec

open NetworkSpec

/-- What one held row asks of `wake`. -/
def ask (c : Config) (now : Nat) (h : Held) : Option Nat :=
  match h.due with
  | some due => some (max now due)
  | none => nextBoundary (pairOf c.windows h.packet.source h.target) now

/-- `wake` is `sooner` folded over what the rows ask. -/
theorem wake_fold (s : State) :
    wake s = (s.held.map (ask s.config s.now)).foldl sooner none := by
  rw [List.foldl_map]
  rfl

theorem sooner_some {a b : Option Nat} {m : Nat} (h : sooner a b = some m) :
    a = some m ∨ b = some m := by
  cases a with
  | none => exact Or.inr (by simpa [sooner] using h)
  | some a =>
    cases b with
    | none => exact Or.inl (by simpa [sooner] using h)
    | some b =>
      simp only [sooner, Option.some.injEq] at h ⊢
      rcases Nat.le_total a b with le | le
      · rw [Nat.min_eq_left le] at h; exact Or.inl h
      · rw [Nat.min_eq_right le] at h; exact Or.inr h

theorem sooner_le {a b : Option Nat} {x : Nat} (h : a = some x ∨ b = some x) :
    ∃ m : Nat, sooner a b = some m ∧ m ≤ x := by
  cases a with
  | none =>
    cases b with
    | none => rcases h with h | h <;> cases h
    | some b =>
      rcases h with h | h
      · cases h
      · cases h; exact ⟨x, rfl, Nat.le_refl _⟩
  | some a =>
    cases b with
    | none =>
      rcases h with h | h
      · cases h; exact ⟨x, rfl, Nat.le_refl _⟩
      · cases h
    | some b =>
      refine ⟨min a b, rfl, ?_⟩
      simp only [Option.some.injEq] at h
      rcases h with h | h
      · rw [← h]; exact Nat.min_le_left a b
      · rw [← h]; exact Nat.min_le_right a b

/-- The fold answers one of the times it was given, and one no later than
any of them. -/
theorem fold_sooner (l : List (Option Nat)) : ∀ init : Option Nat,
    (∀ m : Nat, l.foldl sooner init = some m → init = some m ∨ some m ∈ l) ∧
    (∀ x : Nat, init = some x ∨ some x ∈ l →
      ∃ m : Nat, l.foldl sooner init = some m ∧ m ≤ x) := by
  induction l with
  | nil =>
    intro init
    refine ⟨fun m h => Or.inl h, fun x h => ?_⟩
    rcases h with h | h
    · exact ⟨x, h, Nat.le_refl _⟩
    · cases h
  | cons y l ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (sooner init y)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨fun m h => ?_, fun x h => ?_⟩
    · rcases h1 m h with h | h
      · rcases sooner_some h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rcases h with h | h | h
      · obtain ⟨m, e, le⟩ := sooner_le (b := y) (Or.inl h)
        obtain ⟨m', e', le'⟩ := h2 m (Or.inl e)
        exact ⟨m', e', Nat.le_trans le' le⟩
      · obtain ⟨m, e, le⟩ := sooner_le (a := init) (Or.inr h.symm)
        obtain ⟨m', e', le'⟩ := h2 m (Or.inl e)
        exact ⟨m', e', Nat.le_trans le' le⟩
      · exact h2 x (Or.inr h)

/-- `wake` in closed form: the least time a held row asks for, and nothing
when no row asks. Any answer with these two properties is `wake`. -/
theorem wake_eq (s : State) (w : Option Nat)
    (mem : ∀ m : Nat, w = some m → ∃ h ∈ s.held, ask s.config s.now h = some m)
    (least : ∀ h ∈ s.held, ∀ x : Nat, ask s.config s.now h = some x →
      ∃ m : Nat, w = some m ∧ m ≤ x) :
    w = wake s := by
  rw [wake_fold]
  obtain ⟨h1, h2⟩ := fold_sooner (s.held.map (ask s.config s.now)) none
  generalize (s.held.map (ask s.config s.now)).foldl sooner none = r at h1 h2
  cases w with
  | none =>
    cases r with
    | none => rfl
    | some m =>
      rcases h1 m rfl with h | h
      · cases h
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
        obtain ⟨m', hm', _⟩ := least x hx m e
        cases hm'
  | some m =>
    obtain ⟨x, hx, e⟩ := mem m rfl
    obtain ⟨m', hr, le⟩ := h2 m (Or.inr (List.mem_map.mpr ⟨x, hx, e⟩))
    subst hr
    rcases h1 m' rfl with h | h
    · cases h
    · obtain ⟨y, hy, e'⟩ := List.mem_map.mp h
      obtain ⟨m2, hm2, le2⟩ := least y hy m' e'
      cases hm2
      exact congrArg some (Nat.le_antisymm le2 le)

end Spec

/-! ## The machine's keys -/

section Keys

variable {c : NetworkSpec.Config} {m : fictionet_network.Network Packet} {s : NetworkSpec.State}

/-- A row with a due time: its link has a key, no later than the row's time. -/
theorem first_le (inv : Inv c m s) (bounded : NetworkSpec.Bounded s) (cfg : s.config = c)
    (h : NetworkSpec.Held) (hm : h ∈ s.held) (d : Nat) (hd : h.due = some d) :
    ∃ k, keyOf m.firsts h.target = some k ∧ k.val ≤ d := by
  have ht : h.target < m.lanes.val.length := by
    have := bounded.1 h hm
    rw [cfg] at this
    rw [inv.lanes_len]
    exact this
  have L := inv.lanes h.target ht
  have hmem : dueModel h ∈ (dueOf s h.target).map dueModel :=
    List.mem_map_of_mem (by simp [dueOf, hm, hd])
  obtain ⟨x, hx, ex⟩ := List.mem_map.mp (L.rows.mem_iff.mpr hmem)
  obtain ⟨i, hi, gi⟩ := (mem_contents _ _ x).mp hx
  obtain ⟨y, gy⟩ := Option.isSome_iff_exists.mp (L.heap.full 0 (by omega))
  have root := heap_root due_order L.heap i hi x y gi gy
  have first := L.first
  rw [gy] at first
  cases hk : keyOf m.firsts h.target with
  | none => rw [hk] at first; cases first
  | some k =>
    rw [hk] at first
    simp only [Option.map_some, Option.some.injEq] at first
    refine ⟨k, rfl, ?_⟩
    simp only [dueRow, dueModel, hd, Option.getD_some, Prod.mk.injEq] at ex
    simp only [dueLt, decide_eq_false_iff_not] at root
    omega

/-- A link's key is the due time of one of the rows. -/
theorem first_mem (inv : Inv c m s) (j : Nat) (k : U128) (hk : keyOf m.firsts j = some k) :
    ∃ h ∈ s.held, h.due = some k.val := by
  have hj : j < m.lanes.val.length := by
    rw [inv.lanes_len]
    apply Nat.lt_of_not_le
    intro hle
    rw [inv.firsts.links.key_out hle] at hk
    cases hk
  have L := inv.lanes j hj
  have first := L.first
  rw [hk] at first
  cases gy : get (m.lanes.val[j]).rows.val 0 with
  | none => rw [gy] at first; cases first
  | some y =>
    rw [gy] at first
    simp only [Option.map_some, Option.some.injEq] at first
    have h0 : 0 < (m.lanes.val[j]).scheduled.val := by
      apply Nat.lt_of_not_le
      intro hle
      rw [L.heap.vacant 0 hle] at gy
      cases gy
    have hy : y ∈ contents (m.lanes.val[j]).rows.val (m.lanes.val[j]).scheduled.val :=
      (mem_contents _ _ y).mpr ⟨0, h0, gy⟩
    obtain ⟨h, hh, eh⟩ := List.mem_map.mp (L.rows.mem_iff.mp (List.mem_map_of_mem hy))
    simp only [dueOf, List.mem_filter, Bool.and_eq_true] at hh
    obtain ⟨hm, _, hsome⟩ := hh
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨h, hm, ?_⟩
    simp only [dueRow, dueModel, hd, Option.getD_some, Prod.mk.injEq] at eh
    obtain ⟨_, _, ed, _⟩ := eh
    rw [hd, ed, first]

/-- A row a window holds: the pair of its ports has the key the row asks for. -/
theorem edge_of_row (inv : Inv c m s) (r : NetReach.Reach c s)
    (h : NetworkSpec.Held) (hm : h ∈ s.held) (hd : h.due = none) :
    ∃ j, (keyOf m.edges j).map (·.val) =
      nextBoundary (pairOf c.windows h.packet.source h.target) s.now := by
  have hold := NetReach.settled r h hm hd
  rw [condition_pair] at hold
  cases hf : (pairOf c.windows h.packet.source h.target).find? (fun w => live w s.now) with
  | none => rw [hf] at hold; cases hold
  | some w =>
    have hw := List.mem_of_find?_eq_some hf
    simp only [pairOf, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hw
    obtain ⟨hw, hfrom, hto⟩ := hw
    obtain ⟨k, hk, kf, kt⟩ := inv.config.windows.keys.complete w hw
    obtain ⟨hp, _⟩ := inv.config.windows.keys.answer k hk
    have H := inv.holds k hk (by rw [inv.holds_len]; exact hp)
    have edge := H.edge
    rw [kf, kt, hfrom, hto] at edge
    have ne : heldOf s h.packet.source h.target ≠ [] := by
      apply List.ne_nil_of_mem (a := h)
      simp [heldOf, hm, hd]
    simp only [ne, ↓reduceIte] at edge
    exact ⟨k.pair.val, edge⟩

/-- A pair's key is what one of the rows a window holds asks for. -/
theorem edge_mem (inv : Inv c m s) (j : Nat) (e : U128) (he : keyOf m.edges j = some e) :
    ∃ h ∈ s.held, h.due = none ∧
      nextBoundary (pairOf c.windows h.packet.source h.target) s.now = some e.val := by
  have hj : j < m.config.windows.pairs.val.length := by
    apply Nat.lt_of_not_le
    intro hle
    rw [inv.edges.links.key_out hle] at he
    cases he
  obtain ⟨k, hk, rfl⟩ := inv.config.windows.keys.surj j hj
  have H := inv.holds k hk (by rw [inv.holds_len]; exact hj)
  have edge := H.edge
  rw [he] at edge
  by_cases nil : heldOf s k.from.val k.to.val = []
  · simp only [nil, ↓reduceIte] at edge
    cases edge
  · simp only [nil, ↓reduceIte] at edge
    obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil _ nil
    simp only [heldOf, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
      at hh
    obtain ⟨hm, ⟨hd, hfrom⟩, hto⟩ := hh
    refine ⟨h, hm, hd, ?_⟩
    rw [hfrom, hto]
    exact edge.symm

/-- The earlier of the least link key, no earlier than the clock, and the
least pair key is the spec's `wake`. -/
theorem least_wake (inv : Inv c m s) (r : NetReach.Reach c s) (bounded : NetworkSpec.Bounded s)
    (x1 x2 : Option (Usize × U128))
    (n1 : x1 = none ↔ ∀ j, keyOf m.firsts j = none)
    (s1 : ∀ id k, x1 = some (id, k) → keyOf m.firsts id.val = some k ∧
      ∀ j k', keyOf m.firsts j = some k' → u128Lt k' k = false)
    (n2 : x2 = none ↔ ∀ j, keyOf m.edges j = none)
    (s2 : ∀ id k, x2 = some (id, k) → keyOf m.edges id.val = some k ∧
      ∀ j k', keyOf m.edges j = some k' → u128Lt k' k = false) :
    NetworkSpec.sooner (x1.map (fun p => max p.2.val s.now)) (x2.map (fun p => p.2.val)) =
      NetworkSpec.wake s := by
  have cfg := (NetReach.good r).config
  apply wake_eq
  · intro w hw
    rcases sooner_some hw with hw | hw
    · obtain ⟨⟨id, k⟩, e, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨h, hm, hd⟩ := first_mem inv id.val k (s1 id k e).1
      exact ⟨h, hm, by simp only [ask, hd, Nat.max_comm]⟩
    · obtain ⟨⟨id, k⟩, e, rfl⟩ := Option.map_eq_some_iff.mp hw
      obtain ⟨h, hm, hd, hb⟩ := edge_mem inv id.val k (s2 id k e).1
      exact ⟨h, hm, by simp only [ask, hd, cfg, hb]⟩
  · intro h hm x hx
    cases hd : h.due with
    | some d =>
      simp only [ask, hd, Option.some.injEq] at hx
      obtain ⟨k, hk, le⟩ := first_le inv bounded cfg h hm d hd
      cases e : x1 with
      | none => rw [n1.mp e] at hk; cases hk
      | some p =>
        obtain ⟨id, k1⟩ := p
        have low := (s1 id k1 e).2 _ k hk
        simp only [u128Lt, decide_eq_false_iff_not] at low
        obtain ⟨w, hw, le'⟩ := sooner_le (a := (some (id, k1)).map (fun p => max p.2.val s.now))
          (b := x2.map (fun p => p.2.val)) (Or.inl rfl)
        exact ⟨w, hw, by simp only at le'; omega⟩
    | none =>
      simp only [ask, hd, cfg] at hx
      obtain ⟨j, hj⟩ := edge_of_row inv r h hm hd
      rw [hx] at hj
      obtain ⟨k, hk, ek⟩ := Option.map_eq_some_iff.mp hj
      cases e : x2 with
      | none => rw [n2.mp e] at hk; cases hk
      | some p =>
        obtain ⟨id, k2⟩ := p
        have low := (s2 id k2 e).2 _ k hk
        simp only [u128Lt, decide_eq_false_iff_not] at low
        obtain ⟨w, hw, le'⟩ := sooner_le (a := x1.map (fun p => max p.2.val s.now))
          (b := (some (id, k2)).map (fun p => p.2.val)) (Or.inr rfl)
        exact ⟨w, hw, by simp only at le'; omega⟩

end Keys

/-! ## `wake` -/

/-- `wake` answers the spec's `wake`. -/
theorem wake_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) :
    fictionet_network.Network.wake m ⦃ w => w.map (·.val) = NetworkSpec.wake s ⦄ := by
  have bounded := NetReach.bounded r
  unfold fictionet_network.Network.wake
  step with least_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt u128_order
    m.firsts _ inv.firsts as ⟨x1, n1, s1⟩
  rcases x1 with _ | ⟨id1, k1⟩
  · step with least_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt
      u128_order m.edges _ inv.edges as ⟨x2, n2, s2⟩
    rcases x2 with _ | ⟨id2, k2⟩
    · simp only [spec_ok]
      exact least_wake inv r bounded none none n1 s1 n2 s2
    · step with sooner_spec as ⟨w, hw⟩
      rw [hw]
      exact least_wake inv r bounded none (some (id2, k2)) n1 s1 n2 s2
  · step with later_spec as ⟨due, hdue⟩
    step with least_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt
      u128_order m.edges _ inv.edges as ⟨x2, n2, s2⟩
    rcases x2 with _ | ⟨id2, k2⟩
    · simp only [spec_ok, Option.map_some, hdue, inv.now]
      exact least_wake inv r bounded (some (id1, k1)) none n1 s1 n2 s2
    · step with sooner_spec as ⟨w, hw⟩
      rw [hw, hdue, inv.now]
      exact least_wake inv r bounded (some (id1, k1)) (some (id2, k2)) n1 s1 n2 s2

#print axioms wake_spec

end NetWake
