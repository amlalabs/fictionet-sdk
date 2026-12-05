module

public import WireProofs.Lemmas.Basics

@[expose] public section

/-! # The wake time

`Network::wake` answers the spec's `wake`: the earliest time at which a held
row can change. The spec folds over the held rows; each asks for its due
time, or now if it is overdue. The first part of this file is about the spec
alone: `wake` is the least of what the rows ask for, and nothing when no row
asks. The second part reads the same least time off the machine's `firsts`
heap.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup
open NetHeap NetRanked NetModel NetBasics

namespace NetWake

/-! ## The spec's fold -/

section Spec

open NetworkSpec

/-- What one held row asks of `wake`. -/
def ask (now : Nat) (h : Held) : Option Nat := some (max now h.due)

/-- `wake` is `sooner` folded over what the rows ask. -/
theorem wake_fold (s : State) :
    wake s = (s.held.map (ask s.now)).foldl sooner none := by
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
    (mem : ∀ m : Nat, w = some m → ∃ h ∈ s.held, ask s.now h = some m)
    (least : ∀ h ∈ s.held, ∀ x : Nat, ask s.now h = some x →
      ∃ m : Nat, w = some m ∧ m ≤ x) :
    w = wake s := by
  rw [wake_fold]
  obtain ⟨h1, h2⟩ := fold_sooner (s.held.map (ask s.now)) none
  generalize (s.held.map (ask s.now)).foldl sooner none = r at h1 h2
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

variable {c : NetworkSpec.Config} {m : Net} {s : NetworkSpec.State}

/-- A held row: its link has a key, no later than the row's time. -/
theorem first_le (inv : Inv c m s) (bounded : NetworkSpec.Bounded s) (cfg : s.config = c)
    (h : NetworkSpec.Held) (hm : h ∈ s.held) :
    ∃ k, keyOf m.firsts h.target = some k ∧ k.val ≤ h.due := by
  have ht : h.target < m.lanes.val.length := by
    have := bounded.1 h hm
    rw [cfg] at this
    rw [inv.lanes_len]
    exact this
  have L := inv.lanes h.target ht
  have hmem : dueModel h ∈ (dueOf s h.target).map dueModel :=
    List.mem_map_of_mem (by simp [dueOf, hm])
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
    simp only [dueRow, dueModel, Prod.mk.injEq] at ex
    simp only [dueLt, decide_eq_false_iff_not] at root
    omega

/-- A link's key is the due time of one of the rows. -/
theorem first_mem (inv : Inv c m s) (j : Nat) (k : U128) (hk : keyOf m.firsts j = some k) :
    ∃ h ∈ s.held, h.due = k.val := by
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
    simp only [dueOf, List.mem_filter] at hh
    refine ⟨h, hh.1, ?_⟩
    simp only [dueRow, dueModel, Prod.mk.injEq] at eh
    obtain ⟨_, _, ed, _⟩ := eh
    rw [ed, first]

/-- The least link key, no earlier than the clock, is the spec's `wake`. -/
theorem least_wake (inv : Inv c m s) (r : NetReach.Reach c s) (bounded : NetworkSpec.Bounded s)
    (x1 : Option (Usize × U128))
    (n1 : x1 = none ↔ ∀ j, keyOf m.firsts j = none)
    (s1 : ∀ id k, x1 = some (id, k) → keyOf m.firsts id.val = some k ∧
      ∀ j k', keyOf m.firsts j = some k' → u128Lt k' k = false) :
    x1.map (fun p => max p.2.val s.now) = NetworkSpec.wake s := by
  have cfg := (NetReach.good r).config
  apply wake_eq
  · intro w hw
    obtain ⟨⟨id, k⟩, e, rfl⟩ := Option.map_eq_some_iff.mp hw
    obtain ⟨h, hm, hd⟩ := first_mem inv id.val k (s1 id k e).1
    exact ⟨h, hm, by simp only [ask, hd, Nat.max_comm]⟩
  · intro h hm x hx
    simp only [ask, Option.some.injEq] at hx
    obtain ⟨k, hk, le⟩ := first_le inv bounded cfg h hm
    cases e : x1 with
    | none => rw [n1.mp e] at hk; cases hk
    | some p =>
      obtain ⟨id, k1⟩ := p
      have low := (s1 id k1 e).2 _ k hk
      simp only [u128Lt, decide_eq_false_iff_not] at low
      exact ⟨max k1.val s.now, rfl, by omega⟩

end Keys

/-! ## `wake` -/

/-- `wake` answers the spec's `wake`. -/
theorem wake_spec (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : NetReach.Reach c s) :
    fictionet_network.Network.wake mem m ⦃ w => w.map (·.val) = NetworkSpec.wake s ⦄ := by
  have bounded := NetReach.bounded r
  unfold fictionet_network.Network.wake
  simp only [mem_order_ref, mem_order_mut, mem_places_ref, mem_places_mut, mem_times_ref,
    mem_times_mut]
  step with least_spec m.firsts _ inv.firsts as ⟨x1, n1, s1⟩
  rcases x1 with _ | ⟨id1, k1⟩
  · simp only [spec_ok]
    exact least_wake inv r bounded none n1 s1
  · step with later_spec as ⟨due, hdue⟩
    simp only [Option.map_some, hdue, inv.now]
    exact least_wake inv r bounded (some (id1, k1)) n1 s1

#print axioms wake_spec

end NetWake
