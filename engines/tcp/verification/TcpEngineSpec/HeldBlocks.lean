import TcpEngineSpec

/-!
`heldBlocks_runs` (Fable's completion plan, step 2): the SACK blocks the
receiver reports from its held text (RFC 2018 section 4, `heldBlocks`) are
the increasing list of maximal runs of held positions. Every block is
nonempty; each block ends strictly before the next one starts, so
consecutive blocks never touch (the runs are maximal); and a position is
held exactly when some block covers it.

The proof is over any list of positions: `mergeBlocks` of unit intervals.
The receive fork's `report_blocks` uses it.
-/

namespace TcpSpec

/-- One step of `mergeBlocks`' fold. -/
def mergeStep (acc : List (Int × Int)) (e : Int × Int) : List (Int × Int) :=
  match acc with
  | [] => [e]
  | (lo, hi) :: rest => if e.1 ≤ hi then (lo, max hi e.2) :: rest else e :: acc

theorem mergeBlocks_eq (blocks : List (Int × Int)) :
    mergeBlocks blocks =
      ((blocks.mergeSort (fun a b => a.1 ≤ b.1)).foldl mergeStep []).reverse := by
  unfold mergeBlocks
  congr 1

/-- What the fold keeps, newest block first: the blocks are nonempty,
each lies wholly after the ones before it with a gap, they cover exactly
the positions taken so far, and the newest one ends after all of them. -/
structure Merged (done : List Int) (acc : List (Int × Int)) : Prop where
  apart : acc.Pairwise (fun a b => b.2 < a.1)
  nonempty : ∀ b ∈ acc, b.1 < b.2
  covers : ∀ p, p ∈ done ↔ ∃ b ∈ acc, b.1 ≤ p ∧ p < b.2
  last : ∀ lo hi rest, acc = (lo, hi) :: rest → ∀ p ∈ done, p < hi

theorem Merged.nil : Merged [] [] :=
  ⟨.nil, by simp, by simp, by simp⟩

/-- Taking a position no smaller than every one taken before keeps
`Merged`. -/
theorem Merged.step {done : List Int} {acc : List (Int × Int)} (h : Merged done acc) (k : Int)
    (below : ∀ p ∈ done, p ≤ k) : Merged (done ++ [k]) (mergeStep acc (k, k + 1)) := by
  cases acc with
  | nil =>
    have empty : done = [] := by
      cases done with
      | nil => rfl
      | cons p ps =>
        obtain ⟨b, hb, -⟩ := (h.covers p).mp (List.mem_cons_self ..)
        cases hb
    subst empty
    refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_⟩
    · intro b hb
      simp only [mergeStep, List.mem_singleton] at hb
      subst hb
      simp
    · intro p
      simp only [List.nil_append, List.mem_singleton, mergeStep, exists_eq_left]
      omega
    · intro lo hi rest heq p hp
      simp only [mergeStep, List.cons.injEq, Prod.mk.injEq] at heq
      simp only [List.nil_append, List.mem_singleton] at hp
      omega
  | cons head rest =>
    obtain ⟨lo, hi⟩ := head
    have hlast := h.last lo hi rest rfl
    have hlo : lo < hi := h.nonempty (lo, hi) (List.mem_cons_self ..)
    have loDone : lo ∈ done :=
      (h.covers lo).mpr ⟨(lo, hi), List.mem_cons_self .., le_refl _, hlo⟩
    have loK : lo ≤ k := below lo loDone
    have restApart : ∀ b ∈ rest, b.2 < lo := by
      intro b hb
      exact List.rel_of_pairwise_cons h.apart hb
    by_cases join : k ≤ hi
    · have eq : mergeStep ((lo, hi) :: rest) (k, k + 1) = (lo, max hi (k + 1)) :: rest := by
        simp [mergeStep, join]
      rw [eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.Pairwise.cons restApart (List.Pairwise.of_cons h.apart)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · show lo < max hi (k + 1)
          omega
        · exact h.nonempty b (List.mem_cons_of_mem _ hb)
      · intro p
        constructor
        · intro hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨b, hb, l, r⟩ := (h.covers p).mp hp
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ⟨(lo, max hi (k + 1)), List.mem_cons_self .., l, by
                show p < max hi (k + 1)
                omega⟩
            · exact ⟨b, List.mem_cons_of_mem _ hb, l, r⟩
          · rw [List.mem_singleton] at hp
            rw [hp]
            exact ⟨(lo, max hi (k + 1)), List.mem_cons_self .., loK, by
              show k < max hi (k + 1)
              omega⟩
        · rintro ⟨b, hb, l, r⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · change lo ≤ p at l
            change p < max hi (k + 1) at r
            by_cases inside : p < hi
            · exact List.mem_append_left _ ((h.covers p).mpr ⟨(lo, hi), List.mem_cons_self .., l, inside⟩)
            · have : p = k := by omega
              subst this
              exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ ((h.covers p).mpr ⟨b, List.mem_cons_of_mem _ hb, l, r⟩)
      · intro lo' hi' rest' heq p hp
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨-, rfl⟩, -⟩ := heq
        rcases List.mem_append.mp hp with hp | hp
        · have := hlast p hp
          omega
        · rw [List.mem_singleton] at hp
          omega
    · have eq : mergeStep ((lo, hi) :: rest) (k, k + 1) = (k, k + 1) :: (lo, hi) :: rest := by
        simp [mergeStep, join]
      rw [eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine List.Pairwise.cons ?_ h.apart
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · show hi < k
          omega
        · have := restApart b hb
          show b.2 < k
          omega
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · show k < k + 1
          omega
        · exact h.nonempty b hb
      · intro p
        constructor
        · intro hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨b, hb, l, r⟩ := (h.covers p).mp hp
            exact ⟨b, List.mem_cons_of_mem _ hb, l, r⟩
          · rw [List.mem_singleton] at hp
            rw [hp]
            exact ⟨(k, k + 1), List.mem_cons_self .., le_refl _, by
              show k < k + 1
              omega⟩
        · rintro ⟨b, hb, l, r⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · change k ≤ p at l
            change p < k + 1 at r
            have : p = k := by omega
            subst this
            exact List.mem_append_right _ (List.mem_singleton_self _)
          · exact List.mem_append_left _ ((h.covers p).mpr ⟨b, hb, l, r⟩)
      · intro lo' hi' rest' heq p hp
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨-, rfl⟩, -⟩ := heq
        rcases List.mem_append.mp hp with hp | hp
        · have := below p hp
          omega
        · rw [List.mem_singleton] at hp
          omega

/-- The fold over unit intervals in increasing order of start keeps
`Merged`. -/
theorem Merged.fold (l : List (Int × Int)) {done : List Int} {acc : List (Int × Int)}
    (h : Merged done acc) (unit : ∀ e ∈ l, e.2 = e.1 + 1)
    (sorted : l.Pairwise (fun a b => a.1 ≤ b.1)) (below : ∀ p ∈ done, ∀ e ∈ l, p ≤ e.1) :
    Merged (done ++ l.map Prod.fst) (l.foldl mergeStep acc) := by
  induction l generalizing done acc with
  | nil => simpa using h
  | cons e l ih =>
    obtain ⟨k, k'⟩ := e
    have hk : k' = k + 1 := unit (k, k') (List.mem_cons_self ..)
    subst hk
    have next := h.step k (fun p hp => below p hp _ (List.mem_cons_self ..))
    rw [List.foldl_cons, List.map_cons, ← List.singleton_append, ← List.append_assoc]
    refine ih next (fun e he => unit e (List.mem_cons_of_mem _ he)) (List.Pairwise.of_cons sorted) ?_
    intro p hp e he
    rcases List.mem_append.mp hp with hp | hp
    · exact below p hp e (List.mem_cons_of_mem _ he)
    · rw [List.mem_singleton] at hp
      subst hp
      exact List.rel_of_pairwise_cons sorted he

/-- `mergeBlocks` of unit intervals is the increasing list of maximal runs
of their positions. -/
theorem mergeBlocks_units (ks : List Int) :
    (∀ b ∈ mergeBlocks (ks.map fun k => (k, k + 1)), b.1 < b.2) ∧
      (mergeBlocks (ks.map fun k => (k, k + 1))).Pairwise (fun a b => a.2 < b.1) ∧
      ∀ p, p ∈ ks ↔ ∃ b ∈ mergeBlocks (ks.map fun k => (k, k + 1)), b.1 ≤ p ∧ p < b.2 := by
  rw [mergeBlocks_eq]
  let sorted := (ks.map fun k => (k, k + 1)).mergeSort (fun a b => a.1 ≤ b.1)
  have perm : sorted.Perm (ks.map fun k => (k, k + 1)) := List.mergeSort_perm _ _
  have unit : ∀ e ∈ sorted, e.2 = e.1 + 1 := by
    intro e he
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp he)
    rfl
  have ordered : sorted.Pairwise (fun a b => a.1 ≤ b.1) := by
    have := List.pairwise_mergeSort (le := fun a b : Int × Int => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (ks.map fun k => (k, k + 1))
    simpa using this
  have m := Merged.nil.fold sorted unit ordered (by simp)
  simp only [List.nil_append] at m
  have keys : ∀ p, p ∈ sorted.map Prod.fst ↔ p ∈ ks := by
    intro p
    rw [(perm.map Prod.fst).mem_iff, List.map_map]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    exact m.nonempty b (List.mem_reverse.mp hb)
  · rw [List.pairwise_reverse]
    exact m.apart
  · intro p
    rw [← keys p, m.covers p]
    simp only [List.mem_reverse]
    exact Iff.rfl

/-- `heldBlocks_runs`: the receiver's SACK blocks are the increasing list
of maximal runs of held positions (RFC 2018 section 4). -/
theorem heldBlocks_runs (t : Tcb) :
    (∀ b ∈ heldBlocks t, b.1 < b.2) ∧
      (heldBlocks t).Pairwise (fun a b => a.2 < b.1) ∧
      ∀ p, (∃ e ∈ t.held, e.1 = p) ↔ ∃ b ∈ heldBlocks t, b.1 ≤ p ∧ p < b.2 := by
  have h := mergeBlocks_units (t.held.map Prod.fst)
  have eq : heldBlocks t = mergeBlocks ((t.held.map Prod.fst).map fun k => (k, k + 1)) := by
    unfold heldBlocks
    rw [List.map_map]
    rfl
  rw [eq]
  refine ⟨h.1, h.2.1, fun p => ?_⟩
  rw [← h.2.2 p]
  simp

#print axioms heldBlocks_runs

end TcpSpec
