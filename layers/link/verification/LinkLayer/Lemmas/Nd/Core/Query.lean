import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `active_count_spec`, `first_empty_loop_spec`, `first_empty_spec`, `first_stale_loop_spec`, `first_stale_spec`, `earliest_inactive_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem active_count_spec (n : ArrayNd) :
    ∃ r, nd.Nd.active_count Mem n = ok r ∧ r.val = activeCount n.cache.val ∧ r.val ≤ 8 := by
  unfold nd.Nd.active_count
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨r, hr, hrv⟩ := active_count_loop_spec n 8 0#usize 0#usize (by decide) (by decide) (by decide)
  have hle : activeCount n.cache.val ≤ 8 := by
    unfold activeCount
    have := List.countP_le_length (l := n.cache.val) (p := fun nb => nb.address != 0#u128 && !nb.failed && match nb.entry.reach with
      | .Incomplete | .Delay | .Probe => true | _ => false)
    rw [cache_len_8] at this; exact this
  exact ⟨r, hr, by simpa using hrv, by simp at hrv; omega⟩

/-- What `first_empty_loop_spec` gives about `idx`. -/
structure FirstEmptyLoopSpecPost (n : ArrayNd) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.first_empty_loop n.cache.to_slice at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = 0#u128)
  skipped : (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ 0#u128)

theorem first_empty_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, FirstEmptyLoopSpecPost n at' idx := by
  intro k
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                       found := fun h => by scalar_tac, skipped := fun j h1 h2 => by scalar_tac }⟩
    rw [nd.Nd.first_empty_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.Nd.first_empty_loop n.cache.to_slice at' = _ := nd.Nd.first_empty_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok] at hloop
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    by_cases hz : nb.address = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hloop
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    found := fun _ => ⟨nb, hget, hz⟩, skipped := fun j h1 h2 => by omega }⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hloop
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h4 := hpost.skipped
      refine ⟨idx, { run := hloop.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     found := hpost.found, skipped := fun j hj1 hj2 nb' hnb' => ?_ }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hz
      · exact h4 j (by scalar_tac) hj2 nb' hnb'

/-- What `first_empty_spec` gives about `idx`. -/
structure FirstEmptySpecPost (n : ArrayNd) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.first_empty Mem n = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.address = 0#u128)
  none_before : (∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → nb.address ≠ 0#u128)

theorem first_empty_spec (n : ArrayNd) :
    ∃ idx, FirstEmptySpecPost n idx := by
  obtain ⟨idx, hpost⟩ := first_empty_loop_spec n 8 0#usize (by decide) (by decide)
  have hne := hpost.skipped
  refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                 none_before := fun j hj => hne j (Nat.zero_le _) hj }⟩
  unfold nd.Nd.first_empty
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  exact hpost.run

/-- What `first_stale_loop_spec` gives about `idx`. -/
structure FirstStaleLoopSpecPost (n : ArrayNd) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.first_stale_loop n.cache.to_slice at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing)
  none_between : (∀ j, at'.val ≤ j → j < idx.val → ∀ nb, n.cache.val[j]? = some nb →
      ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing))

theorem first_stale_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, FirstStaleLoopSpecPost n at' idx := by
  intro k
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                       found := fun h => by scalar_tac, none_between := fun j h1 h2 => by scalar_tac }⟩
    rw [nd.Nd.first_stale_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.Nd.first_stale_loop n.cache.to_slice at' = _ := nd.Nd.first_stale_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok] at hloop
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    have hstep_skip : ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing) →
        nd.Nd.first_stale_loop n.cache.to_slice at' =
          (do let at1 ← at' + 1#usize; nd.Nd.first_stale_loop n.cache.to_slice at1) →
        ∃ idx, FirstStaleLoopSpecPost n at' idx := by
      intro hnot_st hstep
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hstep
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h4 := hpost.none_between
      refine ⟨idx, { run := hstep.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     found := hpost.found, none_between := fun j hj1 hj2 nb' hnb' => ?_ }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hnot_st
      · exact h4 j (by scalar_tac) hj2 nb' hnb'
    revert hloop
    cases hrc : nb.entry.reach <;> cases hwn : nb.want_ns <;> intro hloop <;>
      simp only [Std.bind_ok, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hloop
    case Stale.Nothing =>
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    found := fun _ => ⟨nb, hget, hrc, hwn⟩, none_between := fun j h1 h2 => by omega }⟩
    all_goals exact hstep_skip (by simp [hrc, hwn]) hloop

/-- What `first_stale_spec` gives about `idx`. -/
structure FirstStaleSpecPost (n : ArrayNd) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.first_stale Mem n = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing)
  none_before : (∀ j < idx.val, ∀ nb, n.cache.val[j]? = some nb → ¬ (nb.entry.reach = .Stale ∧ nb.want_ns = .Nothing))

theorem first_stale_spec (n : ArrayNd) :
    ∃ idx, FirstStaleSpecPost n idx := by
  obtain ⟨idx, hpost⟩ := first_stale_loop_spec n 8 0#usize (by decide) (by decide)
  have hne := hpost.none_between
  refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                 none_before := fun j hj => hne j (Nat.zero_le _) hj }⟩
  unfold nd.Nd.first_stale
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
  exact hpost.run

/-- What `earliest_inactive_loop_spec` gives about `idx`. -/
structure EarliestInactiveLoopSpecPost (n : ArrayNd) (best : Usize) (best_dl : U64) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.earliest_inactive_loop n.cache.to_slice best best_dl at' = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)
  all_miss : (idx.val = 8 → best.val = 8 ∧ ∀ j, at'.val ≤ j → j < 8 → ∀ nb, n.cache.val[j]? = some nb →
      ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))

theorem earliest_inactive_loop_spec (n : ArrayNd) :
    ∀ (k : Nat) (best : Usize) (best_dl : U64) (at' : Usize),
      8 - at'.val = k → at'.val ≤ 8 → best.val ≤ 8 →
      (best.val < 8 → ∃ nb, n.cache.val[best.val]? = some nb ∧
        (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) →
      ∃ idx, EarliestInactiveLoopSpecPost n best best_dl at' idx := by
  intro k
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  induction k with
  | zero =>
    intro best best_dl at' hk hle hble hbinv
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨best, { run := ?_, idx_le := hble, found := hbinv,
                    all_miss := fun h => ⟨h, fun j h1 h2 => by omega⟩ }⟩
    rw [nd.Nd.earliest_inactive_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro best best_dl at' hk hle hble hbinv
    have hloop : nd.Nd.earliest_inactive_loop n.cache.to_slice best best_dl at' = _ :=
      nd.Nd.earliest_inactive_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.cache.val.length := by rw [cache_len_8]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
    rw [hnb, Std.bind_ok] at hloop
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hinactive_case : (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) → nb.want_ns = .Nothing →
        ∃ best1 best_dl1,
          (if (best = 8#usize) || (nb.deadline < best_dl) then ok (at', nb.deadline) else ok (best, best_dl)) =
            ok (best1, best_dl1) ∧
          best1.val < 8 ∧
          (∃ nb1, n.cache.val[best1.val]? = some nb1 ∧
            (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) ∧ nb1.want_ns = .Nothing) := by
      intro hrc hwn
      by_cases hcond : ((best = 8#usize) || (nb.deadline < best_dl)) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        exact ⟨at', nb.deadline, rfl, by omega, ⟨nb, hget, hrc, hwn⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        have hne8 : best.val ≠ 8 := by
          intro heq; apply hcond
          have hbe : best = 8#usize := UScalar.eq_of_val_eq (by simpa using heq)
          simp [hbe]
        exact ⟨best, best_dl, rfl, by omega, hbinv (by omega)⟩
    have hskip : ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing) →
        nd.Nd.earliest_inactive_loop n.cache.to_slice best best_dl at' =
          (do let at1 ← at' + 1#usize; nd.Nd.earliest_inactive_loop n.cache.to_slice best best_dl at1) →
        ∃ idx, EarliestInactiveLoopSpecPost n best best_dl at' idx := by
      intro hnot_in hstep
      rw [hat1, Std.bind_ok] at hstep
      obtain ⟨idx, hpost⟩ := ih best best_dl at1 (by scalar_tac) (by scalar_tac) hble hbinv
      have h3 := hpost.all_miss
      refine ⟨idx, { run := hstep.trans hpost.run, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun h8 => ?_ }⟩
      obtain ⟨hb8, hall⟩ := h3 h8
      refine ⟨hb8, fun j hj1 hj2 nb' hnb' => ?_⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hnb'; cases hnb'; exact hnot_in
      · exact hall j (by scalar_tac) hj2 nb' hnb'
    revert hloop
    cases hrc : nb.entry.reach <;> cases hwn : nb.want_ns <;> intro hloop <;>
      simp only [Std.bind_ok, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hloop
    case Reachable.Nothing =>
      obtain ⟨best1, best_dl1, hpair, hb1lt, hb1inv⟩ := hinactive_case (Or.inr hrc) hwn
      obtain ⟨idx, hpost⟩ := ih best1 best_dl1 at1 (by scalar_tac) (by scalar_tac) (by omega) (fun _ => hb1inv)
      have h3 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun h8 => absurd (h3 h8).1 (by omega) }⟩
      rw [hloop, hpair, Std.bind_ok]; simp [hat1, hpost.run]
    case Stale.Nothing =>
      obtain ⟨best1, best_dl1, hpair, hb1lt, hb1inv⟩ := hinactive_case (Or.inl hrc) hwn
      obtain ⟨idx, hpost⟩ := ih best1 best_dl1 at1 (by scalar_tac) (by scalar_tac) (by omega) (fun _ => hb1inv)
      have h3 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun h8 => absurd (h3 h8).1 (by omega) }⟩
      rw [hloop, hpair, Std.bind_ok]; simp [hat1, hpost.run]
    all_goals exact hskip (by simp [hrc, hwn]) hloop

/-- What `earliest_inactive_spec` gives about `idx`. -/
structure EarliestInactiveSpecPost (n : ArrayNd) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.earliest_inactive Mem n = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)
  full : (idx.val = 8 → ∀ nb ∈ n.cache.val,
      ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))

theorem earliest_inactive_spec (n : ArrayNd) :
    ∃ idx, EarliestInactiveSpecPost n idx := by
  have hlen8 : n.cache.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
  obtain ⟨idx, hpost⟩ :=
    earliest_inactive_loop_spec n 8 8#usize core.num.U64.MAX 0#usize (by decide) (by decide) (by decide) (fun h => by scalar_tac)
  have heq8 := hpost.all_miss
  refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                 full := fun h8 nb hnb => ?_ }⟩
  · unfold nd.Nd.earliest_inactive
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
    rw [hlen8]
    exact hpost.run
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    exact (heq8 h8).2 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)

/-- What `victim_spec` gives about `idx`. -/
structure VictimSpecPost (n : ArrayNd) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim Mem n = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
      (nb.address = 0#u128 ∨
        ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)))
  full : (idx.val = 8 → ∀ nb ∈ n.cache.val,
      nb.address ≠ 0#u128 ∧
      ¬ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))

theorem victim_spec (n : ArrayNd) :
    ∃ idx, VictimSpecPost n idx := by
  obtain ⟨emp, hemp_post⟩ := first_empty_spec n
  have hemp_lt := hemp_post.found
  have hemp_ne := hemp_post.none_before
  have hemp_le := hemp_post.idx_le
  by_cases he : emp < 8#usize
  · have hlt : emp.val < 8 := by scalar_tac
    obtain ⟨nb, hnb, hz⟩ := hemp_lt hlt
    refine ⟨emp, { run := ?_, idx_le := hemp_post.idx_le, found := fun _ => ⟨nb, hnb, Or.inl hz⟩,
                   full := fun h => by omega }⟩
    unfold nd.Nd.victim
    rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true he)]
  · have hemp8 : emp.val = 8 := by
      have : ¬ (emp.val < 8) := fun hc => he (by scalar_tac)
      omega
    obtain ⟨st, hst_post⟩ := first_stale_spec n
    have hst_lt := hst_post.found
    by_cases hs : st < 8#usize
    · have hlt : st.val < 8 := by scalar_tac
      obtain ⟨nb, hnb, hrc, hwn⟩ := hst_lt hlt
      refine ⟨st, { run := ?_, idx_le := hst_post.idx_le,
                    found := fun _ => ⟨nb, hnb, Or.inr ⟨Or.inl hrc, hwn⟩⟩, full := fun h => by omega }⟩
      unfold nd.Nd.victim
      rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false he),
        hst_post.run, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hs)]
    · obtain ⟨ei, hei_post⟩ := earliest_inactive_spec n
      have hei_lt := hei_post.found
      have hei_8 := hei_post.full
      refine ⟨ei, { run := ?_, idx_le := hei_post.idx_le, found := ?_, full := fun h8 nb hnb => ?_ }⟩
      · unfold nd.Nd.victim
        rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false he),
          hst_post.run, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hs)]
        exact hei_post.run
      · intro hlt; obtain ⟨nb, hnb, hrc, hwn⟩ := hei_lt hlt
        exact ⟨nb, hnb, Or.inr ⟨hrc, hwn⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        exact ⟨hemp_ne j (by omega) _ (List.getElem?_eq_getElem hj), hei_8 h8 _ hnb⟩

theorem is_router_loop_spec (n : ArrayNd) (addr : U128) :
    ∀ (k : Nat) (at' : Usize), 2 - at'.val = k → at'.val ≤ 2 →
      ∃ b, nd.Nd.is_router_loop addr n.routers.to_slice at' = ok b ∧
        (b = true ↔ addr ≠ 0#u128 ∧ ∃ j, at'.val ≤ j ∧ j < 2 ∧ ∃ r, n.routers.val[j]? = some r ∧ r.address = addr) := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    rw [nd.Nd.is_router_loop.eq_1]
    have hlen2 : n.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]
    rw [hlen2]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_and, not_exists]; intro _ j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.is_router_loop.eq_1]
    have hlen2 : n.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]
    rw [hlen2]
    have hlt : at' < 2#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat2 : at'.val < n.routers.val.length := by rw [routers_len_2]; omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice at' (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    rw [hr, Std.bind_ok]
    have hget : n.routers.val[at'.val]? = some r := by
      rw [List.getElem?_eq_getElem hat2]; simp only [Array.val_to_slice] at hrv; rw [hrv]
    by_cases hcond : ((decide (r.address = addr) && (addr != 0#u128)) = true)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      exact ⟨true, rfl, by simp only [true_iff]; exact ⟨hcond.2, at'.val, le_refl _, by omega, r, hget, hcond.1⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok]
      obtain ⟨b, hb, hbf⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      refine ⟨b, hb, hbf.trans ⟨?_, ?_⟩⟩
      · rintro ⟨hnz, j, h1, h2, r', hr', ha⟩; exact ⟨hnz, j, by scalar_tac, h2, r', hr', ha⟩
      · rintro ⟨hnz, j, h1, h2, r', hr', ha⟩
        by_cases hj : j = at'.val
        · subst hj; rw [hget] at hr'; cases hr'
          exfalso; apply hcond; simp [ha, hnz]
        · exact ⟨hnz, j, by scalar_tac, h2, r', hr', ha⟩

theorem is_router_spec (n : ArrayNd) (addr : U128) :
    nd.Nd.is_router Mem n addr =
      ok (decide (addr ≠ 0#u128 ∧ ∃ r ∈ n.routers.val, r.address = addr)) := by
  unfold nd.Nd.is_router
  simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
  obtain ⟨b, hb, hbf⟩ := is_router_loop_spec n addr 2 0#usize (by decide) (by decide)
  rw [hb]; congr 1
  have hiff : b = true ↔ addr ≠ 0#u128 ∧ ∃ r ∈ n.routers.val, r.address = addr := by
    apply hbf.trans
    constructor
    · rintro ⟨hnz, j, -, -, r, hr, ha⟩; exact ⟨hnz, r, List.mem_of_getElem? hr, ha⟩
    · rintro ⟨hnz, r, hr, ha⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
      exact ⟨hnz, j, Nat.zero_le _, hj2, _, List.getElem?_eq_getElem hj, ha⟩
  cases b <;> simp_all

theorem is_router_iff {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) :
    nd.Nd.is_router Mem s.nd addr = ok (q.nd.routers (ip6Of addr)).isSome := by
  rw [is_router_spec, inv.routers_eq]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Option.isSome_map, Option.isSome_iff_exists]
  constructor
  · rintro ⟨hnz, r, hr, haddr⟩
    have hex : ∃ r ∈ s.nd.routers.val, (r.address != 0#u128 && decide (ip6Of r.address = ip6Of addr)) = true :=
      ⟨r, hr, by simp [haddr, hnz]⟩
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of addr)) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      rw [List.find?_eq_none] at hf
      obtain ⟨r, hr, hp⟩ := hex
      exact absurd hp (hf r hr)
  · rintro ⟨r, hf⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
    have heq := ip6Of_inj hp.2
    exact ⟨heq ▸ hp.1, r, hmem, heq⟩

/-- What `dest_place_loop_spec` gives about `idx`. -/
structure DestPlaceLoopSpecPost (n : ArrayNd) (dst : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.dest_place_loop n dst at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst)
  before : (∀ j, at'.val ≤ j → j < idx.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)

theorem dest_place_loop_spec (n : ArrayNd) (dst : U128) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, DestPlaceLoopSpecPost n dst at' idx := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < nd.DESTS6) := by simp [nd.DESTS6]; scalar_tac
    refine ⟨nd.DESTS6, { run := ?_, ge := by simp [nd.DESTS6]; omega, idx_le := by simp [nd.DESTS6],
                         found := fun h => by simp [nd.DESTS6] at h,
                         before := fun j h1 h2 => by simp [nd.DESTS6] at h2; omega }⟩
    rw [nd.Nd.dest_place_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.Nd.dest_place_loop n dst at' = _ := nd.Nd.dest_place_loop.eq_1 ..
    have hlt : at' < nd.DESTS6 := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.dests.val.length := by rw [dests_len_8]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec n.dests at' (by simp [dests_len_8]; omega))
    rw [hd, Std.bind_ok] at hloop
    have hget : n.dests.val[at'.val]? = some d := by rw [List.getElem?_eq_getElem hat8, hdv]
    by_cases heq : d.destination = dst
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hloop
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    found := fun _ => ⟨d, hget, heq⟩, before := fun j h1 h2 => by omega }⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)] at hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hloop
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h4 := hpost.before
      refine ⟨idx, { run := hloop.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     found := hpost.found, before := fun j hj1 hj2 d' hd' => ?_ }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hd'; cases hd'; exact heq
      · exact h4 j (by scalar_tac) hj2 d' hd'

/-- What `dest_place_spec` gives about `idx`. -/
structure DestPlaceSpecPost (n : ArrayNd) (dst : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.dest_place Mem n dst = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst)
  before : (∀ j < idx.val, ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)

theorem dest_place_spec (n : ArrayNd) (dst : U128) :
    ∃ idx, DestPlaceSpecPost n dst idx := by
  obtain ⟨idx, hpost⟩ := dest_place_loop_spec n dst 8 0#usize (by decide) (by decide)
  have hne := hpost.before
  refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                 before := fun j hj => hne j (Nat.zero_le _) hj }⟩
  unfold nd.Nd.dest_place
  exact hpost.run

/-- Updating slot `i` in a unique-keyed table (`cache`, `routers`, `dests`) updates `List.find?`
pointwise on `ip6Of (key x)`. -/
theorem find?_set_key {α : Type} (key : α → U128) (l : List α) (i : Nat) (v : α)
    (hi : i < l.length)
    (hnodup : ∀ a b, a < l.length → b < l.length → a ≠ b →
      ∀ x y, l[a]? = some x → l[b]? = some y → key x ≠ 0#u128 → key y ≠ 0#u128 → key x ≠ key y)
    (hother : key v ≠ 0#u128 → ∀ j < l.length, j ≠ i → ∀ x, l[j]? = some x → key x ≠ key v)
    (a : _root_.Link.Nd.Ip6) :
    (l.set i v).find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) =
      if key v ≠ 0#u128 ∧ ip6Of (key v) = a then some v
      else if key (l[i]'hi) ≠ 0#u128 ∧ ip6Of (key (l[i]'hi)) = a then none
      else l.find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) := by
  have hp_iff : ∀ x, ((key x != 0#u128 && decide (ip6Of (key x) = a)) = true) ↔
      (key x ≠ 0#u128 ∧ ip6Of (key x) = a) := fun x => by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hplen : (l.set i v).length = l.length := List.length_set
  by_cases hv : key v ≠ 0#u128 ∧ ip6Of (key v) = a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨(hp_iff v).mpr hv, i, by rw [hplen]; exact hi, by simp, fun j hj => ?_⟩
    have hjl : j < l.length := by omega
    rw [List.getElem_set_ne (by omega : i ≠ j), Bool.not_eq_true', Bool.eq_false_iff]
    intro htrue
    obtain ⟨_, heq⟩ := (hp_iff _).mp htrue
    have hne := hother hv.1 j hjl (by omega) _ (List.getElem?_eq_getElem hjl)
    exact hne (ip6Of_inj (heq.trans hv.2.symm))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    by_cases hold : key (l[i]'hi) ≠ 0#u128 ∧ ip6Of (key (l[i]'hi)) = a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hold)]
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjl : j < l.length := by rwa [hplen] at hj
      intro htrue
      by_cases hij : j = i
      · subst hij
        rw [List.getElem_set_self] at htrue
        exact hv ((hp_iff v).mp htrue)
      · rw [List.getElem_set_ne (Ne.symm hij)] at htrue
        obtain ⟨hnz, heq⟩ := (hp_iff _).mp htrue
        have hkeq := ip6Of_inj (heq.trans hold.2.symm)
        exact hnodup j i hjl hi hij _ _ (List.getElem?_eq_getElem hjl) (List.getElem?_eq_getElem hi) hnz hold.1 hkeq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hold)]
      cases hf : l.find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) with
      | none =>
        rw [List.find?_eq_none] at hf ⊢
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hjl : j < l.length := by rwa [hplen] at hj
        by_cases hij : j = i
        · subst hij
          rw [List.getElem_set_self]
          exact fun htrue => hv ((hp_iff v).mp htrue)
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hf _ (List.getElem_mem hjl)
      | some w =>
        rw [List.find?_eq_some_iff_getElem] at hf ⊢
        obtain ⟨hpw, k, hk, rfl, hmin⟩ := hf
        have hki : k ≠ i := by intro h; subst h; exact hold ((hp_iff _).mp hpw)
        refine ⟨hpw, k, by rw [hplen]; exact hk, by rw [List.getElem_set_ne (Ne.symm hki)], fun j hj => ?_⟩
        have hjl : j < l.length := by omega
        by_cases hij : j = i
        · subst hij
          rw [List.getElem_set_self, Bool.not_eq_true', Bool.eq_false_iff]
          exact fun htrue => hv ((hp_iff v).mp htrue)
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hmin j hj

theorem set_dest_pure (n : ArrayNd) (dst hop : U128) (hnext : n.dest_next.val < 8)
    (hdst_nz : dst ≠ 0#u128)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ d1 d2, n.dests.val[i]? = some d1 → n.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) :
    ∃ (n' : ArrayNd) (at2 : Usize), SetDestPurePost n dst hop n' at2 := by
  obtain ⟨at0, hp0⟩ := dest_place_spec n dst
  have hat0_lt := hp0.found
  have hat0_ne := hp0.before
  have hat0_le := hp0.idx_le
  have hd8 : (nd.DESTS6 : Usize) = 8#usize := by simp [nd.DESTS6]
  by_cases hfound : at0 = nd.DESTS6
  · have hat0_8 : at0.val = 8 := by rw [hfound, hd8]; rfl
    obtain ⟨at1, hp1⟩ := dest_place_spec n 0#u128
    have hat1_lt := hp1.found
    have hat1_ne := hp1.before
    have hat1_le := hp1.idx_le
    by_cases hemp : at1 = nd.DESTS6
    · have hat1_8 : at1.val = 8 := by rw [hemp, hd8]; rfl
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := n.dest_next) (y := 1#usize) (by scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
        (Usize.rem_spec (x := i1) (y := nd.DESTS6) (by rw [hd8]; decide))
      obtain ⟨arr', harr', harr'v⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n.dests n.dest_next { destination := dst, hop := hop } (by simp [dests_len_8]; omega))
      refine ⟨{ n with dests := arr', dest_next := i2 }, n.dest_next,
        { run := ?_, at_lt := hnext, frame := rfl, next_lt := ?_, dests_set := ?_, others_ne := ?_, case := ?_ }⟩
      · unfold nd.Nd.set_dest
        rw [ite_eq_right_of_eq_false _ _ (eq_false hdst_nz), hp0.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hfound), hp1.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hemp)]
        simp [hi1, hi2, harr']
      · dsimp only
        have hmod : i2.val = i1.val % 8 := by simpa [nd.DESTS6] using hi2v
        omega
      · rw [harr'v, array_set_val]
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · right
        have hlt : n.dest_next.val < n.dests.val.length := by rw [dests_len_8]; omega
        let d := n.dests.val[n.dest_next.val]'hlt
        have hget : n.dests.val[n.dest_next.val]? = some d := List.getElem?_eq_getElem hlt
        exact ⟨d, hget, hat1_ne n.dest_next.val (by omega) d hget, hat0_ne n.dest_next.val (by omega) d hget⟩
    · have hat1_lt8 : at1.val < 8 := by
        have : at1.val ≠ 8 := fun e => hemp (UScalar.eq_of_val_eq (by rw [hd8]; exact e))
        omega
      obtain ⟨arr', harr', harr'v⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n.dests at1 { destination := dst, hop := hop } (by simp [dests_len_8]; omega))
      refine ⟨{ n with dests := arr' }, at1,
        { run := ?_, at_lt := hat1_lt8, frame := rfl, next_lt := hnext,
          dests_set := by rw [harr'v, array_set_val], others_ne := ?_, case := ?_ }⟩
      · unfold nd.Nd.set_dest
        rw [ite_eq_right_of_eq_false _ _ (eq_false hdst_nz), hp0.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hfound), hp1.run, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hemp)]
        simp [harr']
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · left; obtain ⟨d, hd, hdz⟩ := hat1_lt hat1_lt8; exact ⟨d, hd, Or.inr hdz⟩
  · have hat0_lt8 : at0.val < 8 := by
      have : at0.val ≠ 8 := fun e => hfound (UScalar.eq_of_val_eq (by rw [hd8]; exact e))
      omega
    obtain ⟨arr', harr', harr'v⟩ := LinkStationSend.ok_of_spec
      (Array.update_spec n.dests at0 { destination := dst, hop := hop } (by simp [dests_len_8]; omega))
    obtain ⟨d0, hd0, hd0_eq⟩ := hat0_lt hat0_lt8
    refine ⟨{ n with dests := arr' }, at0,
      { run := ?_, at_lt := hat0_lt8, frame := rfl, next_lt := hnext,
        dests_set := by rw [harr'v, array_set_val], others_ne := ?_, case := ?_ }⟩
    · unfold nd.Nd.set_dest
      rw [ite_eq_right_of_eq_false _ _ (eq_false hdst_nz), hp0.run, Std.bind_ok]
      simp [hfound, harr']
    · intro j hj hjne d hd heq
      exact hnodup j at0.val hj hat0_lt8 hjne d d0 hd hd0 (heq ▸ hdst_nz) (hd0_eq ▸ hdst_nz) (heq.trans hd0_eq.symm)
    · exact Or.inl ⟨d0, hd0, Or.inl hd0_eq⟩

structure LinkFieldsKept (before after : ArrayLink) : Prop where
  medium : after.medium = before.medium
  address : after.address = before.address
  addresses : after.addresses = before.addresses
  addresses_len : after.addresses_len = before.addresses_len
  neighbours : after.neighbours = before.neighbours
  keep_ms : after.keep_ms = before.keep_ms
  owed_up : after.owed_up = before.owed_up
  owed_up_start : after.owed_up_start = before.owed_up_start
  owed_up_len : after.owed_up_len = before.owed_up_len
  now : after.now = before.now
  unheld_since : after.unheld_since = before.unheld_since
  arp_due : after.arp_due = before.arp_due

structure DestUpdateFields (before after : ArrayNd) : Prop where
  own : after.own = before.own
  own_len : after.own_len = before.own_len
  cache : after.cache = before.cache
  routers : after.routers = before.routers
  base_reachable_ms : after.base_reachable_ms = before.base_reachable_ms
  reachable_ms : after.reachable_ms = before.reachable_ms
  retrans_ms : after.retrans_ms = before.retrans_ms
  cur_hop_limit : after.cur_hop_limit = before.cur_hop_limit
  link_mtu : after.link_mtu = before.link_mtu
  dad_transmits : after.dad_transmits = before.dad_transmits
  loopback : after.loopback = before.loopback
  solicitations : after.solicitations = before.solicitations
  solicit_at : after.solicit_at = before.solicit_at
  enabled : after.enabled = before.enabled
  enabled_at : after.enabled_at = before.enabled_at
  rs_delay : after.rs_delay = before.rs_delay
  last_rs : after.last_rs = before.last_rs
  ns_unheld : after.ns_unheld = before.ns_unheld

/-- What `set_dest_spec` gives about `nd'`, `es`, `q1`. -/
structure SetDestSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (dst : U128) (hop : U128) (nd' : ArrayNd) (es : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) : Prop where
  run : nd.Nd.set_dest Mem s.nd dst hop = ok nd'
  frame : nd' = { s.nd with dests := nd'.dests, dest_next := nd'.dest_next }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  q1_frame : q1 = { q with nd := { q.nd with dest := q1.nd.dest } }
  inv : StateInv c { s with nd := nd' }
      { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of dst) (ip6Of hop) } }

theorem set_dest_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (dst hop : U128)
    (hdst_nz : dst ≠ 0#u128) (hdst_nm : dst.val / 2 ^ 120 ≠ 0xff)
    (hhop_nz : hop ≠ 0#u128) (hhop_nm : hop.val / 2 ^ 120 ≠ 0xff) :
    ∃ nd' es q1, SetDestSpecPost c s q dst hop nd' es q1 := by
  obtain ⟨nd', at2, set_dest_pure_post⟩ :=
    set_dest_pure s.nd dst hop inv.dest_next_lt hdst_nz inv.dests_nodup
  have hset := set_dest_pure_post.run
  have hat2 := set_dest_pure_post.at_lt
  have hnd'_eq := set_dest_pure_post.frame
  have hnext' := set_dest_pure_post.next_lt
  have hdests' := set_dest_pure_post.dests_set
  have hother := set_dest_pure_post.others_ne
  have hcase := set_dest_pure_post.case
  have hlen8 : s.nd.dests.val.length = 8 := dests_len_8 s.nd
  have hat2_len : at2.val < s.nd.dests.val.length := by rw [hlen8]; exact hat2
  have hnodup' : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ d1 d2, nd'.dests.val[i]? = some d1 → nd'.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination := by
    intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
    rw [hdests'] at hd1 hd2
    by_cases hi2 : i = at2.val
    · subst hi2
      rw [List.getElem?_set_self hat2_len] at hd1; cases hd1
      rw [List.getElem?_set_ne hij] at hd2
      exact Ne.symm (hother j hj (Ne.symm hij) d2 hd2)
    · rw [List.getElem?_set_ne (Ne.symm hi2)] at hd1
      by_cases hj2 : j = at2.val
      · subst hj2
        rw [List.getElem?_set_self hat2_len] at hd2; cases hd2
        exact hother i hi hi2 d1 hd1
      · rw [List.getElem?_set_ne (Ne.symm hj2)] at hd2
        exact inv.dests_nodup i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
  have hnonmcast' : ∀ d ∈ nd'.dests.val, d.destination ≠ 0#u128 →
      d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff := by
    intro d hd hnz
    rw [hdests'] at hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hj8 : j < s.nd.dests.val.length := by simpa using hj
    by_cases hja : j = at2.val
    · subst hja; rw [List.getElem_set_self]; exact ⟨hdst_nm, hhop_nz, hhop_nm⟩
    · rw [List.getElem_set_ne (Ne.symm hja)]
      exact inv.dests_nonmcast _ (List.getElem_mem hj8) (by simpa [List.getElem_set_ne (Ne.symm hja)] using hnz)
  have hfind := fun a => find?_set_key nd.Dest6.destination s.nd.dests.val at2.val
    { destination := dst, hop := hop } hat2_len
    (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
    (fun _ j hj hij x hx => hother j (by omega) hij x hx) a
  have hfields_eq : ∀ q' : _root_.Link.Calls.State,
      q' = { q with nd := { q.nd with dest := q'.nd.dest } } →
      (∀ a, q'.nd.dest a =
        (nd'.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
          (fun d => ip6Of d.hop)) →
      StateInv c { s with nd := nd' } q' := by
    intro q' hq' hdeq
    have hnd_f : DestUpdateFields s.nd nd' := by
      rw [hnd'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hq']
    exact
      { inv with
        transmits_eq := by rw [hnd_f.dad_transmits]; exact inv.transmits_eq
        dad_one := by rw [hnd_f.dad_transmits]; exact inv.dad_one
        loopback_s := by rw [hnd_f.loopback]; exact inv.loopback_s
        owed_nd_rel := by
          obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
          exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
        own_len_le := by rw [hnd_f.own_len]; exact inv.own_len_le
        own_nonzero := by rw [hnd_f.own, hnd_f.own_len]; exact inv.own_nonzero
        own_nodup := by rw [hnd_f.own, hnd_f.own_len]; exact inv.own_nodup
        own_eq := by rw [hnd_f.own, hnd_f.own_len]; exact inv.own_eq
        dups_mem := by rw [hnd_f.own, hnd_f.own_len]; exact inv.dups_mem
        own_dad_inv := by rw [hnd_f.own, hnd_f.own_len, hnd_f.retrans_ms]; exact inv.own_dad_inv
        own_refused_inv := by (try rw [hnd_f.own]); (try rw [hnd_f.own_len]); (try rw [hnd_f.retrans_ms]); exact inv.own_refused_inv
        active_count_lt := by rw [hnd_f.cache]; exact inv.active_count_lt
        cache_nodup := by rw [hnd_f.cache]; exact inv.cache_nodup
        cache_nonmcast := by rw [hnd_f.cache]; exact inv.cache_nonmcast
        cache_eq := by rw [hnd_f.cache]; exact inv.cache_eq
        cache_fields := by
          intro nb hnb hnz
          rw [hnd_f.cache] at hnb
          have hcf := inv.cache_fields nb hnb hnz
          simpa [cacheDeadline, hnd_f.reachable_ms, hnd_f.retrans_ms] using hcf
        cache_failed := by rw [hnd_f.cache]; exact inv.cache_failed
        nd_cooldown := by rw [hnd_f.cache]; exact inv.nd_cooldown
        owedNs_perm := by rw [hnd_f.cache]; exact inv.owedNs_perm
        nsTimes_bound := by rw [hnd_f.cache, hnd_f.ns_unheld]; exact inv.nsTimes_bound
        ns_unheld_le := by rw [hnd_f.ns_unheld]; exact inv.ns_unheld_le
        cache_spaced_le_since := by rw [hnd_f.cache]; exact inv.cache_spaced_le_since
        routers_nodup := by rw [hnd_f.routers]; exact inv.routers_nodup
        routers_eq := by rw [hnd_f.routers]; exact inv.routers_eq
        routers_fields := by rw [hnd_f.routers]; exact inv.routers_fields
        dests_nodup := hnodup'
        dests_nonmcast := hnonmcast'
        dest_next_lt := hnext'
        dests_eq := hdeq
        vars_eq := by
          rw [hnd_f.base_reachable_ms, hnd_f.reachable_ms, hnd_f.retrans_ms,
              hnd_f.cur_hop_limit, hnd_f.link_mtu]
          exact inv.vars_eq
        mtu_bounds := by rw [hnd_f.link_mtu]; exact inv.mtu_bounds
        retrans_bounds := by rw [hnd_f.retrans_ms]; exact inv.retrans_bounds
        reachable_bounds := by rw [hnd_f.base_reachable_ms, hnd_f.reachable_ms]; exact inv.reachable_bounds
        enabled_eq := by rw [hnd_f.enabled, hnd_f.enabled_at]; exact inv.enabled_eq
        enabled_inv := by rw [hnd_f.enabled, hnd_f.solicitations, hnd_f.enabled_at, hnd_f.rs_delay]; exact inv.enabled_inv
        rs_len := by rw [hnd_f.solicitations]; exact inv.rs_len
        rs_last := by rw [hnd_f.solicitations, hnd_f.last_rs]; exact inv.rs_last
        rs_solicit_at := by rw [hnd_f.solicit_at, hnd_f.enabled, hnd_f.enabled_at, hnd_f.rs_delay]; exact inv.rs_solicit_at
        due_bound := by
          obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
          refine ⟨by rw [hnd_f.solicit_at]; exact h1,
                  by rw [hnd_f.own, hnd_f.own_len]; exact h2,
                  by rw [hnd_f.cache, hnd_f.retrans_ms]; exact h3,
                  by rw [hnd_f.routers]; exact h4⟩ }
  rcases hcase with ⟨d, hd, hcase1⟩ | ⟨d, hd, hdnz, hdne⟩
  · -- No eviction: 0 steps
    refine ⟨nd', [], q, { run := hset,
                          frame := hnd'_eq,
                          runs := .nil rfl,
                          silent := by simp,
                          q1_frame := rfl,
                          inv := ?_ }⟩
    apply hfields_eq _ rfl
    intro a
    simp only [_root_.Link.Nd.Host.DestinationCache.sent, hdests', hfind a]
    have hd_el : s.nd.dests.val[at2.val]'hat2_len = d := by
      have h := List.getElem?_eq_getElem hat2_len; rw [hd] at h; exact Option.some.inj h.symm
    rw [hd_el]
    by_cases ha : a = ip6Of dst
    · subst ha; simp [hdst_nz]
    · have hne' : ip6Of dst ≠ a := fun e => ha e.symm
      simp only [ha, ↓reduceIte, hne', and_false]
      rcases hcase1 with heq | hz
      · simp [heq, hne', inv.dests_eq]
      · simp [hz, inv.dests_eq]
  · -- Evicting `d.destination ≠ 0` via `.collectDest (ip6Of d.destination)`
    let q1 : _root_.Link.Calls.State :=
      { q with nd := { q.nd with dest := q.nd.dest.collect (ip6Of d.destination) } }
    have hstep : _root_.Link.Calls.Step c q (.collectDest (ip6Of d.destination)) q1 := rfl
    refine ⟨nd', [.collectDest (ip6Of d.destination)], q1, { run := hset,
                                                             frame := hnd'_eq,
                                                             runs := runs_single_step hstep,
                                                             silent := fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
                                                             q1_frame := rfl,
                                                             inv := ?_ }⟩
    apply hfields_eq _ rfl
    intro a
    simp only [q1, _root_.Link.Nd.Host.DestinationCache.sent, _root_.Link.Nd.Host.DestinationCache.collect,
      hdests', hfind a]
    have hd_el : s.nd.dests.val[at2.val]'hat2_len = d := by
      have h := List.getElem?_eq_getElem hat2_len; rw [hd] at h; exact Option.some.inj h.symm
    rw [hd_el]
    by_cases ha : a = ip6Of dst
    · subst ha; simp [hdst_nz]
    · have hne' : ip6Of dst ≠ a := fun e => ha e.symm
      simp only [ha, ↓reduceIte, hne', and_false]
      by_cases had : a = ip6Of d.destination
      · subst had; simp [hdnz]
      · have hned : ip6Of d.destination ≠ a := fun e => had e.symm
        simp [had, hned, inv.dests_eq]

theorem drop_router_loop_spec (router : U128) :
    ∀ (k : Nat) (n : ArrayNd) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ n', nd.Nd.drop_router_loop n router at' = ok n' ∧
        n' = { n with dests := n'.dests } ∧
        (∀ j < 8, n'.dests.val[j]? =
          if at'.val ≤ j then (n.dests.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d)
          else n.dests.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro n at' hk hle
    rw [nd.Nd.drop_router_loop.eq_1]
    have hnot : ¬ (at' < nd.DESTS6) := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨n, rfl, rfl, fun j hj => by
      have hge : ¬ (at'.val ≤ j) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]⟩
  | succ k ih =>
    intro n at' hk hle
    rw [nd.Nd.drop_router_loop.eq_1]
    have hlt : at' < nd.DESTS6 := by simp [nd.DESTS6]; scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.dests.val.length := by rw [dests_len_8]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec n.dests at' (by simp [dests_len_8]; omega))
    rw [hd, Std.bind_ok]
    have hget : n.dests.val[at'.val]? = some d := by rw [List.getElem?_eq_getElem hat8, hdv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by scalar_tac
    by_cases hhop : d.hop = router
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhop)]
      obtain ⟨arr1, harr1, harr1v⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n.dests at' nd.NO_DEST6 (by simp [dests_len_8]; omega))
      rw [harr1, Std.bind_ok, hat1, Std.bind_ok]
      let n1 : ArrayNd := { n with dests := arr1 }
      have hn1_val : n1.dests.val = n.dests.val.set at'.val nd.NO_DEST6 := by
        change arr1.val = _; rw [harr1v, array_set_val]
      obtain ⟨n', hn', hn'_eq, hgets⟩ := ih n1 at1 (by omega) (by omega)
      refine ⟨n', hn', ?_, fun j hj => ?_⟩
      · rw [hn'_eq]
      · rw [hgets j hj]
        by_cases hjeq : j = at'.val
        · subst hjeq
          have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)),
              hn1_val, List.getElem?_set_self hat8, hget]
          simp [hhop]
        · have hne : at'.val ≠ j := Ne.symm hjeq
          have harr_j : n1.dests.val[j]? = n.dests.val[j]? := by
            rw [hn1_val, List.getElem?_set_ne hne]
          by_cases hjgt : at'.val ≤ j
          · have hjgt1 : at1.val ≤ j := by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt), harr_j]
          · have hnot1 : ¬ (at1.val ≤ j) := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt), harr_j]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhop), hat1, Std.bind_ok]
      obtain ⟨n', hn', hn'_eq, hgets⟩ := ih n at1 (by omega) (by omega)
      refine ⟨n', hn', hn'_eq, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)), hget]
        simp [hhop]
      · by_cases hjgt : at'.val ≤ j
        · have hjgt1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt)]
        · have hnot1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt)]

/-- What `drop_router_spec` gives about `n'`. -/
structure DropRouterSpecPost (n : ArrayNd) (router : U128) (n' : ArrayNd) : Prop where
  run : nd.Nd.drop_router Mem n router = ok n'
  frame : n' = { n with dests := n'.dests }
  zero_eq : (router = 0#u128 → n' = n)
  dests_map : (router ≠ 0#u128 →
      n'.dests.val = n.dests.val.map (fun d => if d.hop = router then nd.NO_DEST6 else d))

theorem drop_router_spec (n : ArrayNd) (router : U128) :
    ∃ n', DropRouterSpecPost n router n' := by
  by_cases hz : router = 0#u128
  · refine ⟨n, { run := ?_, frame := rfl, zero_eq := fun _ => rfl, dests_map := fun h => absurd hz h }⟩
    unfold nd.Nd.drop_router
    rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
  · obtain ⟨n', hn', hn'_eq, hgets⟩ := drop_router_loop_spec router 8 n 0#usize (by decide) (by decide)
    refine ⟨n', { run := ?_, frame := hn'_eq, zero_eq := fun h => absurd h hz, dests_map := fun _ => ?_ }⟩
    · unfold nd.Nd.drop_router
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      exact hn'
    · apply List.ext_getElem?
      intro j
      by_cases hj : j < 8
      · have h1 := hgets j hj
        have hz0 : (0#usize).val ≤ j := Nat.zero_le _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hz0)] at h1
        rw [h1, List.getElem?_map]
      · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega),
            List.getElem?_eq_none (by rw [List.length_map, dests_len_8]; omega)]

theorem dests_find?_drop_router (dests : List nd.Dest6) (router : U128) (hrouter_nz : router ≠ 0#u128)
    (hnodup : ∀ i j, i < dests.length → j < dests.length → i ≠ j →
      ∀ d1 d2, dests[i]? = some d1 → dests[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination)
    (a : _root_.Link.Nd.Ip6) :
    ((dests.map (fun d => if d.hop = router then nd.NO_DEST6 else d)).find?
        (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map (fun d => ip6Of d.hop) =
      _root_.Link.Nd.Host.DestinationCache.dropRouter
        (fun x => (dests.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x))).map
          (fun d => ip6Of d.hop))
        (ip6Of router) a := by
  have hnodest : nd.NO_DEST6.destination = 0#u128 := by simp [nd.NO_DEST6]
  unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
  induction dests with
  | nil => simp
  | cons d ds ih =>
    have hnodup_ds : ∀ i j, i < ds.length → j < ds.length → i ≠ j →
        ∀ d1 d2, ds[i]? = some d1 → ds[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination :=
      fun i j hi hj hij d1 d2 h1 h2 =>
        hnodup (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) d1 d2 h1 h2
    simp only [List.map_cons, List.find?_cons]
    by_cases hmatch : (d.destination != 0#u128 && decide (ip6Of d.destination = a)) = true
    · by_cases hhr : d.hop = router
      · have hnone : (ds.map (fun d => if d.hop = router then nd.NO_DEST6 else d)).find?
            (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) = none := by
          rw [List.find?_eq_none]
          intro x hx
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hx
          by_cases h' : d'.hop = router
          · simp [h', hnodest]
          · simp only [h', ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
            intro hnz' heq'
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hmatch
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd'
            exact hnodup 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega)
              d _ rfl (List.getElem?_eq_getElem hj) hmatch.1 hnz' (ip6Of_inj (hmatch.2.trans heq'.symm))
        simp [hhr, hnodest, hmatch, hnone]
      · have hne : ip6Of d.hop ≠ ip6Of router := fun e => hhr (ip6Of_inj e)
        simp [hhr, hmatch, hne]
    · have hmatch_f : (d.destination != 0#u128 && decide (ip6Of d.destination = a)) = false :=
        Bool.eq_false_iff.mpr hmatch
      by_cases hhr : d.hop = router
      · simp only [hhr, ↓reduceIte, hnodest, bne_self_eq_false, Bool.false_and, hmatch_f]
        exact ih hnodup_ds
      · simp only [hhr, ↓reduceIte, hmatch_f]
        exact ih hnodup_ds

end LinkLayerNdCore
