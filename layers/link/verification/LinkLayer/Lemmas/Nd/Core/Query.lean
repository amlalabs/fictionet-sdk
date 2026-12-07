import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Effect.Nd.PlaceRank
import LinkLayer.Effect.Nd.ClaimMost
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `active_count_spec`, `first_empty_loop_spec`, `first_empty_spec`, `is_router_spec`, `victim_loop_spec`, `victim_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem active_count_spec (n : ArrayNd) :
    ∃ r, nd.Nd.active_count Mem n = ok r ∧ r.val = activeCount n.cache.val ∧ r.val ≤ 8 := by
  unfold nd.Nd.active_count
  simp only [array_as_ref_eq, Std.bind_ok]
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
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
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
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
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
  simp only [array_as_ref_eq, Std.bind_ok]
  exact hpost.run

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
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
    rw [hlen2]
    have hnot : ¬ (at' < 2#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff, not_and, not_exists]; intro _ j h1 h2; omega⟩
  | succ k ih =>
    intro at' hk hle
    rw [nd.Nd.is_router_loop.eq_1]
    have hlen2 : n.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
    rw [hlen2]
    have hlt : at' < 2#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat2 : at'.val < n.routers.val.length := by rw [routers_len_2]; omega
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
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
  simp only [array_as_ref_eq, Std.bind_ok]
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

/-- A listed router has a finite expiration deadline. -/
theorem router_none_of_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (idle : s.due = core.num.U64.MAX) (address : _root_.Link.Nd.Ip6) :
    q.nd.routers address = none := by
  rw [inv.routers_eq]
  cases found : s.nd.routers.val.find?
      (fun r => r.address != 0#u128 && decide (ip6Of r.address = address)) with
  | none => rfl
  | some router =>
    exfalso
    have member := List.mem_of_find?_eq_some found
    have matchesAddress := List.find?_some found
    simp only [Bool.and_eq_true, bne_iff_ne] at matchesAddress
    have expiry := (inv.routers_fields router member matchesAddress.1).2
    obtain ⟨_, _, _, routerDue⟩ := inv.due_bound
    have due := routerDue router member matchesAddress.1
    have finite : activeAt (router.since.val + router.lifetime_ms.val) ≤ U64.max - 1 :=
      Nat.min_le_right _ _
    rw [idle, u64_max_val, expiry] at due
    have := u64_max_nat
    omega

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

/-- What `victim_loop_spec` gives about `idx`. -/
structure VictimLoopSpecPost (n : ArrayNd) (most : U8) (best : Usize) (best_rank : U8)
    (best_since : U64) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim_loop Mem n.own n.own_len n.cache n.routers n.base_reachable_ms
    n.reachable_ms n.retrans_ms n.cur_hop_limit n.link_mtu n.dad_transmits
    n.solicitations n.solicit_at n.random n.nonces n.generation n.dests n.enabled n.enabled_at
    n.rs_delay n.last_rs n.ns_unheld n.dest_next 8#usize most n.cache.to_slice
    best best_rank best_since at' = ok idx
  idx_le : idx.val ≤ 8
  found : idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
    nd.Nd.is_router Mem n nb.address = ok false ∧
    (LinkEffect.placeRankValue nb).val ≤ most.val
  all_miss : idx.val = 8 → best.val = 8 ∧
    ∀ j, at'.val ≤ j → j < 8 → ∀ nb, n.cache.val[j]? = some nb →
      nd.Nd.is_router Mem n nb.address = ok true ∨ most.val < (LinkEffect.placeRankValue nb).val

private theorem placeRankValue_lt_six (n : nd.Neighbour6) :
    (LinkEffect.placeRankValue n).val < 6 := by
  unfold LinkEffect.placeRankValue
  cases n.failed
  · cases n.entry.reach
    · simp
    · simp
    · cases n.want_ns <;> simp
    · simp
    · simp
  · simp

theorem victim_loop_spec (n : ArrayNd) (most : U8) :
    ∀ (k : Nat) (best : Usize) (best_rank : U8) (best_since : U64) (at' : Usize),
      8 - at'.val = k → at'.val ≤ 8 → best.val ≤ 8 →
      (best.val = 8 → best_rank.val = 6) →
      (best.val < 8 → ∃ nb, n.cache.val[best.val]? = some nb ∧
        nd.Nd.is_router Mem n nb.address = ok false ∧
        (LinkEffect.placeRankValue nb).val ≤ most.val) →
      ∃ idx, VictimLoopSpecPost n most best best_rank best_since at' idx := by
  intro k
  induction k with
  | zero =>
    intro best best_rank best_since at' hk hle hble _ hbest
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨best, { run := ?_, idx_le := hble, found := hbest,
                    all_miss := fun h8 => ⟨h8, fun _ h1 h2 => by omega⟩ }⟩
    rw [nd.Nd.victim_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro best best_rank best_since at' hk hle hble hbr6 hbest
    have hlt_nat : at'.val < 8 := by omega
    have hlt : at' < 8#usize := by scalar_tac
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; omega)]
      exact congrArg some (by simpa [Array.val_to_slice] using hnbv.symm)
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    have hat1_le : at1.val ≤ 8 := by rw [hat1e]; exact hlt_nat
    have hat1_sub : 8 - at1.val = k := by
      have h8eq : 8 = (k + 1) + at'.val := Nat.eq_add_of_sub_eq hle hk
      rw [hat1e]
      exact Nat.sub_eq_of_eq_add (by rw [h8eq, Nat.add_assoc, Nat.add_comm 1 at'.val])
    have hrank := LinkEffect.place_rank_eq nb
    have hrank_lt6 := placeRankValue_lt_six nb
    set rank := LinkEffect.placeRankValue nb
    have hrouter_eq : nd.Nd.is_router Mem
        { own := n.own, own_len := n.own_len, cache := n.cache, routers := n.routers,
          base_reachable_ms := n.base_reachable_ms, reachable_ms := n.reachable_ms,
          retrans_ms := n.retrans_ms, cur_hop_limit := n.cur_hop_limit,
          link_mtu := n.link_mtu, dad_transmits := n.dad_transmits,
          solicitations := n.solicitations,
          solicit_at := n.solicit_at, random := n.random, nonces := n.nonces, generation := n.generation,
          dests := n.dests, enabled := n.enabled, enabled_at := n.enabled_at,
          rs_delay := n.rs_delay, last_rs := n.last_rs, ns_unheld := n.ns_unheld,
          dest_next := n.dest_next } nb.address = nd.Nd.is_router Mem n nb.address := rfl
    obtain ⟨listed, hlisted⟩ : ∃ listed, nd.Nd.is_router Mem n nb.address = ok listed :=
      ⟨_, is_router_spec n nb.address⟩
    set cond : Bool :=
      ((!listed) && decide (rank <= most)) &&
      (decide (rank < best_rank) || (decide (rank = best_rank) && decide (nb.since < best_since)))
    by_cases hcond : cond = true
    · have hc := hcond
      simp only [cond, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have hlisted_f : listed = false := hc.1.1
      have hle_most : rank.val ≤ most.val := hc.1.2
      obtain ⟨idx, hpost⟩ := ih at' rank nb.since at1 hat1_sub hat1_le hle
        (fun h => absurd h (Nat.ne_of_lt hlt_nat))
        (fun _ => ⟨nb, hget, hlisted_f ▸ hlisted, hle_most⟩)
      have h8 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun heq => absurd (h8 heq).1 (Nat.ne_of_lt hlt_nat) }⟩
      have hite : ((((¬ listed = true) && (rank <= most)) &&
          ((rank < best_rank) || ((rank = best_rank) && (nb.since < best_since)))) = true) := by
        simpa [cond] using hcond
      rw [nd.Nd.victim_loop.eq_1]
      simp only [hlt, ↓reduceIte, hnb, hrank, hrouter_eq, hlisted, hite, hat1, Std.bind_ok]
      exact hpost.run
    · have hcond_f : cond = false := Bool.eq_false_iff.mpr hcond
      obtain ⟨idx, hpost⟩ := ih best best_rank best_since at1 hat1_sub hat1_le hble hbr6 hbest
      have h8 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun heq => ⟨(h8 heq).1, fun j h1 h2 nb' hnb' => ?_⟩ }⟩
      · have hite : ¬ ((((¬ listed = true) && (rank <= most)) &&
            ((rank < best_rank) || ((rank = best_rank) && (nb.since < best_since)))) = true) := by
          simpa [cond] using hcond
        rw [nd.Nd.victim_loop.eq_1]
        simp only [hlt, ↓reduceIte, hnb, hrank, hrouter_eq, hlisted, hite, Bool.false_eq_true, hat1, Std.bind_ok]
        exact hpost.run
      · by_cases hje : j = at'.val
        · subst hje
          rw [hget] at hnb'; cases hnb'
          have hbr : best_rank.val = 6 := hbr6 (h8 heq).1
          have hr_lt_br : rank < best_rank := by scalar_tac
          cases hl : listed with
          | true => exact Or.inl (hl ▸ hlisted)
          | false =>
            right
            by_contra hnot_gt
            have hle_m : rank <= most := by
              change rank.val ≤ most.val
              dsimp only [rank]
              omega
            apply hcond
            simp [cond, hl, hle_m, hr_lt_br]
        · exact (h8 heq).2 j (by omega) h2 nb' hnb'

/-- What `victim_spec` gives about `idx`. -/
structure VictimSpecPost (n : ArrayNd) (claim : nd.Claim) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim Mem n claim = ok idx
  idx_le : idx.val ≤ 8
  found : idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧
    (nb.address = 0#u128 ∨
      (nd.Nd.is_router Mem n nb.address = ok false ∧
        (LinkEffect.placeRankValue nb).val ≤ (LinkEffect.claimMostValue claim).val))
  full : idx.val = 8 → ∀ nb ∈ n.cache.val,
    nb.address ≠ 0#u128 ∧
    (nd.Nd.is_router Mem n nb.address = ok true ∨
      (LinkEffect.claimMostValue claim).val < (LinkEffect.placeRankValue nb).val)

theorem victim_spec (n : ArrayNd) (claim : nd.Claim) :
    ∃ idx, VictimSpecPost n claim idx := by
  obtain ⟨emp, hemp_post⟩ := first_empty_spec n
  have hemp_lt := hemp_post.found
  have hemp_ne := hemp_post.none_before
  by_cases he : emp < 8#usize
  · have hlt : emp.val < 8 := by scalar_tac
    obtain ⟨nb, hnb, hz⟩ := hemp_lt hlt
    refine ⟨emp, { run := ?_, idx_le := hemp_post.idx_le, found := fun _ => ⟨nb, hnb, Or.inl hz⟩,
                   full := fun h => by omega }⟩
    unfold nd.Nd.victim
    rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true he)]
  · have hemp8 : emp.val = 8 := by
      have : ¬ (emp.val < 8) := fun hc => he (by scalar_tac)
      have := hemp_post.idx_le
      omega
    have hpr6 : nd.PLACE_RANKS.val = 6 := by
      unfold nd.PLACE_RANKS; rfl
    obtain ⟨idx, hpost⟩ := victim_loop_spec n (LinkEffect.claimMostValue claim) 8 8#usize
      nd.PLACE_RANKS core.num.U64.MAX 0#usize (by decide) (by decide) (by decide)
      (fun _ => hpr6) (fun h => by scalar_tac)
    have h8 := hpost.all_miss
    refine ⟨idx, { run := ?_, idx_le := hpost.idx_le,
                   found := fun h => let ⟨nb, hget, hnr, hle⟩ := hpost.found h; ⟨nb, hget, Or.inr ⟨hnr, hle⟩⟩,
                   full := fun hidx8 nb hnb => ?_ }⟩
    · unfold nd.Nd.victim
      rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false he), LinkEffect.claim_most_eq, Std.bind_ok]
      simp only [array_as_ref_eq, Std.bind_ok]
      exact hpost.run
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact ⟨hemp_ne j (by omega) _ (List.getElem?_eq_getElem hj),
        (h8 hidx8).2 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)⟩

/-- A listed router can take any unlisted cache row. The neighbour cache
has more rows than the Default Router List. -/
theorem victim_router_has_place {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {idx : Usize}
    (victim : VictimSpecPost s.nd .Router idx) : idx.val < 8 := by
  by_contra hmissing
  have atEnd : idx.val = 8 := by have := victim.idx_le; omega
  have listed (nb : nd.Neighbour6) (member : nb ∈ s.nd.cache.val) :
      nb.address ≠ 0#u128 ∧ ∃ rt ∈ s.nd.routers.val, rt.address = nb.address := by
    obtain ⟨nonzero, known | tooHigh⟩ := victim.full atEnd nb member
    · rw [is_router_spec, ok.injEq, decide_eq_true_eq] at known
      exact known
    · exfalso
      cases hf : nb.failed <;> cases hr : nb.entry.reach <;> cases hs : nb.want_ns <;>
        simp [LinkEffect.placeRankValue, LinkEffect.claimMostValue, hf, hr, hs] at tooHigh
  let peers := s.nd.cache.val.map nd.Neighbour6.address
  have distinct : peers.Nodup := by
    rw [List.nodup_iff_eq_of_getElem_eq]
    intro i j hi hj equal
    have hi' : i < s.nd.cache.val.length := by simpa [peers] using hi
    have hj' : j < s.nd.cache.val.length := by simpa [peers] using hj
    let a := s.nd.cache.val[i]'hi'
    let b := s.nd.cache.val[j]'hj'
    have presentA : a ∈ s.nd.cache.val := List.getElem_mem hi'
    have presentB : b ∈ s.nd.cache.val := List.getElem_mem hj'
    by_contra different
    apply inv.cache_nodup i j (cache_len_8 s.nd ▸ hi') (cache_len_8 s.nd ▸ hj') different a b
      (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')
      (listed a presentA).1 (listed b presentB).1
    simpa [peers, a, b] using equal
  have subset : peers ⊆ s.nd.routers.val.map nd.Router6.address := by
    intro addr member
    obtain ⟨nb, hnb, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, rt, hrt, eqAddr⟩ := listed nb hnb
    exact List.mem_map.mpr ⟨rt, hrt, eqAddr⟩
  have length := distinct.length_le_of_subset subset
  simp [peers] at length

/-- What `dest_place_loop_spec` gives about `idx`. -/
structure DestPlaceLoopSpecPost (n : ArrayNd) (dst : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.dest_place_in_loop n.dests.to_slice dst at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst)
  before : (∀ j, at'.val ≤ j → j < idx.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)

theorem dest_place_loop_spec (n : ArrayNd) (dst : U128) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, DestPlaceLoopSpecPost n dst at' idx := by
  intro k
  have hlen8 : n.dests.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                        found := fun h => by scalar_tac,
                        before := fun j h1 h2 => by scalar_tac }⟩
    rw [nd.dest_place_in_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.dest_place_in_loop n.dests.to_slice dst at' = _ := nd.dest_place_in_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.dests.val.length := by rw [dests_len_8]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.dests.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    rw [hd, Std.bind_ok] at hloop
    have hget : n.dests.val[at'.val]? = some d := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hdv; rw [hdv]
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
  unfold nd.Nd.dest_place nd.dest_place_in
  simp only [array_as_ref_eq, Std.bind_ok]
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
  have hcap8 : n.dests.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
  have hcap_nz : ¬ (8#usize = 0#usize) := by decide
  obtain ⟨at0, hp0⟩ := dest_place_spec n dst
  have hat0_lt := hp0.found
  have hat0_ne := hp0.before
  have hat0_le := hp0.idx_le
  by_cases hfound : at0 = 8#usize
  · have hat0_8 : at0.val = 8 := by rw [hfound]; rfl
    obtain ⟨at1, hp1⟩ := dest_place_spec n 0#u128
    have hat1_lt := hp1.found
    have hat1_ne := hp1.before
    have hat1_le := hp1.idx_le
    by_cases hemp : at1 = 8#usize
    · have hat1_8 : at1.val = 8 := by rw [hemp]; rfl
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := n.dest_next) (y := 1#usize) (by scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
        (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
      obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec n.dests.to_slice n.dest_next { destination := dst, hop := hop }
          (by simp [Slice.length, Array.val_to_slice]; omega))
      let arr' : Std.Array nd.Dest6 8#usize := arrayMutBack n.dests sl'
      have harr'v : arr'.val = n.dests.val.set n.dest_next.val { destination := dst, hop := hop } := by
        have hb : sl'.val = n.dests.val.set n.dest_next.val { destination := dst, hop := hop } := by
          rw [hsl'v, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val n.dests sl' (by rw [hb, List.length_set, dests_len_8]; rfl)).trans hb
      refine ⟨{ n with dests := arr', dest_next := i2 }, n.dest_next,
        { run := ?_, at_lt := hnext, frame := rfl, next_lt := ?_, dests_set := harr'v, others_ne := ?_, case := ?_ }⟩
      · unfold nd.Nd.set_dest
        rw [mem_dests_ref, Std.bind_ok]
        dsimp only
        rw [hcap8, ite_eq_right_of_eq_false _ _ (eq_false hdst_nz),
          ite_eq_right_of_eq_false _ _ (eq_false hcap_nz), hp0.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hfound), hp1.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hemp), hi1, Std.bind_ok, hi2, Std.bind_ok]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, array_as_mut_eq, hsl']
        rfl
      · dsimp only
        have hmod : i2.val = i1.val % 8 := by simpa using hi2v
        omega
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · right
        have hlt : n.dest_next.val < n.dests.val.length := by rw [dests_len_8]; omega
        let d := n.dests.val[n.dest_next.val]'hlt
        have hget : n.dests.val[n.dest_next.val]? = some d := List.getElem?_eq_getElem hlt
        exact ⟨d, hget, hat1_ne n.dest_next.val (by omega) d hget, hat0_ne n.dest_next.val (by omega) d hget⟩
    · have hat1_lt8 : at1.val < 8 := by
        have : at1.val ≠ 8 := fun e => hemp (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec n.dests.to_slice at1 { destination := dst, hop := hop }
          (by simp [Slice.length, Array.val_to_slice]; omega))
      let arr' : Std.Array nd.Dest6 8#usize := arrayMutBack n.dests sl'
      have harr'v : arr'.val = n.dests.val.set at1.val { destination := dst, hop := hop } := by
        have hb : sl'.val = n.dests.val.set at1.val { destination := dst, hop := hop } := by
          rw [hsl'v, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val n.dests sl' (by rw [hb, List.length_set, dests_len_8]; rfl)).trans hb
      refine ⟨{ n with dests := arr' }, at1,
        { run := ?_, at_lt := hat1_lt8, frame := rfl, next_lt := hnext,
          dests_set := harr'v, others_ne := ?_, case := ?_ }⟩
      · unfold nd.Nd.set_dest
        rw [mem_dests_ref, Std.bind_ok]
        dsimp only
        rw [hcap8, ite_eq_right_of_eq_false _ _ (eq_false hdst_nz),
          ite_eq_right_of_eq_false _ _ (eq_false hcap_nz), hp0.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hfound), hp1.run, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hemp)]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, array_as_mut_eq, hsl']
        rfl
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · left; obtain ⟨d, hd, hdz⟩ := hat1_lt hat1_lt8; exact ⟨d, hd, Or.inr hdz⟩
  · have hat0_lt8 : at0.val < 8 := by
      have : at0.val ≠ 8 := fun e => hfound (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec n.dests.to_slice at0 { destination := dst, hop := hop }
        (by simp [Slice.length, Array.val_to_slice]; omega))
    let arr' : Std.Array nd.Dest6 8#usize := arrayMutBack n.dests sl'
    have harr'v : arr'.val = n.dests.val.set at0.val { destination := dst, hop := hop } := by
      have hb : sl'.val = n.dests.val.set at0.val { destination := dst, hop := hop } := by
        rw [hsl'v, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val n.dests sl' (by rw [hb, List.length_set, dests_len_8]; rfl)).trans hb
    obtain ⟨d0, hd0, hd0_eq⟩ := hat0_lt hat0_lt8
    refine ⟨{ n with dests := arr' }, at0,
      { run := ?_, at_lt := hat0_lt8, frame := rfl, next_lt := hnext,
        dests_set := harr'v, others_ne := ?_, case := ?_ }⟩
    · unfold nd.Nd.set_dest
      rw [mem_dests_ref, Std.bind_ok]
      dsimp only
      rw [hcap8, ite_eq_right_of_eq_false _ _ (eq_false hdst_nz),
        ite_eq_right_of_eq_false _ _ (eq_false hcap_nz), hp0.run, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hfound), Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hfound)]
      simp only [Std.bind_ok, Std.uncurry_apply_pair, array_as_mut_eq, hsl']
      rfl
    · intro j hj hjne d hd heq
      exact hnodup j at0.val hj hat0_lt8 hjne d d0 hd hd0 (heq ▸ hdst_nz) (hd0_eq ▸ hdst_nz) (heq.trans hd0_eq.symm)
    · exact Or.inl ⟨d0, hd0, Or.inl hd0_eq⟩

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
    rw [hq']
    exact
      (LinkStateFrame.inv_frame inv [.ndGeneration, .ndDests, .ndDestNext] [.ndDest]
        (by frame_same [hnd'_eq])
        (by frame_same)
        (by
          state_frame_rest
          case destsNodup =>
            exact hnodup'
          case destsNonmcast =>
            exact hnonmcast'
          case destNextLt =>
            exact hnext'
          case destsEq =>
            exact hdeq))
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
    ∀ (k : Nat) (s : Slice nd.Dest6) (at' : Usize),
      s.val.length = 8 → 8 - at'.val = k → at'.val ≤ 8 →
      ∃ s', nd.Nd.drop_router_loop router at' s = ok s' ∧
        s'.val.length = 8 ∧
        (∀ j < 8, s'.val[j]? =
          if at'.val ≤ j then (s.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d)
          else s.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro s at' hlen hk hle
    have hslen : s.len = 8#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    rw [nd.Nd.drop_router_loop.eq_1, hslen]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s, rfl, hlen, fun j hj => by
      have hge : ¬ (at'.val ≤ j) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]⟩
  | succ k ih =>
    intro s at' hlen hk hle
    have hslen : s.len = 8#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    rw [nd.Nd.drop_router_loop.eq_1, hslen]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < s.val.length := by rw [hlen]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s at' (by simp [Slice.length, hlen]; omega))
    rw [hd, Std.bind_ok]
    have hget : s.val[at'.val]? = some d := by rw [List.getElem?_eq_getElem hat8, hdv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by scalar_tac
    by_cases hhop : d.hop = router
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhop)]
      obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s at' nd.NO_DEST6 (by simp [Slice.length, hlen]; omega))
      rw [hsl1, Std.bind_ok, hat1, Std.bind_ok]
      have hsl1_val : sl1.val = s.val.set at'.val nd.NO_DEST6 := by
        rw [hsl1v, slice_set_val]
      have hsl1_len : sl1.val.length = 8 := by rw [hsl1_val, List.length_set, hlen]
      obtain ⟨s', hs', hs'len, hgets⟩ := ih sl1 at1 hsl1_len (by omega) (by omega)
      refine ⟨s', hs', hs'len, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)),
            hsl1_val, List.getElem?_set_self hat8, hget]
        simp [hhop]
      · have hne : at'.val ≠ j := Ne.symm hjeq
        have hsl1_j : sl1.val[j]? = s.val[j]? := by
          rw [hsl1_val, List.getElem?_set_ne hne]
        by_cases hjgt : at'.val ≤ j
        · have hjgt1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt), hsl1_j]
        · have hnot1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt), hsl1_j]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhop), hat1, Std.bind_ok]
      obtain ⟨s', hs', hs'len, hgets⟩ := ih s at1 hlen (by omega) (by omega)
      refine ⟨s', hs', hs'len, fun j hj => ?_⟩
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
  · obtain ⟨s', hs', hs'len, hgets⟩ :=
      drop_router_loop_spec router 8 n.dests.to_slice 0#usize
        (by simp [Array.val_to_slice]) (by decide) (by decide)
    let n' : ArrayNd := { n with dests := arrayMutBack n.dests s' }
    refine ⟨n', { run := ?_, frame := rfl, zero_eq := fun h => absurd h hz, dests_map := fun _ => ?_ }⟩
    · unfold nd.Nd.drop_router
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      simp only [array_as_mut_eq, Std.bind_ok, hs', Std.uncurry_apply_pair]
      rfl
    · have hback : (arrayMutBack n.dests s').val = s'.val :=
        arrayMutBack_val n.dests s' (by rw [hs'len]; rfl)
      apply List.ext_getElem?
      intro j
      change (arrayMutBack n.dests s').val[j]? = _
      rw [hback]
      by_cases hj : j < 8
      · have h1 := hgets j hj
        have hz0 : (0#usize).val ≤ j := Nat.zero_le _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hz0), Array.val_to_slice] at h1
        rw [h1, List.getElem?_map]
      · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by rw [List.length_map, dests_len_8]; omega)]

theorem dests_find?_drop_router (dests : List nd.Dest6) (router : U128)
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

/-- The reading observes the test of a tentative address in the native array. -/
theorem own_test_some {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Nat) (hat : at' < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at']? = some o) (hst : o.state = .Tentative) :
    q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, 0⟩ := by
  unfold _root_.Link.Calls.NdState.test
  rw [inv.own_eq]
  have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
    have h1 : (s.nd.own.val.take s.nd.own_len.val)[at']? = some o := by
      rw [List.getElem?_take_of_lt hat]; exact ho
    exact List.mem_of_getElem? h1
  have hnodup := inv.own_nodup
  let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  suffices h : ∀ l : List nd.Own, (l.map nd.Own.address).Nodup → o ∈ l →
      ((l.filterMap f).findSome? fun (x : _root_.Link.Nd.Host.OwnAddress) =>
          if x.address = ip6Of o.address then
            match x.status with | .tentative d => some d | .assigned _ => none
          else none) = some ⟨o.dad.sent.val, 0⟩ by
    exact h _ hnodup hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro hnd hm
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | htail
    · simp [f, hst]
    · have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem htail)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      cases hx : x.state <;> simp [f, hx, hne_ip, ih hnd.2 htail]

end LinkLayerNdCore
