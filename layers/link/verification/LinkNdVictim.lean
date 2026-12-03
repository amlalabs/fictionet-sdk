import LinkLayerState

/-! # The Neighbor Cache place a new entry takes

`nd::Nd::victim(claim)` (native `layers/link/src/nd.rs`): an empty place,
else the lowest ranked place (`nd::place_rank`) that the claim may take and
that is not a listed router's, the oldest of equals. This file reads the
rank and the claim's limit as numbers and proves the scan over the cache
(`victim_loop`) picks such a place, of the least rank among the places the
claim may take. It also holds the update of one slot of a fixed array
through its slice (`as_mut`, `Slice.update`, the back function). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdCore

/-- `nd::place_rank` as a number: lower is given up first. -/
def placeRank (n : nd.Neighbour6) : Nat :=
  if n.failed then 5 else
    match n.entry.reach with
    | .Incomplete => 2
    | .Reachable => 3
    | .Stale => if n.want_ns = .Nothing then 1 else 4
    | .Delay => 4
    | .Probe => 4

/-- `nd::claim_most` as a number: the highest rank a claim may take. -/
def claimMost : nd.Claim → Nat
  | .Peer => 1
  | .Send => 2
  | .Router => 5

theorem placeRank_le (n : nd.Neighbour6) : placeRank n ≤ 5 := by
  unfold placeRank
  split
  · exact le_refl _
  · cases n.entry.reach <;> simp <;> split <;> omega

theorem place_rank_spec (n : nd.Neighbour6) :
    ∃ r, nd.place_rank n = ok r ∧ r.val = placeRank n := by
  unfold nd.place_rank placeRank
  by_cases hf : n.failed
  · simp [hf]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases hw : n.want_ns <;> cases hr : n.entry.reach <;> simp

theorem claim_most_spec (claim : nd.Claim) :
    ∃ m, nd.claim_most claim = ok m ∧ m.val = claimMost claim := by
  cases claim <;> simp [nd.claim_most, claimMost]

/-- A place `most` may take, for the listed routers `listed`. -/
def Takeable (most : Nat) (listed : U128 → Bool) (nb : nd.Neighbour6) : Prop :=
  placeRank nb ≤ most ∧ listed nb.address = false

/-- The scan of `victim`: the result is a place `most` may take, of the least
rank among them, or `8` when there is none. -/
theorem victim_loop_spec (n : ArrayNd) (listed : U128 → Bool)
    (hl : ∀ a, nd.Nd.is_router Mem n a = ok (listed a)) (most : U8) :
    ∀ (k : Nat) (best : Usize) (best_rank : U8) (best_since : U64) (at' : Usize),
      8 - at'.val = k → at'.val ≤ 8 → best.val ≤ 8 →
      (best.val = 8 → best_rank.val = 6) →
      (best.val < 8 → ∃ nb, n.cache.val[best.val]? = some nb ∧
        Takeable most.val listed nb ∧ best_rank.val = placeRank nb) →
      (∀ j < at'.val, ∀ nb, n.cache.val[j]? = some nb → Takeable most.val listed nb →
        best.val < 8 ∧ best_rank.val ≤ placeRank nb) →
      ∃ idx, nd.Nd.victim_loop Mem n.own n.own_len n.cache n.routers n.base_reachable_ms
          n.reachable_ms n.retrans_ms n.cur_hop_limit n.link_mtu n.dad_transmits n.solicitations
          n.solicit_at n.random n.nonces n.generation n.dests n.enabled n.enabled_at n.rs_delay
          n.last_rs n.ns_unheld n.dest_next 8#usize most n.cache.to_slice best best_rank best_since
          at' = ok idx ∧
        idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ nb, n.cache.val[idx.val]? = some nb ∧ Takeable most.val listed nb) ∧
        (∀ j < 8, ∀ nb, n.cache.val[j]? = some nb → Takeable most.val listed nb →
          idx.val < 8 ∧ ∃ v, n.cache.val[idx.val]? = some v ∧ placeRank v ≤ placeRank nb) := by
  have hlen : n.cache.val.length = 8 := n.cache.property
  intro k
  induction k with
  | zero =>
    intro best best_rank best_since at' hk hle hble hb8 hbest hprev
    rw [nd.Nd.victim_loop.eq_1]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨best, rfl, hble, fun h => ?_, fun j hj nb hnb ht => ?_⟩
    · obtain ⟨nb, hnb, ht, -⟩ := hbest h; exact ⟨nb, hnb, ht⟩
    · obtain ⟨hlt, hrank⟩ := hprev j (by omega) nb hnb ht
      obtain ⟨v, hv, -, hvr⟩ := hbest hlt
      exact ⟨hlt, v, hv, hvr ▸ hrank⟩
  | succ k ih =>
    intro best best_rank best_since at' hk hle hble hb8 hbest hprev
    rw [nd.Nd.victim_loop.eq_1]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < n.cache.val.length := by rw [hlen]; omega
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, Array.val_to_slice, hlen]; omega))
    rw [hnb, Std.bind_ok]
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hnbv; rw [hnbv]
    obtain ⟨rank, hrank, hrankv⟩ := place_rank_spec nb
    rw [hrank, Std.bind_ok]
    have hself : ({ own := n.own, own_len := n.own_len, cache := n.cache, routers := n.routers,
        base_reachable_ms := n.base_reachable_ms, reachable_ms := n.reachable_ms,
        retrans_ms := n.retrans_ms, cur_hop_limit := n.cur_hop_limit, link_mtu := n.link_mtu,
        dad_transmits := n.dad_transmits, solicitations := n.solicitations,
        solicit_at := n.solicit_at, random := n.random, nonces := n.nonces,
        generation := n.generation, dests := n.dests, enabled := n.enabled,
        enabled_at := n.enabled_at, rs_delay := n.rs_delay, last_rs := n.last_rs,
        ns_unheld := n.ns_unheld, dest_next := n.dest_next } : ArrayNd) = n := rfl
    rw [hself, hl nb.address, Std.bind_ok]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by scalar_tac
    have hrk5 : rank.val ≤ 5 := hrankv ▸ placeRank_le nb
    by_cases hcond : (((¬ listed nb.address) && (rank <= most)) &&
        ((rank < best_rank) || ((rank = best_rank) && (nb.since < best_since)))) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Std.bind_ok, hat1, Std.bind_ok]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at hcond
      obtain ⟨⟨hnl, hrm⟩, hbetter⟩ := hcond
      have hrm' : rank.val ≤ most.val := by scalar_tac
      have hbetter' : rank.val ≤ best_rank.val := by
        rcases hbetter with h | ⟨h, -⟩
        · have : rank.val < best_rank.val := by scalar_tac
          omega
        · rw [h]
      have htake : Takeable most.val listed nb := ⟨hrankv ▸ hrm', hnl⟩
      obtain ⟨idx, hidx, h1, h2, h3⟩ := ih at' rank nb.since at1 (by omega) (by omega) (by omega)
        (fun h => by omega) (fun _ => ⟨nb, hget, htake, hrankv⟩)
        (fun j hj nb' hnb' ht' => by
          refine ⟨by omega, ?_⟩
          by_cases hje : j = at'.val
          · subst hje; rw [hget] at hnb'; cases hnb'; rw [hrankv]
          · obtain ⟨-, hr⟩ := hprev j (by omega) nb' hnb' ht'
            omega)
      exact ⟨idx, hidx, h1, h2, h3⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok, hat1, Std.bind_ok]
      obtain ⟨idx, hidx, h1, h2, h3⟩ := ih best best_rank best_since at1 (by omega) (by omega) hble
        hb8 hbest
        (fun j hj nb' hnb' ht' => by
          by_cases hje : j = at'.val
          · subst hje; rw [hget] at hnb'; cases hnb'
            obtain ⟨hr, hnl⟩ := ht'
            have hrm : rank ≤ most := by scalar_tac
            have hnotbetter : ¬ (rank < best_rank) := by
              intro h; apply hcond
              simp [hnl, hrm, h]
            have hge : best_rank.val ≤ rank.val := by
              have : ¬ (rank.val < best_rank.val) := fun h => hnotbetter (by scalar_tac)
              omega
            have hb : best.val < 8 := by
              by_contra hb
              have := hb8 (by omega)
              omega
            exact ⟨hb, hrankv ▸ hge⟩
          · exact hprev j (by omega) nb' hnb' ht')
      exact ⟨idx, hidx, h1, h2, h3⟩

/-- One slot of a fixed array written through its slice and the back function. -/
theorem array_slice_update {α : Type} {n : Usize} (a : Std.Array α n) (i : Usize) (x : α)
    (h : i.val < a.val.length) :
    ∃ s2 : Slice α, Slice.update a.to_slice i x = ok s2 ∧ s2.val = a.val.set i.val x ∧
      (arrayMutBack a s2).val = a.val.set i.val x := by
  obtain ⟨s2, hs2, hs2v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec a.to_slice i x (by simpa [Slice.length, Array.val_to_slice] using h))
  have hval : s2.val = a.val.set i.val x := by rw [hs2v]; simp [Array.val_to_slice]
  refine ⟨s2, hs2, hval, ?_⟩
  rw [arrayMutBack_val a s2 (by rw [hval, List.length_set]; exact a.property)]
  exact hval

end LinkLayerNdCore
