import LinkLayer.Effect.Nd.PlaceRank
import LinkLayer.Effect.Nd.MayTake
import LinkLayer.Effect.Nd.PlaceAge
import LinkLayer.Lemmas.Nd.Core.Query.Routers.Select
import LinkLayer.Lemmas.Nd.Core.Query.Routers.Report
import LinkLayer.Lemmas.ResCap.Helpers

/-! # Neighbor Discovery cache-victim selection and destination-slot lookup proofs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `victim_loop_spec` gives about `idx`. -/
structure VictimLoopSpecPost (n : lm.NdState) (claim : nd.Claim) (best : Usize) (best_rank : U8)
    (best_age : U64) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim_loop lm.mem n.own n.own_len n.cache n.routers n.base_reachable_ms
    n.reachable_ms n.retrans_ms n.cur_hop_limit n.link_mtu n.dad_transmits
    n.solicitations n.solicit_at n.random n.nonces n.generation n.router_told n.router_next n.dests n.enabled n.enabled_at
    n.rs_delay n.last_rs n.ns_unheld n.dest_next claim n.cache.to_slice.len n.cache.to_slice
    best best_rank best_age at' = ok idx
  idx_le : idx.val ≤ n.cache.val.length
  found : idx.val < n.cache.val.length → ∃ nb, n.cache.val[idx.val]? = some nb ∧
    (nd.Nd.is_router lm.mem n nb.address = ok false ∨ nb.failed = true) ∧
    LinkEffect.mayTake claim (LinkEffect.placeRankValue nb) = true
  all_miss : idx.val = n.cache.val.length → best.val = n.cache.val.length ∧
    ∀ j, at'.val ≤ j → j < n.cache.val.length → ∀ nb, n.cache.val[j]? = some nb →
      (nd.Nd.is_router lm.mem n nb.address = ok true ∧ nb.failed = false) ∨
        LinkEffect.mayTake claim (LinkEffect.placeRankValue nb) = false

private theorem placeRankValue_lt_five (n : nd.Neighbour6) :
    (LinkEffect.placeRankValue n).val < 5 := by
  unfold LinkEffect.placeRankValue
  cases n.failed
  · cases n.entry.reach
    · simp
    · simp
    · cases n.want_ns <;> simp
    · simp
    · simp
  · simp

theorem victim_loop_spec (n : lm.NdState) (claim : nd.Claim) :
    ∀ (k : Nat) (best : Usize) (best_rank : U8) (best_age : U64) (at' : Usize),
      n.cache.val.length - at'.val = k → at'.val ≤ n.cache.val.length → best.val ≤ n.cache.val.length →
      (best.val = n.cache.val.length → best_rank.val = 5) →
      (best.val < n.cache.val.length → ∃ nb, n.cache.val[best.val]? = some nb ∧
        (nd.Nd.is_router lm.mem n nb.address = ok false ∨ nb.failed = true) ∧
        LinkEffect.mayTake claim (LinkEffect.placeRankValue nb) = true) →
      ∃ idx, VictimLoopSpecPost n claim best best_rank best_age at' idx := by
  intro k
  induction k with
  | zero =>
    intro best best_rank best_age at' hk hle hble _ hbest
    have hnot : ¬ (at' < n.cache.to_slice.len) := by scalar_tac
    refine ⟨best, { run := ?_, idx_le := hble, found := hbest,
                    all_miss := fun h8 => ⟨h8, fun _ h1 h2 => by omega⟩ }⟩
    rw [nd.Nd.victim_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro best best_rank best_age at' hk hle hble hbr6 hbest
    have hlt_nat : at'.val < n.cache.val.length := by omega
    have hlt : at' < n.cache.to_slice.len := by scalar_tac
    obtain ⟨nb, hnb, hnbv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.cache.to_slice at' (by simp [Slice.length, cache_slice_val]; omega))
    have hget : n.cache.val[at'.val]? = some nb := by
      rw [List.getElem?_eq_getElem (by omega)]
      exact congrArg some (by simpa [cache_slice_val] using hnbv.symm)
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have h1v : (1#usize).val = 1 := rfl
    have hat1e : at1.val = at'.val + 1 := by rw [hat1v, h1v]
    have hat1_le : at1.val ≤ n.cache.val.length := by rw [hat1e]; exact hlt_nat
    have hat1_sub : n.cache.val.length - at1.val = k := by
      have h8eq : n.cache.val.length = (k + 1) + at'.val := Nat.eq_add_of_sub_eq hle hk
      rw [hat1e]
      exact Nat.sub_eq_of_eq_add (by rw [h8eq, Nat.add_assoc, Nat.add_comm 1 at'.val])
    have hrank := LinkEffect.place_rank_eq nb
    have hrank_lt := placeRankValue_lt_five nb
    obtain ⟨age, hage⟩ := LinkEffect.place_age_returns nb
    have htake := LinkEffect.may_take_eq claim (LinkEffect.placeRankValue nb)
    set rank := LinkEffect.placeRankValue nb
    have hrouter_eq : nd.Nd.is_router lm.mem
        { own := n.own, own_len := n.own_len, cache := n.cache, routers := n.routers,
          base_reachable_ms := n.base_reachable_ms, reachable_ms := n.reachable_ms,
          retrans_ms := n.retrans_ms, cur_hop_limit := n.cur_hop_limit,
          link_mtu := n.link_mtu, dad_transmits := n.dad_transmits,
          solicitations := n.solicitations,
          solicit_at := n.solicit_at, random := n.random, nonces := n.nonces, generation := n.generation,
          router_told := n.router_told, router_next := n.router_next, dests := n.dests, enabled := n.enabled, enabled_at := n.enabled_at,
          rs_delay := n.rs_delay, last_rs := n.last_rs, ns_unheld := n.ns_unheld,
          dest_next := n.dest_next } nb.address = nd.Nd.is_router lm.mem n nb.address := rfl
    obtain ⟨listed, hlisted⟩ : ∃ listed, nd.Nd.is_router lm.mem n nb.address = ok listed :=
      ⟨_, is_router_spec n nb.address⟩
    set cond : Bool :=
      ((!(listed && !nb.failed)) && LinkEffect.mayTake claim rank) &&
      (decide (rank < best_rank) || (decide (rank = best_rank) && decide (age < best_age)))
    by_cases hcond : cond = true
    · have hc := hcond
      simp only [cond, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false'] at hc
      have free : listed = false ∨ nb.failed = true := hc.1.1
      have htaken : LinkEffect.mayTake claim rank = true := hc.1.2
      obtain ⟨idx, hpost⟩ := ih at' rank age at1 hat1_sub hat1_le hle
        (fun h => absurd h (Nat.ne_of_lt hlt_nat))
        (fun _ => ⟨nb, hget, free.imp_left fun (is : listed = false) => is ▸ hlisted, htaken⟩)
      have h8 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun heq => absurd (h8 heq).1 (Nat.ne_of_lt hlt_nat) }⟩
      have hite : ((((¬ (listed && (¬ nb.failed = true)) = true) && LinkEffect.mayTake claim rank) &&
          ((rank < best_rank) || ((rank = best_rank) && (age < best_age)))) = true) := by
        simpa [cond] using hcond
      rw [nd.Nd.victim_loop.eq_1]
      simp only [hlt, ↓reduceIte, hnb, hrank, hrouter_eq, hlisted, hage, htake, hite, hat1, Std.bind_ok]
      exact hpost.run
    · have hcond_f : cond = false := Bool.eq_false_iff.mpr hcond
      obtain ⟨idx, hpost⟩ := ih best best_rank best_age at1 hat1_sub hat1_le hble hbr6 hbest
      have h8 := hpost.all_miss
      refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                     all_miss := fun heq => ⟨(h8 heq).1, fun j h1 h2 nb' hnb' => ?_⟩ }⟩
      · have hite : ¬ ((((¬ (listed && (¬ nb.failed = true)) = true) && LinkEffect.mayTake claim rank) &&
            ((rank < best_rank) || ((rank = best_rank) && (age < best_age)))) = true) := by
          simpa [cond] using hcond
        rw [nd.Nd.victim_loop.eq_1]
        simp only [hlt, ↓reduceIte, hnb, hrank, hrouter_eq, hlisted, hage, htake, hite, Bool.false_eq_true, hat1, Std.bind_ok]
        exact hpost.run
      · by_cases hje : j = at'.val
        · subst hje
          rw [hget] at hnb'; cases hnb'
          have hbr : best_rank.val = 5 := hbr6 (h8 heq).1
          have hr_lt_br : rank < best_rank := by scalar_tac
          by_cases kept : listed = true ∧ nb.failed = false
          · exact Or.inl ⟨kept.1 ▸ hlisted, kept.2⟩
          · refine Or.inr (Bool.eq_false_iff.mpr fun (taken : LinkEffect.mayTake claim rank = true) => hcond ?_)
            simp_all [cond]
        · exact (h8 heq).2 j (by omega) h2 nb' hnb'

/-- What `victim_spec` gives about `idx`. -/
structure VictimSpecPost (n : lm.NdState) (claim : nd.Claim) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.victim lm.mem n claim = ok idx
  idx_le : idx.val ≤ n.cache.val.length
  found : idx.val < n.cache.val.length → ∃ nb, n.cache.val[idx.val]? = some nb ∧
    (nb.address = 0#u128 ∨
      ((nd.Nd.is_router lm.mem n nb.address = ok false ∨ nb.failed = true) ∧
        LinkEffect.mayTake claim (LinkEffect.placeRankValue nb) = true))
  full : idx.val = n.cache.val.length → ∀ nb ∈ n.cache.val,
    nb.address ≠ 0#u128 ∧
    ((nd.Nd.is_router lm.mem n nb.address = ok true ∧ nb.failed = false) ∨
      LinkEffect.mayTake claim (LinkEffect.placeRankValue nb) = false)
  empty : (∃ nb ∈ n.cache.val, nb.address = 0#u128) → ∀ nb, n.cache.val[idx.val]? = some nb → nb.address = 0#u128

theorem victim_spec (n : lm.NdState) (claim : nd.Claim) :
    ∃ idx, VictimSpecPost n claim idx := by
  obtain ⟨emp, hemp_post⟩ := first_empty_spec n
  have hemp_lt := hemp_post.found
  have hemp_ne := hemp_post.none_before
  by_cases he : emp < n.cache.to_slice.len
  · have hlt : emp.val < n.cache.val.length := by scalar_tac
    obtain ⟨nb, hnb, hz⟩ := hemp_lt hlt
    refine ⟨emp, { run := ?_, idx_le := hemp_post.idx_le, found := fun _ => ⟨nb, hnb, Or.inl hz⟩,
                   full := fun h => by omega,
                   empty := fun _ nb' read => Option.some.inj (hnb.symm.trans read) ▸ hz }⟩
    unfold nd.Nd.victim
    rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true he)]
  · have hemp8 : emp.val = n.cache.val.length := by
      have : ¬ (emp.val < n.cache.val.length) := fun hc => he (by scalar_tac)
      have := hemp_post.idx_le
      omega
    have hranks : nd.PLACE_RANKS.val = 5 := by
      unfold nd.PLACE_RANKS; rfl
    obtain ⟨idx, hpost⟩ := victim_loop_spec n claim n.cache.val.length n.cache.to_slice.len
      nd.PLACE_RANKS core.num.U64.MAX 0#usize (by simp) (by simp) (by simp)
      (fun _ => hranks) (fun h => by scalar_tac)
    have h8 := hpost.all_miss
    refine ⟨idx, { run := ?_, idx_le := hpost.idx_le,
                   found := fun h => let ⟨nb, hget, hnr, hle⟩ := hpost.found h; ⟨nb, hget, Or.inr ⟨hnr, hle⟩⟩,
                   full := fun hidx8 nb hnb => ?_,
                   empty := fun ⟨nb, hnb, zero⟩ => ?_ }⟩
    · unfold nd.Nd.victim
      rw [cache_len_eq, Std.bind_ok, hemp_post.run, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false he)]
      simp only [link_places, Std.bind_ok]
      exact hpost.run
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      exact ⟨hemp_ne j (by omega) _ (List.getElem?_eq_getElem hj),
        (h8 hidx8).2 j (Nat.zero_le _) hj _ (List.getElem?_eq_getElem hj)⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      exact absurd zero (hemp_ne j (by rw [hemp8]; exact hj) _ (List.getElem?_eq_getElem hj))

/-- The neighbour cache has more rows than the Default Router List, so they
are not all routers of the list. -/
theorem not_all_listed {s : lm.State} (nodup : LinkLayerResCap.CacheNodup s) (more : 2 < s.nd.cache.val.length)
    (all : ∀ nb ∈ s.nd.cache.val, nd.Nd.is_router lm.mem s.nd nb.address = ok true) : False := by
  have listed (nb : nd.Neighbour6) (member : nb ∈ s.nd.cache.val) :
      nb.address ≠ 0#u128 ∧ ∃ rt ∈ s.nd.routers.val, rt.address = nb.address := by
    have known := all nb member
    rwa [is_router_spec, ok.injEq, decide_eq_true_eq] at known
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
    apply nodup i j (hi') (hj') different a b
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
  omega

/-- A listed router can take any row but a listed router's whose lookup has not failed. -/
theorem victim_router_has_place {s : lm.State} (nodup : LinkLayerResCap.CacheNodup s) (more : 2 < s.nd.cache.val.length)
    {idx : Usize}
    (victim : VictimSpecPost s.nd .Router idx) : idx.val < s.nd.cache.val.length := by
  by_contra missing
  exact not_all_listed nodup more fun nb member =>
    ((victim.full (by have := victim.idx_le; omega) nb member).2.resolve_right (by simp [LinkEffect.mayTake])).1

/-- A packet to send finds no place only while a lookup is under way. -/
theorem lookup_of_no_place {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {claim : nd.Claim} {idx : Usize}
    (sends : claim ≠ .Peer) (victim : VictimSpecPost s.nd claim idx) (none_ : idx.val = s.nd.cache.val.length) :
    0 < activeCount s.nd.cache.val := by
  by_contra idle
  have quiet := List.countP_eq_zero.mp (Nat.eq_zero_of_not_pos idle)
  refine not_all_listed inv.cache_nodup inv.notice_places.room.neighbour6 fun nb member => ?_
  obtain ⟨nonzero, known | kept⟩ := victim.full none_ nb member
  · exact known.1
  · have still := quiet nb member
    cases claim <;> cases live : nb.failed <;> cases reach : nb.entry.reach <;> cases solicits : nb.want_ns <;>
      simp_all [LinkEffect.placeRankValue, LinkEffect.mayTake]

/-- What `dest_place_loop_spec` gives about `idx`. -/
structure DestPlaceLoopSpecPost (n : lm.NdState) (dst : U128) (at' : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.dest_place_in_loop n.dests.to_slice dst at' = ok idx
  ge : at'.val ≤ idx.val
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst)
  before : (∀ j, at'.val ≤ j → j < idx.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)

end LinkLayerNdCore
