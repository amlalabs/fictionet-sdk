import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Elapsed
import Library

/-! # `timers_loop2`: the Default Router List pass of `timers`

`timers_loop2_noop`: the pass changes nothing while every router is live;
`timers_loop2_pure`: it answers and keeps every field but the routers. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

/-- Pure noop spec for `discovery.Link.timers_loop2` when all routers are strictly live. -/
theorem timers_loop2_noop :
    ∀ (m : Nat) (n : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      (∀ j, r.val ≤ j → j < 2 → ∀ rt, n.routers.val[j]? = some rt →
        rt.address ≠ 0#u128 → now.val < rt.since.val + rt.lifetime_ms.val) →
      discovery.Link.timers_loop2 Mem n now r = ok n := by
  intro m; induction m with
  | zero =>
    intro n now r hle hm _
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro n now r hle hm hlive
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice r (by simp [Slice.length, Array.val_to_slice]; omega))
    have hrt_get : n.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [routers_len_2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hcond_f : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = false := by
      by_cases hnz : rt.address ≠ 0#u128
      · have := hlive r.val (le_refl _) hr2 rt hrt_get hnz
        simp [show ¬ (rt.since.val + rt.lifetime_ms.val ≤ now.val) by omega]
      · simp [hnz]
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    rw [discovery.Link.timers_loop2.eq_1]
    simp only [routers_len_eq, Std.bind_ok,
      ite_eq_left hlt, array_as_ref_eq, hrt, elapsed_spec, hcond_f,
      Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hr1]
    exact ih n now r1 (by omega) (by omega) (fun j hj1 hj2 => hlive j (by omega) hj2)

/-- What `timers_loop2_pure` gives about `nd1`. -/
structure TimersLoop2PurePost (nd0 : ArrayNd) (now : U64) (r : Usize) (nd1 : ArrayNd) : Prop where
  run : discovery.Link.timers_loop2 Mem nd0 now r = ok nd1
  own_eq : nd1.own = nd0.own
  own_len_eq : nd1.own_len = nd0.own_len
  cache_eq : nd1.cache = nd0.cache
  retrans_ms_eq : nd1.retrans_ms = nd0.retrans_ms
  reachable_ms_eq : nd1.reachable_ms = nd0.reachable_ms
  solicitations_eq : nd1.solicitations = nd0.solicitations
  solicit_at_eq : nd1.solicit_at = nd0.solicit_at
  enabled_at_eq : nd1.enabled_at = nd0.enabled_at

/-- Pure totality and field-preservation spec for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_pure :
    ∀ (m : Nat) (nd0 : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      ∃ nd1 : ArrayNd, TimersLoop2PurePost nd0 now r nd1 := by
  intro m; induction m with
  | zero =>
    intro nd0 now r hle hm
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    exact ⟨nd0,
      { run := by rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
        own_eq := rfl, own_len_eq := rfl, cache_eq := rfl, retrans_ms_eq := rfl, reachable_ms_eq := rfl
        solicitations_eq := rfl, solicit_at_eq := rfl, enabled_at_eq := rfl }⟩
  | succ m ih =>
    intro nd0 now r hle hm
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec nd0.routers.to_slice r (by simp [Slice.length, Array.val_to_slice]; omega))
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    by_cases hcond : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = true
    · obtain ⟨sl2, hsl2, -⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec nd0.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice]; omega))
      obtain ⟨nd_dr, hdr, hdr_eq, -, -⟩ := drop_router_spec { nd0 with routers := arrayMutBack nd0.routers sl2 } rt.address
      let nd_dr' : ArrayNd := { nd_dr with generation := core.num.U64.wrapping_add nd_dr.generation 1#u64 }
      obtain ⟨nd1, hf⟩ := ih nd_dr' now r1 (by omega) (by omega)
      refine ⟨nd1,
        { run := ?_
          own_eq := hf.own_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          own_len_eq := hf.own_len_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          cache_eq := hf.cache_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          retrans_ms_eq := hf.retrans_ms_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          reachable_ms_eq := hf.reachable_ms_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          solicitations_eq := hf.solicitations_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          solicit_at_eq := hf.solicit_at_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq])
          enabled_at_eq := hf.enabled_at_eq.trans (by dsimp only [nd_dr']; rw [hdr_eq]) }⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok,
        ite_eq_left hlt, array_as_ref_eq, hrt, elapsed_spec, hcond, ↓reduceIte,
        array_as_mut_eq, hsl2, hdr, lift, uncurry_apply_pair, hr1]
      have hnd_repack : ({
          own := nd_dr.own, own_len := nd_dr.own_len, cache := nd_dr.cache, routers := nd_dr.routers,
          base_reachable_ms := nd_dr.base_reachable_ms, reachable_ms := nd_dr.reachable_ms,
          retrans_ms := nd_dr.retrans_ms, cur_hop_limit := nd_dr.cur_hop_limit,
          link_mtu := nd_dr.link_mtu, dad_transmits := nd_dr.dad_transmits,
          solicitations := nd_dr.solicitations,
          solicit_at := nd_dr.solicit_at, random := nd_dr.random, nonces := nd_dr.nonces,
          generation := core.num.U64.wrapping_add nd_dr.generation 1#u64,
          dests := nd_dr.dests, enabled := nd_dr.enabled, enabled_at := nd_dr.enabled_at,
          rs_delay := nd_dr.rs_delay, last_rs := nd_dr.last_rs, ns_unheld := nd_dr.ns_unheld,
          dest_next := nd_dr.dest_next } : ArrayNd) = nd_dr' := by cases nd_dr; rfl
      simpa only [hnd_repack] using hf.run
    · obtain ⟨nd1, hf⟩ := ih nd0 now r1 (by omega) (by omega)
      refine ⟨nd1, { hf with run := ?_ }⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok,
        ite_eq_left hlt, array_as_ref_eq, hrt, elapsed_spec, hcond,
        Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hr1]
      exact hf.run

end LinkLayerNdBridge
