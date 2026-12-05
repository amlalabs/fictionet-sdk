import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `router_place_spec`, `router_victim_spec`, `router_lifetime_spec`, `same_reach_spec`, `note_ns_evicted_spec`, `readActions`, and more. -/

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

/-- What `router_place_spec` gives about `idx`. -/
structure RouterPlaceSpecPost (s : ArrayLink) (router : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.router_place Mem s router = ok idx
  le : idx.val ≤ 2
  found : (idx.val < 2 → ∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address = router)
  before : (∀ j < idx.val, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router)

theorem router_place_spec (s : ArrayLink) (router : U128) :
    ∃ idx, RouterPlaceSpecPost s router idx := by
  obtain ⟨idx, hpost⟩ :=
    router_place_loop_spec s.nd.routers.to_slice router (by simp [Array.val_to_slice, routers_len_2]) 2 0#usize (by decide) (by decide)
  have hlt := hpost.found
  have hne := hpost.skipped
  refine ⟨idx, { run := ?_, le := hpost.le, found := fun h => by simpa [Array.val_to_slice] using hlt h,
                 before := fun j hj r hr => hne j (Nat.zero_le _) hj r (by simpa [Array.val_to_slice] using hr) }⟩
  unfold discovery.Link.router_place
  simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
  exact hpost.run

theorem router_victim_spec (s : ArrayLink) :
    ∃ idx, discovery.Link.router_victim Mem s = ok idx ∧
      idx.val < 2 ∧
      ((∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address = 0#u128) ∨
        (∀ j < 2, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ 0#u128)) := by
  unfold discovery.Link.router_victim
  obtain ⟨emp, router_place_post⟩ := router_place_spec s 0#u128
  have hemp := router_place_post.run
  have hemp_le := router_place_post.le
  have hemp_lt := router_place_post.found
  have hemp_ne := router_place_post.before
  rw [hemp, Std.bind_ok, routers_len_eq, Std.bind_ok]
  by_cases hlt : emp < 2#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hlt2 : emp.val < 2 := by scalar_tac
    exact ⟨emp, rfl, hlt2, Or.inl (hemp_lt hlt2)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    have hemp2 : emp.val = 2 := by
      have : ¬ (emp.val < 2) := fun h => hlt (by scalar_tac)
      omega
    simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok]
    obtain ⟨r0, hr0, hr0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice, routers_len_2]))
    rw [hr0, Std.bind_ok]
    -- Unroll `router_victim_loop` for 2 iterations (`r = 1`, then `r = 2`)
    rw [discovery.Link.router_victim_loop.eq_1]
    have hlen2 : s.nd.routers.to_slice.len = 2#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, routers_len_2]
    rw [hlen2]
    have h12 : (1#usize : Usize) < 2#usize := by decide
    rw [ite_eq_left_of_eq_true _ _ (eq_true h12)]
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice 1#usize (by simp [Slice.length, Array.val_to_slice, routers_len_2]))
    rw [hr1, Std.bind_ok]
    obtain ⟨u2, hu2, hu2v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    have hu2_eq : u2 = 2#usize := UScalar.eq_of_val_eq (by rw [hu2v]; rfl)
    subst hu2_eq
    have hnot2 : ¬ ((2#usize : Usize) < 2#usize) := by decide
    by_cases hcmp : r1.until < r0.until
    · refine ⟨1#usize, ?_, by decide, Or.inr (fun j hj => hemp_ne j (by omega))⟩
      simp only [hcmp, ↓reduceIte, Std.bind_ok, hu2]
      change discovery.Link.router_victim_loop s.nd.routers.to_slice 1#usize r1.until 2#usize = ok 1#usize
      rw [discovery.Link.router_victim_loop.eq_1, hlen2, ite_eq_right_of_eq_false _ _ (eq_false hnot2)]
    · refine ⟨0#usize, ?_, by decide, Or.inr (fun j hj => hemp_ne j (by omega))⟩
      simp only [hcmp, ↓reduceIte, Std.bind_ok, hu2]
      change discovery.Link.router_victim_loop s.nd.routers.to_slice 0#usize r0.until 2#usize = ok 0#usize
      rw [discovery.Link.router_victim_loop.eq_1, hlen2, ite_eq_right_of_eq_false _ _ (eq_false hnot2)]

/-- Pure + optional `.collectRouter` spec for `discovery.Link.router_lifetime` (called after
`Step.nd` RA updates `q.nd.routers` and `q.nd.dest` for `router`, when all prior routers were live). -/
theorem router_lifetime_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (router : U128) (seconds : U16)
    (hrouter_nz : router ≠ 0#u128)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    let q_ra : _root_.Link.Calls.State :=
      if seconds = 0#u16 then
        { q with nd := { q.nd with
            routers := fun x => if x = ip6Of router then none else q.nd.routers x
            dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } }
      else
        { q with nd := { q.nd with
            routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } }
    ∃ s' es q',
      discovery.Link.router_lifetime Mem s s.now router seconds = ok s' ∧
      s' = { s with
        nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation }
        due := s'.due } ∧
      Machines.Rfc.Runs (fun x => x = q_ra) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, ∃ a, e = .collectRouter s.now.val a) ∧
      (∃ m, (q_ra.nd.missedDeadline = true → m = true) ∧
        q' = { q_ra with nd := { q_ra.nd with routers := q'.nd.routers, dest := q'.nd.dest, missedDeadline := m } }) ∧
      StateInv c s' q' := by
  intro q_ra
  unfold discovery.Link.router_lifetime
  obtain ⟨at0, router_place_post⟩ := router_place_spec s router
  have hat0 := router_place_post.run
  have hat0_le := router_place_post.le
  have hat0_lt := router_place_post.found
  have hat0_ne := router_place_post.before
  rw [hat0, Std.bind_ok]
  have hrlen2 : s.nd.routers.val.length = 2 := routers_len_2 s.nd
  by_cases hsec : seconds = 0#u16
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsec), routers_len_eq, Std.bind_ok]
    have hqra_eq : q_ra = { q with nd := { q.nd with
        routers := fun x => if x = ip6Of router then none else q.nd.routers x
        dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } } := by
      simp [q_ra, hsec]
    by_cases hfound : at0 < 2#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfound)]
      have hat0_2 : at0.val < 2 := by scalar_tac
      obtain ⟨r0, hr0, hr0_eq⟩ := hat0_lt hat0_2
      simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok]
      obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.nd.routers.to_slice at0 nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
      let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack s.nd.routers sl1
      have hr_arr_val : r_arr.val = s.nd.routers.val.set at0.val nd.NO_ROUTER6 := by
        have hb : sl1.val = s.nd.routers.val.set at0.val nd.NO_ROUTER6 := by rw [hsl1v, slice_set_val, Array.val_to_slice]
        rw [arrayMutBack_val s.nd.routers sl1 (by rw [hb, List.length_set, hrlen2]; rfl), hb]
      obtain ⟨n1, drop_router_post⟩ := drop_router_spec { s.nd with routers := r_arr } router
      have hdrop := drop_router_post.run
      have hn1_eq := drop_router_post.frame
      have hdrop_map := drop_router_post.dests_map
      let s' : ArrayLink := { s with nd := { n1 with generation := core.num.U64.wrapping_add n1.generation 1#u64 } }
      have hrl_exec : (let (s1, as_mut_back) := (s.nd.routers.to_slice, arrayMutBack s.nd.routers)
          do
          let s2 ← Slice.update s1 at0 nd.NO_ROUTER6
          let n ← nd.Nd.drop_router Mem { s.nd with routers := as_mut_back s2 } router
          let i ← lift (core.num.U64.wrapping_add n.generation 1#u64)
          ok { s with nd := { n with generation := i } }) = ok s' := by
        change (do
          let s2 ← Slice.update s.nd.routers.to_slice at0 nd.NO_ROUTER6
          let n ← nd.Nd.drop_router Mem { s.nd with routers := arrayMutBack s.nd.routers s2 } router
          let i ← lift (core.num.U64.wrapping_add n.generation 1#u64)
          ok { s with nd := { n with generation := i } }) = ok s'
        rw [hsl1, Std.bind_ok]
        change (do
          let n ← nd.Nd.drop_router Mem { s.nd with routers := r_arr } router
          let i ← lift (core.num.U64.wrapping_add n.generation 1#u64)
          ok { s with nd := { n with generation := i } }) = ok s'
        rw [hdrop, Std.bind_ok]; simp only [lift, bind_tc_ok, Std.bind_ok]; rfl
      have hwas_some : (q.nd.routers (ip6Of router)).isSome = true := by
        have h := is_router_iff inv router
        rw [is_router_spec, ok.injEq] at h
        rw [← h, decide_eq_true_eq]
        exact ⟨hrouter_nz, r0, List.mem_of_getElem? hr0, hr0_eq⟩
      have hnd_eq : s'.nd = { s.nd with routers := r_arr, dests := n1.dests, generation := s'.nd.generation } := by
        cases n1; simp only [nd.Nd.mk.injEq] at hn1_eq
        rcases hn1_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
      have hn1_dmap : n1.dests.val = s.nd.dests.val.map (fun d => if d.hop = router then nd.NO_DEST6 else d) :=
        hdrop_map hrouter_nz
      have hnodup_r' : ∀ i j, i < 2 → j < 2 → i ≠ j →
          ∀ r1 r2, s'.nd.routers.val[i]? = some r1 → s'.nd.routers.val[j]? = some r2 →
            r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address := by
        intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val] at hr1 hr2
        by_cases hi0 : i = at0.val
        · subst hi0; rw [List.getElem?_set_self (by omega)] at hr1; cases hr1; simp [nd.NO_ROUTER6] at h1nz
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hr1
          by_cases hj0 : j = at0.val
          · subst hj0; rw [List.getElem?_set_self (by omega)] at hr2; cases hr2; simp [nd.NO_ROUTER6] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hr2
            exact inv.routers_nodup i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
      have hrouters_eq' : ∀ a, q_ra.nd.routers a =
          (s'.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
            (fun r => r.since.val + r.lifetime_ms.val) := by
        intro a
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hqra_eq, hrs, hr_arr_val]
        dsimp only
        rw [find?_set_key nd.Router6.address s.nd.routers.val at0.val nd.NO_ROUTER6 (by omega)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
          (fun h => by simp [nd.NO_ROUTER6] at h) a]
        have hr0_el : s.nd.routers.val[at0.val]'(by omega) = r0 := by
          have h := List.getElem?_eq_getElem (by omega : at0.val < s.nd.routers.val.length)
          rw [hr0] at h; exact Option.some.inj h.symm
        rw [hr0_el, hr0_eq]
        by_cases ha : a = ip6Of router
        · subst ha; simp [nd.NO_ROUTER6, hrouter_nz]
        · have hne : ip6Of router ≠ a := fun e => ha e.symm
          simp [nd.NO_ROUTER6, ha, hne, inv.routers_eq]
      have hrouters_f' : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
          r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val) := by
        intro r hr hnz
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val] at hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < s.nd.routers.val.length := by simpa using hj
        by_cases hja : j = at0.val
        · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_ROUTER6] at hnz
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          exact inv.routers_fields _ (List.getElem_mem hj2) hnz
      have hdests_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j →
          ∀ d1 d2, s'.nd.dests.val[i]? = some d1 → s'.nd.dests.val[j]? = some d2 →
            d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination := by
        intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hds, hn1_dmap, List.getElem?_map] at hd1 hd2
        cases h1 : s.nd.dests.val[i]? with
        | none => rw [h1] at hd1; simp at hd1
        | some x1 =>
          rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
          cases h2 : s.nd.dests.val[j]? with
          | none => rw [h2] at hd2; simp at hd2
          | some x2 =>
            rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
            split_ifs at hd1 with hh1
            · subst hd1; simp [nd.NO_DEST6] at h1nz
            · split_ifs at hd2 with hh2
              · subst hd2; simp [nd.NO_DEST6] at h2nz
              · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
      have hdests_nm' : ∀ d ∈ s'.nd.dests.val, d.destination ≠ 0#u128 →
          d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff := by
        intro d hd hnz
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hds, hn1_dmap] at hd
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        split_ifs at hnz ⊢ with hh
        · simp [nd.NO_DEST6] at hnz
        · exact inv.dests_nonmcast x hx hnz
      have hdests_eq' : ∀ a, q_ra.nd.dest a =
          (s'.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
            (fun d => ip6Of d.hop) := by
        intro a
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hqra_eq, hwas_some, hds, hn1_dmap]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        rw [dests_find?_drop_router s.nd.dests.val router hrouter_nz
          (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
        unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
        rw [inv.dests_eq a]
      refine ⟨s', [], q_ra, hrl_exec, by change s' = _; simp only [s']; congr 1; rw [hn1_eq],
        .nil rfl, by simp, ⟨q_ra.nd.missedDeadline, id, rfl⟩, ?_⟩
      rw [hqra_eq] at hrouters_eq' hdests_eq' ⊢
      exact
        { inv with
          transmits_eq := by rw [hnd_eq]; exact inv.transmits_eq
          dad_one := by rw [hnd_eq]; exact inv.dad_one
          loopback_s := by rw [hnd_eq]; exact inv.loopback_s
          owed_nd_rel := by
            obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
            exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
          own_len_le := by rw [hnd_eq]; exact inv.own_len_le
          own_nonzero := by rw [hnd_eq]; exact inv.own_nonzero
          own_nodup := by rw [hnd_eq]; exact inv.own_nodup
          own_eq := by rw [hnd_eq]; exact inv.own_eq
          dups_mem := by rw [hnd_eq]; exact inv.dups_mem
          own_dad_inv := by rw [hnd_eq]; exact inv.own_dad_inv
          own_refused_inv := by (try rw [hnd_eq]); exact inv.own_refused_inv
          active_count_lt := by rw [hnd_eq]; exact inv.active_count_lt
          cache_nodup := by rw [hnd_eq]; exact inv.cache_nodup
          cache_nonmcast := by rw [hnd_eq]; exact inv.cache_nonmcast
          cache_eq := by rw [hnd_eq]; exact inv.cache_eq
          cache_fields := by rw [hnd_eq]; exact inv.cache_fields
          cache_failed := by rw [hnd_eq]; exact inv.cache_failed
          nd_cooldown := by rw [hnd_eq]; exact inv.nd_cooldown
          owedNs_perm := by rw [hnd_eq]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hnd_eq]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hnd_eq]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hnd_eq]; exact inv.cache_spaced_le_since
          routers_nodup := hnodup_r'
          routers_eq := hrouters_eq'
          routers_fields := hrouters_f'
          dests_nodup := hdests_nodup'
          dests_nonmcast := hdests_nm'
          dest_next_lt := by rw [hnd_eq]; exact inv.dest_next_lt
          dests_eq := hdests_eq'
          vars_eq := by rw [hnd_eq]; exact inv.vars_eq
          mtu_bounds := by rw [hnd_eq]; exact inv.mtu_bounds
          retrans_bounds := by rw [hnd_eq]; exact inv.retrans_bounds
          reachable_bounds := by rw [hnd_eq]; exact inv.reachable_bounds
          enabled_eq := by rw [hnd_eq]; exact inv.enabled_eq
          enabled_inv := by rw [hnd_eq]; exact inv.enabled_inv
          rs_len := by rw [hnd_eq]; exact inv.rs_len
          rs_last := by rw [hnd_eq]; exact inv.rs_last
          rs_solicit_at := by rw [hnd_eq]; exact inv.rs_solicit_at
          due_bound := by
            obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
            refine ⟨by rw [hnd_eq]; exact h1, by rw [hnd_eq]; exact h2, by rw [hnd_eq]; exact h3, ?_⟩
            intro r hr hnz
            have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
            rw [hrs, hr_arr_val] at hr
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
            have hj2 : j < s.nd.routers.val.length := by simpa using hj
            by_cases hja : j = at0.val
            · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_ROUTER6] at hnz
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              exact h4 _ (List.getElem_mem hj2) hnz }
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfound)]
      have hat0_2 : at0.val = 2 := by
        have : ¬ (at0.val < 2) := fun h => hfound (by scalar_tac)
        omega
      have hnone : q.nd.routers (ip6Of router) = none := by
        rw [inv.routers_eq, Option.map_eq_none_iff, List.find?_eq_none]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < 2 := by omega
        have hne := hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro _ heq; exact hne (ip6Of_inj heq)
      have hqra_id : q_ra = q := by
        rw [hqra_eq, hnone]
        cases q with
        | mk arp a4 d nd =>
          dsimp only; congr 1
          cases nd; dsimp only; congr 1
          funext a; split_ifs with ha
          · subst ha; exact hnone.symm
          · rfl
      refine ⟨s, [], q_ra, rfl, rfl, .nil rfl, by simp, ⟨q_ra.nd.missedDeadline, id, rfl⟩, ?_⟩
      rw [hqra_id]; exact inv
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsec)]
    have hqra_eq : q_ra = { q with nd := { q.nd with
        routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } } := by
      simp [q_ra, hsec]
    have hsec_pos : 0 < seconds.val := by
      by_contra h0; apply hsec; apply UScalar.eq_of_val_eq
      have h0v : (0#u16).val = 0 := rfl; omega
    simp only [lift, Std.bind_ok]
    have hcast_val : (UScalar.cast .U64 seconds).val = seconds.val := by
      have hb := seconds.hBounds; simp [UScalarTy.numBits] at hb
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨lm, hlm, hlmv⟩ := LinkStationSend.ok_of_spec
      (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 seconds) (by
        have hsb := seconds.hBounds; have hm64 := u64_max_nat; simp [UScalarTy.numBits] at hsb
        have h1000 : (1000#u64).val = 1000 := rfl
        rw [h1000, hcast_val]; omega))
    have hlm_val : lm.val = 1000 * seconds.val := by
      have : (1000#u64).val = 1000 := rfl
      rw [hlmv, this, hcast_val]
    rw [hlm, Std.bind_ok]
    obtain ⟨unt, hunt, huntv, _⟩ := active_at_val (core.num.U64.saturating_add s.now lm)
    have hunt_val : unt.val = activeAt (s.now.val + lm.val) := by
      rw [huntv, u64_saturating_add_val]; unfold activeAt; omega
    rw [hunt, Std.bind_ok, routers_len_eq, Std.bind_ok]
    -- Both cases (`at0 = 2` vs `at0 < 2`) produce `(n_pre, at1, es, q')` and then update `routers[at1]` and `schedule unt`.
    have hbranch : ∃ (n_pre : ArrayNd) (at1 : Usize) (es : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) (m : Bool),
        (if at0 = 2#usize then do
          let at2 ← discovery.Link.router_victim Mem s
          let s1 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref s.nd.routers
          let r ← Slice.index_usize s1 at2
          let n1 ← if r.address != 0#u128 then nd.Nd.drop_router Mem s.nd r.address else ok s.nd
          ok ({ n1 with generation := core.num.U64.wrapping_add n1.generation 1#u64 }, at2)
        else ok (s.nd, at0)) = ok (n_pre, at1) ∧
        at1.val < 2 ∧
        n_pre = { s.nd with dests := n_pre.dests, generation := n_pre.generation } ∧
        (∀ j < 2, j ≠ at1.val → ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router) ∧
        Machines.Rfc.Runs (fun x => x = q_ra) (_root_.Link.Calls.Step c) es q1 ∧
        (∀ e ∈ es, ∃ a, e = .collectRouter s.now.val a) ∧
        (q_ra.nd.missedDeadline = true → m = true) ∧
        q1 = { q_ra with nd := { q_ra.nd with routers := q1.nd.routers, dest := q1.nd.dest, missedDeadline := m } } ∧
        (∀ a, q1.nd.routers a =
          ((s.nd.routers.val.set at1.val { address := router, since := s.now, lifetime_ms := lm, «until» := unt }).find?
            (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map (fun r => r.since.val + r.lifetime_ms.val)) ∧
        (∀ i j, i < 8 → j < 8 → i ≠ j → ∀ d1 d2, n_pre.dests.val[i]? = some d1 → n_pre.dests.val[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) ∧
        (∀ d ∈ n_pre.dests.val, d.destination ≠ 0#u128 →
          d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff) ∧
        (∀ a, q1.nd.dest a =
          (n_pre.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map (fun d => ip6Of d.hop)) := by
      by_cases hnotfound : at0 = 2#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnotfound)]
        have hat0_2 : at0.val = 2 := by rw [hnotfound]; rfl
        obtain ⟨at2, hat2, hat2_lt, hvictim⟩ := router_victim_spec s
        rw [hat2, Std.bind_ok, mem_routers_ref, Std.bind_ok]
        obtain ⟨rv, hrv, hrvv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.routers.to_slice at2 (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
        rw [hrv, Std.bind_ok]
        have hget_v : s.nd.routers.val[at2.val]? = some rv := by
          rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hrvv; rw [hrvv]
        have hrv_el : s.nd.routers.val[at2.val]'(by omega) = rv := by
          have h := List.getElem?_eq_getElem (by omega : at2.val < s.nd.routers.val.length)
          rw [hget_v] at h; exact Option.some.inj h.symm
        by_cases hrv_nz : rv.address ≠ 0#u128
        · have hrv_nzb : (rv.address != 0#u128) = true := bne_iff_ne.mpr hrv_nz
          rw [ite_eq_left_of_eq_true _ _ (eq_true hrv_nzb)]
          obtain ⟨n1, drop_router_post⟩ := drop_router_spec s.nd rv.address
          have hdrop := drop_router_post.run
          have hn1_eq := drop_router_post.frame
          have hdrop_map := drop_router_post.dests_map
          have hn1_dmap : n1.dests.val = s.nd.dests.val.map (fun d => if d.hop = rv.address then nd.NO_DEST6 else d) :=
            hdrop_map hrv_nz
          rw [hdrop, Std.bind_ok]
          simp only [lift, Std.bind_ok]
          -- Both slots are non-zero (by `hvictim`), and the OTHER slot `1 - at2.val` is live,
          -- and `router` is newly live in `q_ra`, so `Step.collectRouter s.now (ip6Of rv.address)` fires!
          have hall_nz : ∀ j < 2, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ 0#u128 := by
            rcases hvictim with ⟨r', hr', hz⟩ | hall
            · rw [hget_v] at hr'; cases hr'; exact absurd hz hrv_nz
            · exact hall
          let other_idx : Nat := 1 - at2.val
          have hoth_lt : other_idx < 2 := by omega
          have hoth_ne : other_idx ≠ at2.val := by omega
          let r_oth := s.nd.routers.val[other_idx]'(by omega)
          have hoth_get : s.nd.routers.val[other_idx]? = some r_oth := List.getElem?_eq_getElem (by omega)
          have hoth_nz : r_oth.address ≠ 0#u128 := hall_nz other_idx hoth_lt r_oth hoth_get
          have hoth_ne_v : r_oth.address ≠ rv.address :=
            inv.routers_nodup other_idx at2.val hoth_lt hat2_lt hoth_ne r_oth rv hoth_get hget_v hoth_nz hrv_nz
          have hoth_ne_rt : r_oth.address ≠ router := hat0_ne other_idx (by omega) r_oth hoth_get
          have hrv_ne_rt : rv.address ≠ router := hat0_ne at2.val (by omega) rv hget_v
          have hoth_live : s.now.val < r_oth.since.val + r_oth.lifetime_ms.val :=
            hlive r_oth (List.mem_of_getElem? hoth_get) hoth_nz
          have hoth_in_q : q.nd.routers (ip6Of r_oth.address) = some (r_oth.since.val + r_oth.lifetime_ms.val) := by
            rw [inv.routers_eq]
            have hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of r_oth.address)) = some r_oth := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by simp [hoth_nz], other_idx, by omega, rfl, fun j hj => ?_⟩
              have hj2 : j < 2 := by omega
              have hjne : j ≠ other_idx := by omega
              rw [Bool.not_eq_true', Bool.eq_false_iff]
              intro ht; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
              exact inv.routers_nodup j other_idx hj2 hoth_lt hjne _ _ (List.getElem?_eq_getElem (by omega)) hoth_get ht.1 hoth_nz (ip6Of_inj ht.2)
            rw [hf]; rfl
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q_ra.nd s.now.val
          let q1 : _root_.Link.Calls.State :=
            { q_ra.at s.now.val with nd := { q_ra.nd with
                routers := fun x => if x = ip6Of rv.address then none else q_ra.nd.routers x
                dest := q_ra.nd.dest.dropRouter (ip6Of rv.address)
                missedDeadline := m } }
          have hq1_eq : q1 = { q_ra with nd := { q_ra.nd with
              routers := fun x => if x = ip6Of rv.address then none else q_ra.nd.routers x
              dest := q_ra.nd.dest.dropRouter (ip6Of rv.address)
              missedDeadline := m } } := by
            cases q with
            | mk arp a4 d nd =>
              cases arp with
              | mk tb ak ow clk =>
                have hclk := inv.clock_eq; dsimp only at hclk; subst hclk
                simp only [q1, q_ra, hsec, ↓reduceIte, _root_.Link.Calls.State.at]
          have hstep : _root_.Link.Calls.Step c q_ra (.collectRouter s.now.val (ip6Of rv.address)) q1 := by
            refine LinkStep.collectRouter_iff.mpr ⟨m,
              { clock_le := by rw [hqra_eq]; exact le_of_eq inv.clock_eq
                others_live := ⟨ip6Of r_oth.address, ip6Of router, fun e => hoth_ne_rt (ip6Of_inj e),
                    fun e => hoth_ne_v (ip6Of_inj e), fun e => hrv_ne_rt (ip6Of_inj e).symm, ?_, ?_⟩
                missed := hm
                next := rfl }⟩
            · rw [hqra_eq]; dsimp only
              have hne : ip6Of r_oth.address ≠ ip6Of router := fun e => hoth_ne_rt (ip6Of_inj e)
              simp [hne, hoth_in_q, hoth_live]
            · rw [hqra_eq]; dsimp only
              simp [show s.now.val < s.now.val + 1000 * seconds.val by omega]
          refine ⟨{ n1 with generation := core.num.U64.wrapping_add n1.generation 1#u64 }, at2,
            [.collectRouter s.now.val (ip6Of rv.address)], q1, m,
            rfl, hat2_lt, by rw [hn1_eq], fun j hj _ r hr => hat0_ne j (by omega) r hr,
            runs_single_step hstep,
            fun e he => by simp at he; subst he; exact ⟨_, rfl⟩,
            fun h => hm.mpr (Or.inl h), hq1_eq, ?_, ?_, ?_, ?_⟩
          · intro a
            rw [hq1_eq, hqra_eq]; dsimp only
            rw [find?_set_key nd.Router6.address s.nd.routers.val at2.val
              { address := router, since := s.now, lifetime_ms := lm, «until» := unt } (by omega)
              (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
              (fun _ j hj _ x hx => hat0_ne j (by omega) x hx) a, hrv_el]
            by_cases ha : a = ip6Of router
            · subst ha
              have hne : ip6Of router ≠ ip6Of rv.address := fun e => hrv_ne_rt (ip6Of_inj e).symm
              simp [hne, hrouter_nz, hlm_val]
            · have hne_r : ip6Of router ≠ a := fun e => ha e.symm
              by_cases hav : a = ip6Of rv.address
              · subst hav; simp [ha, hne_r, hrv_nz]
              · have hne_v : ip6Of rv.address ≠ a := fun e => hav e.symm
                simp [ha, hne_r, hav, hne_v, inv.routers_eq]
          · intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
            dsimp only at hd1 hd2
            rw [hn1_dmap, List.getElem?_map] at hd1 hd2
            cases h1 : s.nd.dests.val[i]? with
            | none => rw [h1] at hd1; simp at hd1
            | some x1 =>
              rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
              cases h2 : s.nd.dests.val[j]? with
              | none => rw [h2] at hd2; simp at hd2
              | some x2 =>
                rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
                split_ifs at hd1 with hh1
                · subst hd1; simp [nd.NO_DEST6] at h1nz
                · split_ifs at hd2 with hh2
                  · subst hd2; simp [nd.NO_DEST6] at h2nz
                  · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
          · intro d hd hnz
            dsimp only at hd
            rw [hn1_dmap] at hd
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
            split_ifs at hnz ⊢ with hh
            · simp [nd.NO_DEST6] at hnz
            · exact inv.dests_nonmcast x hx hnz
          · intro a
            rw [hq1_eq, hqra_eq]; dsimp only
            rw [hn1_dmap, dests_find?_drop_router s.nd.dests.val rv.address hrv_nz
              (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
            unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
            rw [inv.dests_eq a]
        · have hrv_z : rv.address = 0#u128 := by by_contra h; exact hrv_nz h
          have hrv_nzb : ¬ ((rv.address != 0#u128) = true) := by simp [hrv_z]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hrv_nzb)]
          simp only [lift, Std.bind_ok]
          refine ⟨{ s.nd with generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }, at2,
            [], q_ra, q_ra.nd.missedDeadline, rfl, hat2_lt, rfl, fun j hj _ r hr => hat0_ne j (by omega) r hr,
            .nil rfl, by simp, id, rfl, ?_, inv.dests_nodup, inv.dests_nonmcast, by rw [hqra_eq]; exact inv.dests_eq⟩
          intro a
          rw [hqra_eq]; dsimp only
          rw [find?_set_key nd.Router6.address s.nd.routers.val at2.val
            { address := router, since := s.now, lifetime_ms := lm, «until» := unt } (by omega)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
            (fun _ j hj _ x hx => hat0_ne j (by omega) x hx) a, hrv_el, hrv_z]
          by_cases ha : a = ip6Of router
          · subst ha; simp [hrouter_nz, hlm_val]
          · have hne : ip6Of router ≠ a := fun e => ha e.symm
            simp [ha, hne, inv.routers_eq]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnotfound)]
        have hat0_lt2 : at0.val < 2 := by
          have : at0.val ≠ 2 := fun e => hnotfound (UScalar.eq_of_val_eq e)
          omega
        obtain ⟨r0, hr0, hr0_eq⟩ := hat0_lt hat0_lt2
        have hr0_el : s.nd.routers.val[at0.val]'(by omega) = r0 := by
          have h := List.getElem?_eq_getElem (by omega : at0.val < s.nd.routers.val.length)
          rw [hr0] at h; exact Option.some.inj h.symm
        have hother : ∀ j < 2, j ≠ at0.val → ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router := by
          intro j hj hjne r hr heq
          exact inv.routers_nodup j at0.val hj hat0_lt2 hjne r r0 hr hr0 (heq ▸ hrouter_nz) (hr0_eq ▸ hrouter_nz) (heq.trans hr0_eq.symm)
        refine ⟨s.nd, at0, [], q_ra, q_ra.nd.missedDeadline, rfl, hat0_lt2, rfl, hother,
          .nil rfl, by simp, id, rfl, ?_, inv.dests_nodup, inv.dests_nonmcast, by rw [hqra_eq]; exact inv.dests_eq⟩
        intro a
        rw [hqra_eq]; dsimp only
        rw [find?_set_key nd.Router6.address s.nd.routers.val at0.val
          { address := router, since := s.now, lifetime_ms := lm, «until» := unt } (by omega)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
          (fun _ j hj hjne x hx => hother j (by omega) hjne x hx) a, hr0_el, hr0_eq]
        by_cases ha : a = ip6Of router
        · subst ha; simp [hrouter_nz, hlm_val]
        · have hne : ip6Of router ≠ a := fun e => ha e.symm
          simp [ha, hne, inv.routers_eq]
    obtain ⟨n_pre, at1, es, q1, m, hbr, hat1_lt, hn_pre_eq, hother, hruns, hsil, hm_mono, hq1_eq,
      hrouters_eq', hdests_nodup', hdests_nm', hdests_eq'⟩ := hbranch
    have hpre_r : n_pre.routers = s.nd.routers := by rw [hn_pre_eq]
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec n_pre.routers.to_slice at1
        { address := router, since := s.now, lifetime_ms := lm, «until» := unt }
        (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack n_pre.routers sl1
    have hr_arr_val : r_arr.val = s.nd.routers.val.set at1.val
        { address := router, since := s.now, lifetime_ms := lm, «until» := unt } := by
      have hb : sl1.val = n_pre.routers.val.set at1.val
          { address := router, since := s.now, lifetime_ms := lm, «until» := unt } := by
        rw [hsl1v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val n_pre.routers sl1 (by rw [hb, List.length_set, routers_len_2]; rfl), hb, hpre_r]
    let s1 : ArrayLink := { s with nd := { n_pre with routers := r_arr } }
    have hs' := schedule_spec s1 unt
    let s' : ArrayLink := { s1 with due := if unt < s1.due then unt else s1.due }
    have hs'_due_val : s'.due.val = min s.due.val unt.val := by
      change (if unt < s.due then unt else s.due).val = min s.due.val unt.val
      by_cases h : unt < s.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have hlt : unt.val < s.due.val := h
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        have hge : s.due.val ≤ unt.val := Nat.not_lt.mp h
        omega
    have hs'_nd : s'.nd = { s.nd with routers := r_arr, dests := n_pre.dests, generation := n_pre.generation } := by
      change { n_pre with routers := r_arr } = _; rw [hn_pre_eq]
    have hnodup_r' : ∀ i j, i < 2 → j < 2 → i ≠ j →
        ∀ r1 r2, s'.nd.routers.val[i]? = some r1 → s'.nd.routers.val[j]? = some r2 →
          r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address := by
      intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
      have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
      rw [hrs, hr_arr_val] at hr1 hr2
      by_cases hi1 : i = at1.val
      · subst hi1; rw [List.getElem?_set_self (by omega)] at hr1; cases hr1
        rw [List.getElem?_set_ne hij] at hr2
        exact Ne.symm (hother j hj (Ne.symm hij) r2 hr2)
      · rw [List.getElem?_set_ne (Ne.symm hi1)] at hr1
        by_cases hj1 : j = at1.val
        · subst hj1; rw [List.getElem?_set_self (by omega)] at hr2; cases hr2
          exact hother i hi hi1 r1 hr1
        · rw [List.getElem?_set_ne (Ne.symm hj1)] at hr2
          exact inv.routers_nodup i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
    have hrouters_f' : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
        r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val) := by
      intro r hr hnz
      have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
      rw [hrs, hr_arr_val] at hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj2 : j < s.nd.routers.val.length := by simpa using hj
      by_cases hja : j = at1.val
      · subst hja; rw [List.getElem_set_self]; exact ⟨le_refl _, hunt_val⟩
      · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
        exact inv.routers_fields _ (List.getElem_mem hj2) hnz
    have hdue' : dueBound s' := by
      obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
      have hs'_due_le : s'.due.val ≤ s.due.val ∧ s'.due.val ≤ unt.val := by omega
      refine ⟨by rw [hs'_nd]; dsimp only; omega,
              fun i hi o ho ht => by rw [hs'_nd] at hi ho; exact Nat.le_trans hs'_due_le.1 (h2 i hi o ho ht),
              fun n hn hnz => by
                rw [hs'_nd] at hn ⊢
                obtain ⟨ha, hb⟩ := h3 n hn hnz
                exact ⟨Nat.le_trans hs'_due_le.1 ha, fun hwn => Nat.le_trans hs'_due_le.1 (hb hwn)⟩,
              fun r hr hnz => ?_⟩
      have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
      rw [hrs, hr_arr_val] at hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      have hj2 : j < s.nd.routers.val.length := by simpa using hj
      by_cases hja : j = at1.val
      · subst hja; rw [List.getElem_set_self]; exact hs'_due_le.2
      · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
        exact Nat.le_trans hs'_due_le.1 (h4 _ (List.getElem_mem hj2) hnz)
    refine ⟨s', es, q1, ?_, ?_, hruns, hsil, ⟨m, hm_mono, hq1_eq⟩, ?_⟩
    · refine Eq.trans (congrArg (· >>= _) hbr) ?_
      rw [bind_tc_ok]
      change (do
        let (s1_, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut n_pre.routers
        let s2 ← Slice.update s1_ at1 { address := router, since := s.now, lifetime_ms := lm, «until» := unt }
        Link.schedule Mem { s with nd := { n_pre with routers := as_mut_back s2 } } unt) = ok s'
      rw [array_as_mut_eq, Std.bind_ok]
      change (do
        let s2 ← Slice.update n_pre.routers.to_slice at1 { address := router, since := s.now, lifetime_ms := lm, «until» := unt }
        Link.schedule Mem { s with nd := { n_pre with routers := arrayMutBack n_pre.routers s2 } } unt) = ok s'
      rw [hsl1, Std.bind_ok]
      exact hs'
    · change { s with nd := s'.nd, due := s'.due } = _
      rw [hs'_nd]
    · have hinv_m := inv.with_missedDeadline m (by rw [hqra_eq] at hm_mono; exact hm_mono)
      have hsf_fields : LinkFieldsKept s s' ∧
          s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      obtain ⟨hsf, hsf_owed, hsf_owed_start, hsf_owed_len⟩ := hsf_fields
      rw [hq1_eq, hqra_eq] at hrouters_eq' hdests_eq' ⊢
      exact
        { hinv_m with
          medium := hsf.medium.trans inv.medium
          station_hw := by rw [hsf.address]; exact inv.station_hw
          station_mac := by rw [hsf.address]; exact inv.station_mac
          station_timeout := by rw [hsf.keep_ms]; exact inv.station_timeout
          keep_ms_eq := by rw [hsf.keep_ms]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
          dad_one := by rw [hs'_nd]; exact inv.dad_one
          loopback_s := by rw [hs'_nd]; exact inv.loopback_s
          clock_eq := by rw [hsf.now]; exact inv.clock_eq
          addrs4_len := by rw [hsf.addresses_len]; exact inv.addrs4_len
          addrs4_nodup := by rw [hsf.addresses, hsf.addresses_len]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hsf.addresses, hsf.addresses_len]; exact inv.addrs4_eq
          nb_nodup := by rw [hsf.neighbours]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hsf.neighbours, hsf.keep_ms, hsf.now]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hsf.neighbours, hsf.keep_ms, hsf.now, hsf.unheld_since]; exact inv.table_in_nb
          table_pro := by rw [hsf.now]; exact inv.table_pro
          asked_bound := by rw [hsf.neighbours, hsf.now]; exact inv.asked_bound
          nb_asked_le := by rw [hsf.neighbours, hsf.now]; exact inv.nb_asked_le
          unheld_le := by rw [hsf.now, hsf.unheld_since]; exact inv.unheld_le
          arp_due_bound := by rw [hsf.addresses_len, hsf.neighbours, hsf.keep_ms, hsf.unheld_since, hsf.arp_due]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hsf.neighbours]; exact inv.nb_want_unicast
          owed_start_lt := by rw [hsf_owed_start]; exact inv.owed_start_lt
          owed_len_le := by rw [hsf_owed_len]; exact inv.owed_len_le
          owed_arp_rel := by rw [hsf.address, hsf_owed, hsf_owed_start, hsf_owed_len]; exact inv.owed_arp_rel
          owed_nd_rel := by
            obtain ⟨dr, lv, hp, hd, hl⟩ := hinv_m.owed_nd_rel
            rw [hsf.address, hsf_owed, hsf_owed_start, hsf_owed_len, hsf.now]
            exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
          owed_up_start_lt := by rw [hsf.owed_up_start]; exact inv.owed_up_start_lt
          owed_up_len_le := by rw [hsf.owed_up_len]; exact inv.owed_up_len_le
          owed_up_eq := by rw [hsf.owed_up, hsf.owed_up_start, hsf.owed_up_len]; exact inv.owed_up_eq
          own_len_le := by rw [hs'_nd]; exact inv.own_len_le
          own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
          own_nodup := by rw [hs'_nd]; exact inv.own_nodup
          own_eq := by rw [hs'_nd]; exact inv.own_eq
          dups_mem := by rw [hs'_nd]; exact inv.dups_mem
          own_dad_inv := by rw [hs'_nd, hsf.now]; exact inv.own_dad_inv
          own_refused_inv := by (try rw [hs'_nd]); (try rw [hsf.now]); exact inv.own_refused_inv
          active_count_lt := by rw [hs'_nd]; exact inv.active_count_lt
          cache_nodup := by rw [hs'_nd]; exact inv.cache_nodup
          cache_nonmcast := by rw [hs'_nd]; exact inv.cache_nonmcast
          cache_eq := by rw [hs'_nd]; exact inv.cache_eq
          cache_fields := by rw [hs'_nd, hsf.now]; exact inv.cache_fields
          cache_failed := by rw [hs'_nd]; exact inv.cache_failed
          nd_cooldown := by rw [hs'_nd, hsf.now]; exact inv.nd_cooldown
          owedNs_perm := by rw [hs'_nd]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hs'_nd]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hs'_nd, hsf.now]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hs'_nd]; exact inv.cache_spaced_le_since
          retransChangedAt_le := by rw [hsf.now]; exact inv.retransChangedAt_le
          routers_nodup := hnodup_r'
          routers_eq := by intro a; rw [hs'_nd]; dsimp only; rw [hr_arr_val]; exact hrouters_eq' a
          routers_fields := by rw [hsf.now]; exact hrouters_f'
          dests_nodup := by rw [hs'_nd]; exact hdests_nodup'
          dests_nonmcast := by rw [hs'_nd]; exact hdests_nm'
          dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
          dests_eq := by rw [hs'_nd]; exact hdests_eq'
          vars_eq := by rw [hs'_nd]; exact inv.vars_eq
          mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
          enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
          enabled_inv := by rw [hs'_nd, hsf.now]; exact inv.enabled_inv
          rs_len := by rw [hs'_nd, hsf.now]; exact inv.rs_len
          rs_last := by rw [hs'_nd, hsf.now]; exact inv.rs_last
          rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
          due_bound := hdue' }

/-! ### Core ND helpers: `same_reach`, `note_ns_evicted`, `report`, `parameters`, `missedAt` -/

theorem same_reach_spec (a b : nd.Reach) :
    discovery.same_reach a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

theorem note_ns_evicted_spec (s : ArrayLink) (ns_spaced_from : When) :
    discovery.Link.note_ns_evicted Mem s ns_spaced_from =
      ok { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld ns_spaced_from } } := by
  unfold discovery.Link.note_ns_evicted
  rw [when_latest_spec, Std.bind_ok]; rfl

/-- Read `nd.Actions` to the RFC action list, matching `LinkNdHostRfc`'s `actions⟦·⟧`. -/
def readActions (a : nd.Actions) : List _root_.Link.Nd.Host.Action :=
  (match a.routers with | .Remove => [.removeRouter] | .Keep => []) ++
  (match a.solicit with | .Multicast => [.multicastNs] | .Unicast => [.unicastNs] | .Nothing => []) ++
  (match a.queued with | .Send => [.sendQueued] | .Unreachable => [.addressUnreachable] | .Keep => [])

theorem readReach_inj {a b : nd.Reach} (h : readReach a = readReach b) : a = b := by
  cases a <;> cases b <;> simp [readReach] at h ⊢

/-- If `missedAt c q.nd s.now.val m` holds and the `dropped` expired-anycast list of
`inv.owed_nd_rel` is nonempty, then `m = true` (because any entry in `dropped` already makes
`q.nd.missedDeadline = true ∨ q.nd.Overdue c s.now.val`). -/
theorem missedAt_of_dropped_mem {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    m = true := by
  unfold _root_.Link.Calls.missedAt at hm
  rw [hm]
  rcases hdrop x hx with hmd | ⟨hanyc, hres, hexp⟩
  · exact Or.inl hmd
  · right
    refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hanyc, hres, hexp⟩)))⟩
    exact hperm.symm.subset (List.mem_append_left live hx)

theorem report_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ rep, discovery.Link.report Mem s address = ok rep ∧
      rep.map readAddressReport = q.reportOf (bytes16 address) := by
  unfold discovery.Link.report _root_.Link.Calls.State.reportOf
  obtain ⟨at', own_place_post⟩ := own_place_spec s.nd address inv.own_len_le
  have hat' := own_place_post.run
  have hat'_le := own_place_post.le
  have hat'_lt := own_place_post.before
  have hat'_ne := own_place_post.found
  rw [hat', Std.bind_ok]
  have hown_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, own_len_4]; have := inv.own_len_le; omega
  have htake_get : ∀ j < s.nd.own_len.val, (s.nd.own.val.take s.nd.own_len.val)[j]? = s.nd.own.val[j]? := by
    intro j hj; rw [List.getElem?_take_of_lt hj]
  have hp1_eq : ∀ p : _root_.Link.Nd.Ip6 × Bool, p.1.toList = bytes16 address → p.1 = ip6Of address := by
    intro p htl
    apply Vector.ext; intro i hi
    have h1 := congrArg (fun l => l[i]?) (htl.trans (ip6Of_toList address).symm)
    have hlen1 : p.1.toList.length = 16 := by simp
    have hlen2 : (ip6Of address).toList.length = 16 := by simp
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hany_from : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned → o.address = address →
      ∃ x ∈ q.nd.own, x.address.toList = bytes16 address ∧ ∃ dep, x.status = .assigned dep := by
    intro o ho hst ha
    rw [inv.own_eq]
    refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, ?_, false, rfl⟩
    · exact List.mem_filterMap.mpr ⟨o, ho, by simp [hst]⟩
    · rw [ha]; exact ip6Of_toList address
  have hany_to : ∀ x ∈ q.nd.own, x.address.toList = bytes16 address →
      (∃ dep, x.status = .assigned dep) →
      ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned ∧ o.address = address := by
    intro x hx ha ⟨dep, hdep⟩
    rw [inv.own_eq] at hx
    obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
    cases hst : o.state <;> simp [hst] at hfm
    · subst hfm; simp at hdep
    · subst hfm; simp only [ip6Of_toList] at ha
      exact ⟨o, ho, hst, bytes16_inj ha⟩
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
    have hno : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ address := by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hj' : j < s.nd.own_len.val := by omega
      have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [← htake_get j hj', List.getElem?_eq_getElem hj]
      exact fun h => hat'_lt j (by rw [heq]; exact hj') (by rw [hget, Option.map_some, h])
    refine ⟨none, rfl, ?_⟩
    simp only [Option.map_none]
    split_ifs with h
    · exfalso
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      cases hsx : x.status with
      | tentative _ => simp [hsx] at hp
      | assigned dep =>
        obtain ⟨o, ho, _, ha⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
        exact hno o ho ha
    · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
      | none => rfl
      | some p =>
        exfalso
        have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
        have hmem := List.mem_of_find?_eq_some hf
        have hp1 := hp1_eq p hp
        obtain ⟨o, ho, _, hip⟩ := (inv.dups_mem (ip6Of address)).mp ⟨p.2, by cases p; dsimp only at hp1; subst hp1; exact hmem⟩
        exact hno o ho (ip6Of_inj hip)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), mem_own_ref, Std.bind_ok]
    have hat'_lt' : at'.val < s.nd.own_len.val := by
      have hne : at'.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho_get, ho_addr⟩ := hat'_ne hat'_lt'
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; have := inv.own_len_le; omega))
    have ho0_eq : o0 = o := by
      have h := List.getElem?_eq_getElem (by rw [own_len_4]; have := inv.own_len_le; omega : at'.val < s.nd.own.val.length)
      rw [ho_get] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
    rw [ho0_eq] at ho0
    rw [ho0, Std.bind_ok]
    have ho_mem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
      rw [← htake_get at'.val hat'_lt'] at ho_get
      exact List.mem_of_getElem? ho_get
    have huniq : ∀ o' ∈ s.nd.own.val.take s.nd.own_len.val, o'.address = address → o' = o := by
      intro o' ho' ha'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho'
      have hj' : j < s.nd.own_len.val := by omega
      have hget_at : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [htake_get at'.val hat'_lt', ho_get] at h; exact Option.some.inj h.symm
      have hmap_nd := inv.own_nodup
      have hjeq : j = at'.val := by
        by_contra hne
        have hinj := List.nodup_iff_injective_getElem.mp hmap_nd
        have heq_fin : (⟨j, by rw [List.length_map, hown_len]; omega⟩ : Fin ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length) =
            ⟨at'.val, by rw [List.length_map, hown_len]; omega⟩ := hinj (by
          simp only [List.getElem_map]; rw [hget_at, ho_addr]; exact ha')
        exact hne (congrArg Fin.val heq_fin)
      subst hjeq; exact hget_at
    cases hst : o.state with
    | Assigned =>
      refine ⟨some (.Assigned address), rfl, ?_⟩
      split_ifs with h
      · rfl
      · exfalso; apply h
        rw [List.any_eq_true]
        obtain ⟨x, hx, ha, dep, hdep⟩ := hany_from o ho_mem hst ho_addr
        exact ⟨x, hx, by simp [ha, hdep]⟩
    | Tentative =>
      refine ⟨none, rfl, ?_⟩
      simp only [Option.map_none]
      split_ifs with h
      · exfalso
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hsx : x.status with
        | tentative _ => simp [hsx] at hp
        | assigned dep =>
          obtain ⟨o', ho', hs', ha'⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
          have := huniq o' ho' ha'; subst this; simp [hst] at hs'
      · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
        | none => rfl
        | some p =>
          exfalso
          have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
          have hmem := List.mem_of_find?_eq_some hf
          have hp1 := hp1_eq p hp
          obtain ⟨o', ho', hs', hip⟩ := (inv.dups_mem (ip6Of address)).mp ⟨p.2, by cases p; dsimp only at hp1; subst hp1; exact hmem⟩
          have := huniq o' ho' (ip6Of_inj hip); subst this; simp [hst] at hs'
    | Duplicate =>
      refine ⟨some (.Duplicate address false), rfl, ?_⟩
      split_ifs with h
      · exfalso
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hsx : x.status with
        | tentative _ => simp [hsx] at hp
        | assigned dep =>
          obtain ⟨o', ho', hs', ha'⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
          have := huniq o' ho' ha'; subst this; simp [hst] at hs'
      · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
        | none =>
          exfalso
          obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of address)).mpr ⟨o, ho_mem, hst, ho_addr ▸ rfl⟩
          have hnone := List.find?_eq_none.mp hf (ip6Of address, d) hd
          simp [ip6Of_toList] at hnone
        | some p =>
          have hd_f : p.2 = false := inv.dups_false p (List.mem_of_find?_eq_some hf)
          cases p with
          | mk p1 p2 => dsimp only at hd_f ⊢; subst hd_f; rfl

end LinkLayerNdCore
