import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

private theorem sum_owedMidWeight_le_of_step {l : List Owed} {f g : Owed → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x)
    (hstrict : ∃ x ∈ l, f x + 40 ≤ g x) :
    (l.map f).sum + 40 ≤ (l.map g).sum := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := hstrict; cases hx
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hfx⟩ := hstrict
    rcases List.mem_cons.mp hx with rfl | hx'
    · have htail := sum_map_le_of_forall (fun z hz => hle z (List.mem_cons_of_mem _ hz))
      omega
    · have ha := hle a List.mem_cons_self
      have htail := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨x, hx', hfx⟩
      omega

/-- Rank drop for `resolve6_now` on a cache miss targeting an owed NA destination. -/
private theorem resolve6_now_miss_midRank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (address : U128)
    (hne_all : address ≠ nd.ALL_NODES)
    (hnone : q.nd.cache (ip6Of address) = none)
    (hmem_out : ∃ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ∧ out.destination = address)
    (hr : discovery.Link.resolve6_now Mem s s.now address = ok s') :
    s' = s ∨
    (midRank s' + 24 ≤ midRank s ∧
     s'.now = s.now ∧
     s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
     s'.owed_up_len = s.owed_up_len ∧
     s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
     s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
     s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
     s'.nd.routers = s.nd.routers ∧
     s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
     s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧ s'.nd.last_rs = s.nd.last_rs ∧
     s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
     s'.due.val ≤ s.due.val ∧
     (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
       nb ∈ s.nd.cache.val ∨
       (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
         ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
     (∀ l, whenReady l s.nd.retrans_ms.val ≤
       whenReady l s'.nd.retrans_ms.val) ∧ ResolutionCapacity s') := by
  have hmcast := (is_multicast_spec address).1
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · simp only [decide_eq_true h, Bool.or_true]
    unfold discovery.Link.resolve6_now at hr
    rw [hmcast, Std.bind_ok] at hr
    simp only [hcond, ↓reduceIte, ok.injEq] at hr
    exact Or.inl hr.symm
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      simp only [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm, Bool.or_self]
    obtain ⟨pl, place_post⟩ := place_spec s.nd address
    have hpl := place_post.run
    have hpl_le := place_post.idx_le
    have hpl_lt := place_post.found
    have hpl_ne := place_post.no_dup
    by_cases hpl8 : pl < 8#usize
    · -- A row for `address` the cache view hides is failed, so INCOMPLETE: `resolve6_now` keeps `s`.
      left
      have hpl8_nat : pl.val < 8 := hpl8
      obtain ⟨en0, hen0, hen0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
      obtain ⟨_, nb_p, hnb_p_get, hnb_p_addr⟩ := hpl_lt hpl8_nat
      have hen0_eq : en0 = nb_p := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s.nd.cache.val.length)
        rw [hnb_p_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
      rw [hen0_eq] at hen0
      have hnb_mem : nb_p ∈ s.nd.cache.val := List.mem_of_getElem? hnb_p_get
      have hnb_nz : nb_p.address ≠ 0#u128 := hnb_p_addr ▸ haddr_nz
      have hfl : nb_p.failed = true := by
        cases hf : nb_p.failed
        · have h := cache_of_live inv hnb_mem hnb_nz hf
          rw [hnb_p_addr, hnone] at h; cases h
        · rfl
      have hrc : nb_p.entry.reach = .Incomplete := (inv.cache_failed nb_p hnb_mem hnb_nz hfl).1
      obtain ⟨ac, hac, hac_v⟩ := active_count_spec s.nd
      have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact inv.active_count_lt
      obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      unfold discovery.Link.resolve6_now at hr
      rw [hmcast, Std.bind_ok] at hr
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_left hpl8,
        mem_cache_ref, array_as_ref_eq, hen0, hac, hac1, Std.bind_ok, hrc] at hr
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hr
      exact hr.symm
    have hpl_not_lt : ¬ (pl < 8#usize) := hpl8
    have hpl_eq8 : pl = 8#usize := by
      have h8v : (8#usize).val = 8 := rfl
      exact UScalar.eq_of_val_eq (by rw [h8v]; have : ¬ (pl.val < 8) := hpl_not_lt; omega)
    obtain ⟨asrc, hasrc, -, -⟩ := assigned_source_spec s.nd inv.own_len_le (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
    by_cases has0 : asrc = 0#u128
    · unfold discovery.Link.resolve6_now at hr
      rw [hmcast, Std.bind_ok] at hr
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
        hasrc, ite_eq_left has0, Std.bind_ok, ok.injEq] at hr
      exact Or.inl hr.symm
    · obtain ⟨granted, credit⟩ : ∃ granted, Link.has_resolution_credit Mem s true = ok granted :=
        ⟨_, has_resolution_credit_spec s true inv.owed_up_len_le⟩
      cases granted
      case' false =>
        left
        unfold discovery.Link.resolve6_now at hr
        rw [hmcast, Std.bind_ok] at hr
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
          hasrc, ite_eq_right has0, Std.bind_ok, credit, ok.injEq] at hr
        exact hr.symm
      obtain ⟨ac, hac, hac_v⟩ := active_count_spec s.nd
      have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact inv.active_count_lt
      obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      by_cases hge : ac1 ≥ 8#usize
      · unfold discovery.Link.resolve6_now at hr
        rw [hmcast, Std.bind_ok] at hr
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
          hasrc, ite_eq_right has0, credit, hac, hac1, ite_eq_left hge, Std.bind_ok, ok.injEq] at hr
        exact Or.inl hr.symm
      · obtain ⟨v, victim_post⟩ := victim_spec s.nd
        have hv_exec := victim_post.run
        have hv_le8 := victim_post.idx_le
        have hv_kind := victim_post.found
        by_cases hv8 : v = 8#usize
        · unfold discovery.Link.resolve6_now at hr
          rw [hmcast, Std.bind_ok] at hr
          simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
            hasrc, ite_eq_right has0, credit, hac, hac1, ite_eq_right hge, hv_exec, hv8, Std.bind_ok, ok.injEq] at hr
          exact Or.inl hr.symm
        have hv_ne8 : v ≠ 8#usize := hv8
        have hv_lt8 : v.val < 8 := by
          have : v.val ≠ 8 := fun h => hv8 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        obtain ⟨nb_v, hnbv_get, hnbv_kind⟩ := hv_kind hv_lt8
        let b1 : Bool := (q.nd.routers (ip6Of address)).isSome
        have hb1_exec : nd.Nd.is_router Mem s.nd address = ok b1 := is_router_iff inv address
        let router : nd.IsRouter := if b1 then .Yes else .No
        let after1 : Option nd.Entry := some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
        have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
          dsimp only [after1, acts]
          rw [LinkEffect.nud_step_none_send]
          simp [nd.NO_NEIGHBOUR6]
        have happly : discovery.Link.apply6 Mem s s.now address after1 acts discovery.Confirmed.No = ok s' := by
          unfold discovery.Link.resolve6_now at hr
          rw [hmcast, Std.bind_ok] at hr
          simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
            hasrc, ite_eq_right has0, credit, hac, hac1, ite_eq_right hge, hv_exec,
            ite_eq_right_of_eq_false _ _ (eq_false hv_ne8), hb1_exec, Std.bind_ok] at hr
          have hr_bind : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
            dsimp only [router]; cases b1 <;> rfl
          rw [hr_bind, Std.bind_ok, hnud, Std.bind_ok] at hr
          exact hr
        have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
        have hnbv_el : s.nd.cache.val[v.val]'(by omega) = nb_v := by
          have h := List.getElem?_eq_getElem (by omega : v.val < s.nd.cache.val.length)
          rw [hnbv_get] at h; exact Option.some.inj h.symm
        have hidx_v : Slice.index_usize s.nd.cache.to_slice v = ok nb_v := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hnbv_get]
        let s3 : ArrayLink :=
          if nb_v.address != 0#u128 then { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld nb_v.ns_spaced_from } } else s
        have hs3_step : (if nb_v.address != 0#u128 then
            discovery.Link.note_ns_evicted Mem s nb_v.ns_spaced_from else ok s) = ok s3 := by
          dsimp only [s3]
          by_cases hnzv : nb_v.address = 0#u128
          · simp [hnzv]
          · simp [bne_iff_ne.mpr hnzv, note_ns_evicted_spec]
        have hs3_eq : s3 = { s with nd := { s.nd with ns_unheld := s3.nd.ns_unheld } } := by
          dsimp only [s3]; split_ifs <;> rfl
        let place : nd.Neighbour6 :=
          { address := address
            entry := { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
            since := s.now
            deadline := core.num.U64.MAX
            sent := 0#u8
            failed := false
            want_ns := .Multicast
            ns_spaced_from := s3.nd.ns_unheld }
        have hfin_eq : discovery.Link.finish_apply6 Mem s3 s.now v place = ok s' := by
          unfold discovery.Link.apply6 at happly
          have hact_r : acts.routers = .Keep := by simp [acts, LinkEffect.no_actions_eq]
          have hact_q : acts.queued = .Keep := by simp [acts, LinkEffect.no_actions_eq]
          have hact_s : acts.solicit = .Multicast := rfl
          simp only [hact_r, hact_q, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl, hpl_eq8, after1,
            cache_len_eq, hv_exec, ite_eq_right_of_eq_false _ _ (eq_false hv_ne8),
            mem_cache_ref, array_as_ref_eq, hidx_v, decide_true, Bool.true_and] at happly
          rw [hs3_step, Std.bind_ok] at happly
          obtain ⟨sb, hsb⟩ : ∃ sb : Bool, discovery.same_reach nb_v.entry.reach .Incomplete = ok sb := by
            unfold discovery.same_reach; cases nb_v.entry.reach <;> exact ⟨_, rfl⟩
          rw [hsb, Std.bind_ok] at happly
          simp only [↓reduceIte, hact_s, Std.bind_ok, uncurry_apply_pair, Bool.true_or, Bool.false_eq_true] at happly
          exact happly
        have hs3_own : s3.nd.own = s.nd.own ∧ s3.nd.own_len = s.nd.own_len := by rw [hs3_eq]; exact ⟨rfl, rfl⟩
        have hs3_now : s3.now = s.now := by rw [hs3_eq]
        obtain ⟨s_fin, place', asrc', finish_apply6_rank_post⟩ :=
          finish_apply6_rank s3 v place
            (by rw [hs3_own.2]; exact inv.own_len_le)
            (by rw [hs3_own.1, hs3_own.2]; exact fun i hi o ho => (inv.own_nonzero i hi o ho).1)
            (by rw [hs3_eq]; exact inv.owed_start_lt) (by rw [hs3_eq]; exact inv.owed_len_le)
            hv_lt8 (fun h => absurd rfl h)
        have hasrc' := finish_apply6_rank_post.assigned_run
        have hfin_r := finish_apply6_rank_post.run
        have hpl_same := finish_apply6_rank_post.same_case
        have hsfin_eq := finish_apply6_rank_post.frame
        have hsfin_cval := finish_apply6_rank_post.cache_set
        have hsfin_ow := finish_apply6_rank_post.incomplete_kept
        have hsfin_due := finish_apply6_rank_post.due_le
        have hsfin_gt := finish_apply6_rank_post.wake_gt
        rw [hs3_now, hfin_eq, ok.injEq] at hfin_r; subst hfin_r
        have hasrc_eq : asrc' = asrc := by
          have h1 : nd.Nd.assigned_source Mem s3.nd = nd.Nd.assigned_source Mem s.nd := by
            unfold nd.Nd.assigned_source nd.Nd.owned; rw [hs3_own.1, hs3_own.2]
          rw [h1, hasrc, ok.injEq] at hasrc'; exact hasrc'.symm
        have hpl'_eq : place' = place := hpl_same (Or.inr (hasrc_eq ▸ has0))
        have hcache_s' : s'.nd.cache.val = s.nd.cache.val.set v.val place := by
          rw [hsfin_cval, hpl'_eq]; congr 1; rw [hs3_eq]
        have hs'_ow : s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
          have h1 := hsfin_ow rfl
          rw [hs3_eq] at h1; exact h1
        have hw_place : cacheSlotWeight place = 16 := by
          unfold cacheSlotWeight; simp [place, beq_false_of_ne haddr_nz]
        have hsum_c := list_sum_map_set cacheSlotWeight s.nd.cache.val v.val place (by omega)
        rw [hnbv_el, hw_place] at hsum_c
        have hno_addr_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by omega
          exact absurd ha (hpl_ne haddr_nz j (by rw [hpl_eq8]; exact hj8) _ (List.getElem?_eq_getElem hj))
        have hmid_owed :
            ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight (s.nd.cache.val.set v.val place))).sum + 40 ≤
            ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight s.nd.cache.val)).sum := by
          apply sum_owedMidWeight_le_of_step
          · intro x hx
            cases x with
            | Arp _ => simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache]
            | Nd out =>
              by_cases hda : out.destination = address
              · have h_no0 : (s.nd.cache.val.any (liveCacheMatches out.destination)) = false := by
                  rw [List.any_eq_false]; intro nb hnb
                  simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                  intro _ heq; exact hno_addr_s nb hnb (heq.trans hda)
                have h_no0_g : (s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = false := by
                  rw [List.any_eq_false]; intro nb hnb
                  simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                  intro h1 _; exact hno_addr_s nb hnb (h1.2.trans hda)
                have h_yes1 : ((s.nd.cache.val.set v.val place).any (liveCacheMatches out.destination)) = true := by
                  rw [List.any_eq_true]
                  refine ⟨place, ?_, by simp [liveCacheMatches, place, haddr_nz, hda]⟩
                  have hm := List.getElem_mem (l := s.nd.cache.val.set v.val place) (n := v.val) (by rw [List.length_set]; omega)
                  rwa [List.getElem_set_self] at hm
                have h_no1_g : ((s.nd.cache.val.set v.val place).any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = false := by
                  rw [List.any_eq_false]; intro nb hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjv : j = v.val
                  · subst hjv; rw [List.getElem_set_self]; simp [liveCacheMatches, place, isResolvedReach]
                  · rw [List.getElem_set_ne (Ne.symm hjv)]
                    simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                    intro h1 _
                    exact hno_addr_s _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) (h1.2.trans hda)
                cases htl : out.target_link with
                | Resolve =>
                  simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, htl, h_no0, h_yes1]
                | Known =>
                  rw [hda] at h_no0 h_no0_g h_yes1 h_no1_g
                  simp only [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, htl, hda,
                    h_no0, h_no0_g, h_yes1, h_no1_g,
                    beq_false_of_ne hne_all, bne_iff_ne.mpr hne_all,
                    Bool.false_or, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  omega
              · by_cases hall : out.destination = nd.ALL_NODES
                · have h_all_mc : nd.ALL_NODES.val / 2 ^ 120 = 0xff :=
                    (isMulticast_ip6Of_iff nd.ALL_NODES).mp (by rw [ip6Of_allNodes]; decide)
                  have h_no_all0 : (s.nd.cache.val.any (liveCacheMatches out.destination)) = false := by
                    rw [List.any_eq_false]; intro nb hnb
                    simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                    intro hfields heq; have hnm := inv.cache_nonmcast nb hnb hfields.1
                    rw [heq, hall] at hnm; exact hnm h_all_mc
                  have h_no_all1 : ((s.nd.cache.val.set v.val place).any (liveCacheMatches out.destination)) = false := by
                    rw [List.any_eq_false]; intro nb hnb
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjv : j = v.val
                    · subst hjv; rw [List.getElem_set_self]
                      simp [liveCacheMatches, place, hall, beq_false_of_ne hne_all]
                    · rw [List.getElem_set_ne (Ne.symm hjv)]
                      simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                      intro hfields heq; have hnm := inv.cache_nonmcast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hfields.1
                      rw [heq, hall] at hnm; exact hnm h_all_mc
                  rw [hall] at h_no_all0 h_no_all1
                  cases htl : out.target_link <;>
                    simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, htl, hall, h_no_all0, h_no_all1]
                · by_cases hdv : out.destination = nb_v.address ∧ nb_v.address ≠ 0#u128
                  · obtain ⟨hdv_eq, hnbv_nz⟩ := hdv
                    have hnbv_res : nb_v.entry.reach ≠ .Incomplete := by
                      rcases hnbv_kind with hz | ⟨hrc | hrc, -⟩
                      · exact absurd hz hnbv_nz
                      · rw [hrc]; intro h; cases h
                      · rw [hrc]; intro h; cases h
                    have hout_kn : out.target_link = .Known :=
                      resolved_not_resolve_of_stateInv inv hx (List.mem_of_getElem? hnbv_get) hnbv_nz hdv_eq.symm hnbv_res
                    have h_g0 : (s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = true := by
                      rw [List.any_eq_true]
                      exact ⟨nb_v, List.mem_of_getElem? hnbv_get, by
                        have live := live_of_not_incomplete inv (List.mem_of_getElem? hnbv_get) hnbv_nz hnbv_res
                        simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
                          beq_iff_eq, isResolvedReach_iff]
                        exact ⟨⟨⟨hnbv_nz, live⟩, hdv_eq.symm⟩, hnbv_res⟩⟩
                    have h_n1 : ((s.nd.cache.val.set v.val place).any (liveCacheMatches out.destination)) = false := by
                      rw [List.any_eq_false]; intro nb hnb
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                      have hj8 : j < 8 := by rw [List.length_set] at hj; omega
                      by_cases hjv : j = v.val
                      · subst hjv; rw [List.getElem_set_self]
                        simp [liveCacheMatches, place, beq_false_of_ne (Ne.symm hda)]
                      · rw [List.getElem_set_ne (Ne.symm hjv)]
                        simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                        intro hfields heq
                        have hne := inv.cache_nodup j v.val hj8 hv_lt8 hjv _ _
                          (List.getElem?_eq_getElem (by omega)) hnbv_get hfields.1 hnbv_nz
                        exact hne (heq.trans hdv_eq)
                    have h_g1 : ((s.nd.cache.val.set v.val place).any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = false := by
                      rw [List.any_eq_false]; intro nb hnb
                      have h := (List.any_eq_false.mp h_n1) nb hnb
                      cases h1 : liveCacheMatches out.destination nb <;> simp [h1] at h ⊢
                    simp only [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, hout_kn,
                      beq_false_of_ne hall, bne_iff_ne.mpr hall, h_g0, h_n1, h_g1,
                      Bool.false_or, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                    omega
                  · have old : liveCacheMatches out.destination nb_v = false := by
                      cases empty : nb_v.address == 0#u128
                      · have different : nb_v.address ≠ out.destination := by
                          intro same
                          exact hdv ⟨same.symm, fun zero => by simp [zero] at empty⟩
                        simp [liveCacheMatches, different]
                      · have zero := beq_iff_eq.mp empty
                        simp [liveCacheMatches, zero]
                    have fresh : liveCacheMatches out.destination place = false := by
                      simp [liveCacheMatches, place, beq_false_of_ne (Ne.symm hda)]
                    have h_eq_any := cacheAny_set_eq hnbv_get (fresh.trans old.symm)
                    have hsame : (liveCacheMatches out.destination place && isResolvedReach place.entry.reach) =
                        (liveCacheMatches out.destination nb_v && isResolvedReach nb_v.entry.reach) := by
                      simp [fresh, old]
                    have h_eq_good := cacheAny_set_eq
                      (p := fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach)
                      hnbv_get hsame
                    cases htl : out.target_link <;>
                      simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown,
                        isBadKnownNoCache, htl, h_eq_any, h_eq_good]
          · obtain ⟨out, hout_mem, hout_dst⟩ := hmem_out
            refine ⟨Owed.Nd out, hout_mem, ?_⟩
            have h_no0 : (s.nd.cache.val.any (liveCacheMatches out.destination)) = false := by
              rw [List.any_eq_false]; intro nb hnb
              simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
              intro _ heq; exact hno_addr_s nb hnb (heq.trans hout_dst)
            have h_no0_g : (s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = false := by
              rw [List.any_eq_false]; intro nb hnb
              simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
              intro h1 _; exact hno_addr_s nb hnb (h1.2.trans hout_dst)
            have h_yes1 : ((s.nd.cache.val.set v.val place).any (liveCacheMatches out.destination)) = true := by
              rw [List.any_eq_true]
              refine ⟨place, ?_, by simp [liveCacheMatches, place, haddr_nz, hout_dst]⟩
              have hm := List.getElem_mem (l := s.nd.cache.val.set v.val place) (n := v.val) (by rw [List.length_set]; omega)
              rwa [List.getElem_set_self] at hm
            have h_no1_g : ((s.nd.cache.val.set v.val place).any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = false := by
              rw [List.any_eq_false]; intro nb hnb
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              by_cases hjv : j = v.val
              · subst hjv; rw [List.getElem_set_self]; simp [liveCacheMatches, place, isResolvedReach]
              · rw [List.getElem_set_ne (Ne.symm hjv)]
                simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                intro h1 _
                exact hno_addr_s _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) (h1.2.trans hout_dst)
            cases htl : out.target_link with
            | Resolve =>
              simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, htl, h_no0, h_yes1]
            | Known =>
              rw [hout_dst] at h_no0 h_no0_g h_yes1 h_no1_g
              simp only [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, htl, hout_dst,
                h_no0, h_no0_g, h_yes1, h_no1_g,
                beq_false_of_ne hne_all, bne_iff_ne.mpr hne_all,
                Bool.false_or, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              omega
        have hmid_drop : midRank s' + 24 ≤ midRank s := by
          have hs'_mid : midRank s' =
              (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
              10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
              ((s.nd.cache.val.set v.val place).map cacheSlotWeight).sum +
              ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight (s.nd.cache.val.set v.val place))).sum := by
            unfold midRank goodKnownCount badKnownNoCacheCount
            rw [unresolvedNoCacheCount_eq_countP, sum_owedMidWeight_eq, hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2, hcache_s']
            have h1 : s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.routers = s.nd.routers ∧
                s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
              rw [hsfin_eq, hs3_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
            rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; omega
          have hs_mid : midRank s =
              (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
              10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
              (s.nd.cache.val.map cacheSlotWeight).sum +
              ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight s.nd.cache.val)).sum := by
            unfold midRank goodKnownCount badKnownNoCacheCount
            rw [unresolvedNoCacheCount_eq_countP, sum_owedMidWeight_eq]; omega
          rw [hs'_mid, hs_mid]; omega
        have hs'_asrc : nd.Nd.assigned_source Mem s'.nd = ok asrc := by
          have hown_s' : s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
            rw [hsfin_eq, hs3_eq]; exact ⟨rfl, rfl⟩
          unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
          rw [hown_s'.1, hown_s'.2]; exact hasrc
        have hcache_mem' : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
            nb ∈ s.nd.cache.val ∨
            (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
              ∃ asrc0, nd.Nd.assigned_source Mem s'.nd = ok asrc0 ∧ asrc0 ≠ 0#u128) := by
          intro nb hnb _
          rw [hcache_s'] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjv : j = v.val
          · subst hjv; rw [List.getElem_set_self]
            exact Or.inr ⟨rfl, rfl, rfl, asrc, hs'_asrc, has0⟩
          · rw [List.getElem_set_ne (Ne.symm hjv)]
            exact Or.inl (List.getElem_mem (by rw [List.length_set] at hj; exact hj))
        have hns_mono : ∀ l, whenReady l s.nd.retrans_ms.val ≤
            whenReady l s'.nd.retrans_ms.val := by
          intro l
          have hret_s' : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hsfin_eq, hs3_eq]
          rw [hret_s']
        right
        refine ⟨hmid_drop, by rw [hsfin_eq, hs3_eq], hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2,
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by have h := hsfin_due; rw [hs3_eq] at h; exact h,
          hcache_mem', hns_mono, ?_⟩
        apply ResolutionCapacity.admitted inv.owed_up_len_le credit (by rw [hsfin_eq, hs3_eq])
        have counts := countP_set isPendingNd s.nd.cache.val v.val place (by omega)
        unfold pendingNdCount pendingArpCount
        rw [hcache_s', show s'.neighbours = s.neighbours from by rw [hsfin_eq, hs3_eq]]
        have added : (if isPendingNd place then 1 else 0) ≤ 1 := by split <;> decide
        omega

/-- What `prune_owed_loop0_midRank_post` gives about `s'`, `q'`. -/
structure PruneOwedLoop0MidRankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (k : Usize) (s' : ArrayLink) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
      (s'.medium, s'.address, s'.addresses, s'.addresses_len,
       s'.ipv4_broadcasts,
       s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
       s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
       s'.now, s'.due, s'.unheld_since, s'.arp_due)
  rank : (s' = s ∨ midRank s' + 24 ≤ midRank s)
  now_eq : s'.now = s.now
  owed_eq : s'.owed = s.owed
  owed_start_eq : s'.owed_start = s.owed_start
  owed_len_eq : s'.owed_len = s.owed_len
  owed_up_len_eq : s'.owed_up_len = s.owed_up_len
  addresses_len_eq : s'.addresses_len = s.addresses_len
  neighbours_eq : s'.neighbours = s.neighbours
  unheld_since_eq : s'.unheld_since = s.unheld_since
  keep_ms_eq : s'.keep_ms = s.keep_ms
  arp_due_eq : s'.arp_due = s.arp_due
  nd_own_eq : s'.nd.own = s.nd.own
  own_len_eq : s'.nd.own_len = s.nd.own_len
  routers_eq : s'.nd.routers = s.nd.routers
  solicit_at_eq : s'.nd.solicit_at = s.nd.solicit_at
  solicitations_eq : s'.nd.solicitations = s.nd.solicitations
  enabled_at_eq : s'.nd.enabled_at = s.nd.enabled_at
  rs_delay_eq : s'.nd.rs_delay = s.nd.rs_delay
  last_rs_eq : s'.nd.last_rs = s.nd.last_rs
  retrans_ms_eq : s'.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : s'.nd.reachable_ms = s.nd.reachable_ms
  due_le : s'.due.val ≤ s.due.val
  cache_members : (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
      nb ∈ s.nd.cache.val ∨
      (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
        ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128))
  retrans_mono : (∀ l, whenReady l s.nd.retrans_ms.val ≤
      whenReady l s'.nd.retrans_ms.val)
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Pass 1 rank postcondition for `discovery.Link.prune_owed_loop0`. -/
theorem prune_owed_loop0_midRank_post {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' q', PruneOwedLoop0MidRankPostPost c s k s' q' := by
  intro m; induction m with
  | zero =>
    intro s q inv k hk hm
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    refine ⟨s, q, ?_, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, inv, id⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_right hge]
  | succ m ih =>
    intro s q inv k hk hm
    have hk_lt : k.val < s.owed_len.val := by omega
    have hlt : k < s.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
    have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
    have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
      simp only [Array.val_to_slice] at hitemv
      rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
    have hitem_mem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      exact hget ▸ List.getElem_mem (by omega)
    have hstep1 : ∃ s1 q1,
        (match item with
         | Owed.Arp _ => ok s
         | Owed.Nd out => do
             let o ← nd.Nd.entry Mem s.nd out.destination
             if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
               discovery.Link.resolve6_now Mem s s.now out.destination
             else ok s) = ok s1 ∧
        (s1 = s ∨ midRank s1 + 24 ≤ midRank s) ∧
        s1.now = s.now ∧
        s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        s1.owed_up_len = s.owed_up_len ∧
        s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
        s1.unheld_since = s.unheld_since ∧ s1.keep_ms = s.keep_ms ∧ s1.arp_due = s.arp_due ∧
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.routers = s.nd.routers ∧
        s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
        s1.nd.enabled_at = s.nd.enabled_at ∧ s1.nd.rs_delay = s.nd.rs_delay ∧ s1.nd.last_rs = s.nd.last_rs ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.due.val ≤ s.due.val ∧
        (∀ nb ∈ s1.nd.cache.val, nb.address ≠ 0#u128 →
          nb ∈ s.nd.cache.val ∨
          (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
            ∃ asrc, nd.Nd.assigned_source Mem s1.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ l, whenReady l s.nd.retrans_ms.val ≤
          whenReady l s1.nd.retrans_ms.val) ∧
        StateInv c s1 q1 ∧ (ResolutionCapacity s → ResolutionCapacity s1) := by
      cases hitem_c : item with
      | Arp a =>
        exact ⟨s, q, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, inv, id⟩
      | Nd out =>
        obtain ⟨oen, hoen_exec, hoen_eq⟩ := entry_eq_cache inv out.destination
        by_cases hcond : out.destination ≠ nd.ALL_NODES ∧ oen.isNone = true
        · obtain ⟨hne_all, his_none⟩ := hcond
          have hcond_t : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true := by
            rw [bne_iff_ne.mpr hne_all]; simpa [core.option.Option.is_none] using his_none
          have hq_none : q.nd.cache (ip6Of out.destination) = none := by
            cases oen with
            | none => exact hoen_eq.symm
            | some _ => simp at his_none
          obtain ⟨s1, _, q1, resolve6_now_post⟩ := resolve6_now_spec inv out.destination
          have hr6 := resolve6_now_post.run
          have hinv1 := resolve6_now_post.inv
          have hmr := resolve6_now_miss_midRank_post inv out.destination hne_all hq_none ⟨out, hitem_c ▸ hitem_mem, rfl⟩ hr6
          rcases hmr with hs1_s | ⟨hdrop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hdue1, hcm1, hnsm1, cap1⟩
          · rw [hs1_s] at hr6 hinv1
            refine ⟨s, q1, ?_, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, hinv1, id⟩
            simp only [hoen_exec, Std.bind_ok, hcond_t, ↓reduceIte]; exact hr6
          · refine ⟨s1, q1, ?_, Or.inr hdrop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
              hdue1, hcm1, hnsm1, hinv1, fun _ => cap1⟩
            simp only [hoen_exec, Std.bind_ok, hcond_t, ↓reduceIte]; exact hr6
        · have hcond_f : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = false := by
            by_cases h1 : out.destination = nd.ALL_NODES
            · simp [h1]
            · have h2 : oen.isNone = false := by
                cases h : oen.isNone
                · rfl
                · exact absurd ⟨h1, h⟩ hcond
              simp [core.option.Option.is_none, h2]
          refine ⟨s, q, ?_, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, inv, id⟩
          simp only [hoen_exec, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, q1, hs1_exec, hmr1, hnow1, how1, host1, holen1, hup1, ha1, hnb1, huh1, hkm1, had1,
      hown1, hownl1, hrtr1, hsa1, hsols1, hea1, hrsd1, hlrs1, hret1, hrch1, hdue1, hcm1, hnsm1, hinv1, cap1⟩ := hstep1
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    obtain ⟨s', q', hloop, hmr2, hnow2, how2, host2, holen2, hup2, ha2, hnb2, huh2, hkm2, had2,
      hown2, hownl2, hrtr2, hsa2, hsols2, hea2, hrsd2, hlrs2, hret2, hrch2, hdue2, hcm2, hnsm2, hinv', cap2⟩ :=
      ih hinv1 k1 (by rw [holen1]; omega) (by rw [holen1]; omega)
    have hmr_all : s' = s ∨ midRank s' + 24 ≤ midRank s := by
      rcases hmr1 with rfl | h1
      · exact hmr2
      · rcases hmr2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (by omega)
    have hcm_all : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
        nb ∈ s.nd.cache.val ∨
        (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
          ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128) := by
      intro nb hnb hnbz
      rcases hcm2 nb hnb hnbz with h1 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
      · rcases hcm1 nb h1 hnbz with h0 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
        · exact Or.inl h0
        · right; refine ⟨hrc, hsn, hwn, asrc, ?_, hne⟩
          unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
          rw [hown2, hownl2]; exact hasrc
      · exact Or.inr ⟨hrc, hsn.trans hnow1, hwn, asrc, hasrc, hne⟩
    have hnsm_all : ∀ l, whenReady l s.nd.retrans_ms.val ≤
        whenReady l s'.nd.retrans_ms.val :=
      fun l => Nat.le_trans (hnsm1 l) (hnsm2 l)
    refine ⟨s', q', ?_, hmr_all, hnow2.trans hnow1, how2.trans how1, host2.trans host1, holen2.trans holen1,
      hup2.trans hup1, ha2.trans ha1, hnb2.trans hnb1, huh2.trans huh1, hkm2.trans hkm1, had2.trans had1,
      hown2.trans hown1, hownl2.trans hownl1, hrtr2.trans hrtr1, hsa2.trans hsa1, hsols2.trans hsols1,
      hea2.trans hea1, hrsd2.trans hrsd1, hlrs2.trans hlrs1, hret2.trans hret1, hrch2.trans hrch1,
      Nat.le_trans hdue2 hdue1, hcm_all, hnsm_all, hinv', fun cap => cap2 (cap1 cap)⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_left hlt]
    simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem]
    have hstep_b : (do
        let self1 ←
          match item with
          | Owed.Arp _ => ok s
          | Owed.Nd out => do
              let o ← nd.Nd.entry Mem s.nd out.destination
              if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
                discovery.Link.resolve6_now Mem s s.now out.destination
              else ok s
        let k1_ ← k + 1#usize
        discovery.Link.prune_owed_loop0 Mem self1 s.now 8#usize k1_) =
        discovery.Link.prune_owed_loop0 Mem s1 s.now 8#usize k1 := by
      rw [hs1_exec, Std.bind_ok, hk1, Std.bind_ok]
    exact hstep_b.trans (by rw [← hnow1]; exact hloop)

/-- Pass 2 rank postcondition for `discovery.Link.prune_owed_loop1` (pure in `s.nd`!). -/
theorem prune_owed_loop1_midRank_post :
    ∀ (m : Nat) (s : ArrayLink) (j : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      j.val ≤ s.owed_len.val → 2 * s.owed_len.val - j.val ≤ m →
      (∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
        out.target_link = .Resolve →
        ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.address = out.destination →
          n.failed = true ∨ n.entry.reach = .Incomplete) →
      (∀ i1 i2, i1 < 8 → i2 < 8 → i1 ≠ i2 → ∀ n1 n2,
        s.nd.cache.val[i1]? = some n1 → s.nd.cache.val[i2]? = some n2 →
        n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address) →
      ∃ s',
        discovery.Link.prune_owed_loop1 Mem s.nd s.owed s.owed_start s.owed_len 8#usize j =
          ok s'.owed ∧
        s' = { s with owed := s'.owed } ∧
        midRank s' ≤ midRank s := by
  intro m; induction m with
  | zero =>
    intro s j hst hlen hj hm _ _
    have hge : ¬ (j < s.owed_len) := fun h => by have : j.val < s.owed_len.val := h; omega
    refine ⟨s, ?_, rfl, le_refl _⟩
    rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]
  | succ m ih =>
    intro s j hst hlen hj hm hnores hnodup
    by_cases hlt : j < s.owed_len
    · have hj_lt : j.val < s.owed_len.val := hlt
      have hj8 : j.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start j 8#usize hst hj8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + j.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + j.val) % 8) NOTHING_OWED := by
        simp only [Array.val_to_slice] at hitemv
        rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      have hitem_mem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
        hget_r ▸ List.getElem_mem (by omega)
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
        have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
        obtain ⟨s', hloop, hs'_eq, hmid'⟩ := ih s j1 hst hlen (by omega) (by omega) hnores hnodup
        refine ⟨s', ?_, hs'_eq, hmid'⟩
        rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, hj1]
        exact hloop
      | Nd out =>
        by_cases hall : out.destination = nd.ALL_NODES
        · have skip : (out.destination != nd.ALL_NODES) = false := by simp [hall]
          obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          obtain ⟨s', hloop, hs'_eq, hmid'⟩ := ih s j1 hst hlen (by omega) (by omega) hnores hnodup
          refine ⟨s', ?_, hs'_eq, hmid'⟩
          rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, skip, Bool.false_eq_true, ↓reduceIte, hj1]
          exact hloop
        · have readCache : (out.destination != nd.ALL_NODES) = true := by simp [hall]
          have hres_eval : ∃ ores : Option (Std.Array U8 6#usize),
              nd.Nd.resolved Mem s.nd out.destination = ok ores ∧
              (∀ link, ores = some link → ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧
                nb.address = out.destination ∧ nb.failed = false ∧ nb.entry.reach ≠ .Incomplete) ∧
              (ores = none → ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.address = out.destination →
                nb.failed = true ∨ nb.entry.reach = .Incomplete) := by
            unfold nd.Nd.resolved nd.Nd.entry
            obtain ⟨pl, place_post⟩ := place_spec s.nd out.destination
            have hpl := place_post.run
            have hpl_le := place_post.idx_le
            have hpl_z := place_post.zero_full
            have hpl_lt := place_post.found
            have hpl_ne := place_post.no_dup
            have hclen : s.nd.cache.to_slice.len = 8#usize := by
              apply UScalar.eq_of_val_eq
              simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
            simp only [hpl, Std.bind_ok, mem_cache_ref, array_as_ref_eq, hclen]
            by_cases hpl8 : pl < 8#usize
            · have hpl8_n : pl.val < 8 := hpl8
              have hne8 : pl ≠ 8#usize := fun h => by rw [h] at hpl8_n; exact absurd hpl8_n (by decide)
              obtain ⟨hnz_d, nb, hnb_get, hnb_addr⟩ := hpl_lt hpl8_n
              have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
              obtain ⟨nb0, hnb0, hnb0v⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8_n))
              have hnb0_eq : nb0 = nb := by
                have h := List.getElem?_eq_getElem (by omega : pl.val < s.nd.cache.val.length)
                rw [hnb_get] at h; simp only [Array.val_to_slice] at hnb0v; rw [hnb0v]; exact Option.some.inj h.symm
              simp only [ite_eq_right hne8, hnb0_eq ▸ hnb0, Std.bind_ok]
              have sameRow : ∀ nb' ∈ s.nd.cache.val, nb'.address ≠ 0#u128 →
                  nb'.address = out.destination → nb' = nb := by
                intro nb' hmem hnz haddr
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
                have hi8 : i < 8 := by omega
                by_cases hip : i = pl.val
                · subst hip
                  exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hnb_get)
                · exact False.elim (hnodup i pl.val hi8 hpl8_n hip _ _
                    (List.getElem?_eq_getElem hi) hnb_get hnz (hnb_addr ▸ hnz_d)
                    (haddr.trans hnb_addr.symm))
              cases bad : nb.failed with
              | true =>
                simp only [bad, ↓reduceIte, Std.bind_ok]
                exact ⟨none, rfl, (fun _ impossible => by cases impossible),
                  fun _ row member nonzero address => Or.inl (by rw [sameRow row member nonzero address, bad])⟩
              | false =>
                simp only [bad, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
                cases hrc : nb.entry.reach with
                | Incomplete =>
                  refine ⟨none, by simp [hrc, Std.bind_ok], (fun _ impossible => by cases impossible), ?_⟩
                  intro _ row member nonzero address
                  exact Or.inr (by rw [sameRow row member nonzero address, hrc])
                | Reachable | Stale | Delay | Probe =>
                  refine ⟨some nb.entry.link, by simp [hrc, Std.bind_ok], (fun _ _ => ?_), (fun impossible => by cases impossible)⟩
                  exact ⟨nb, List.mem_of_getElem? hnb_get, hnb_addr ▸ hnz_d, hnb_addr, bad, by simp [hrc]⟩
            · have heq8 : pl = 8#usize := by
                have h8v : (8#usize).val = 8 := rfl
                exact UScalar.eq_of_val_eq (by rw [h8v]; have : ¬ (pl.val < 8) := hpl8; omega)
              simp only [ite_eq_left heq8, Std.bind_ok]
              refine ⟨none, rfl, (fun _ h => by cases h), fun _ nb' hnb' hnb'z hnb'a => ?_⟩
              exfalso
              have hnz_d : out.destination ≠ 0#u128 := hnb'a ▸ hnb'z
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb'
              have hi8 : i < 8 := by rw [cache_len_8] at hi; exact hi
              have hpl8_eq : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; omega
              exact hpl_ne hnz_d i (by omega) _ (List.getElem?_eq_getElem hi) hnb'a
          obtain ⟨ores, hores_exec, hores_some, hores_none⟩ := hres_eval
          cases hores_c : ores with
          | some link =>
            rw [hores_c] at hores_exec
            obtain ⟨nb_c, hnb_c_mem, hnb_c_nz, hnb_c_addr, hnb_c_live, hnb_c_rc⟩ := hores_some link hores_c
            have hout_kn : out.target_link = .Known := by
              cases htl : out.target_link with
              | Known => rfl
              | Resolve =>
                rcases hnores out (hitem_c ▸ hitem_mem) htl nb_c hnb_c_mem hnb_c_nz hnb_c_addr with failed | incomplete
                · simp [hnb_c_live] at failed
                · exact absurd incomplete hnb_c_rc
            let out_k : ndwire.NdOut := { out with «to» := link, target_link := .Known }
            obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx (Owed.Nd out_k) (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
            let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
            have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out_k) := by
              have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out_k) := by rw [hsl2v, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
            let s1 : ArrayLink := { s with owed := ow_arr }
            have hring1 : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_k) := by
              rw [how_val, hidx_val]
              exact ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 j.val (Owed.Nd out_k) howed8 hst hlen hj_lt
            have hmid1 : midRank s1 = midRank s := by
              have hsum := list_sum_map_set (owedMidWeight s.nd.cache.val) (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) j.val (Owed.Nd out_k) (by omega)
              rw [hget_r, hitem_c] at hsum
              have hw_eq : owedMidWeight s.nd.cache.val (Owed.Nd out_k) = owedMidWeight s.nd.cache.val (Owed.Nd out) := by
                simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, out_k, hout_kn]
              rw [hw_eq] at hsum
              unfold midRank goodKnownCount badKnownNoCacheCount
              rw [unresolvedNoCacheCount_eq_countP, unresolvedNoCacheCount_eq_countP]
              dsimp only [s1]
              rw [hring1]
              have h1 := sum_owedMidWeight_eq s.nd.cache.val ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_k))
              have h2 := sum_owedMidWeight_eq s.nd.cache.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
              omega
            have hnores1 : ∀ out', Owed.Nd out' ∈ ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 →
                out'.target_link = .Resolve →
                ∀ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 → n.address = out'.destination →
                  n.failed = true ∨ n.entry.reach = .Incomplete := by
              intro out' hout' htl'
              change Owed.Nd out' ∈ ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 at hout'
              rw [hring1] at hout'
              obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hout'
              by_cases hij : i = j.val
              · subst hij; rw [List.getElem_set_self] at heq; cases heq; simp [out_k] at htl'
              · rw [List.getElem_set_ne (Ne.symm hij)] at heq
                exact hnores out' (heq ▸ List.getElem_mem (by rw [List.length_set] at hi; exact hi)) htl'
            obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
            have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
            obtain ⟨s', hloop, hs'_eq, hmid'⟩ :=
              ih s1 j1 hst hlen (by change j1.val ≤ s.owed_len.val; omega) (by change 2 * s.owed_len.val - j1.val ≤ m; omega) hnores1 hnodup
            refine ⟨s', ?_, by rw [hs'_eq], by omega⟩
            rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
            simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, readCache, ↓reduceIte,
              hores_exec, mem_owed_mut, array_as_mut_eq]
            change Std.bind (s.owed.to_slice.update idx (Owed.Nd out_k)) (fun s2_ =>
              Std.bind (j + 1#usize) (fun j1_ =>
                discovery.Link.prune_owed_loop1 Mem s.nd (arrayMutBack s.owed s2_)
                  s.owed_start s.owed_len 8#usize j1_)) = _
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]; exact hloop
          | none =>
            rw [hores_c] at hores_exec
            have hnone_c := hores_none hores_c
            let out_r : ndwire.NdOut := { out with target_link := .Resolve }
            obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx (Owed.Nd out_r) (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
            let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
            have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out_r) := by
              have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out_r) := by rw [hsl2v, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
            let s_mid : ArrayLink := { s with owed := ow_arr }
            have hring_mid : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_r) := by
              rw [how_val, hidx_val]
              exact ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 j.val (Owed.Nd out_r) howed8 hst hlen hj_lt
            have hmid_le : midRank s_mid ≤ midRank s := by
              have hsum := list_sum_map_set (owedMidWeight s.nd.cache.val)
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) j.val (Owed.Nd out_r) (by omega)
              rw [hget_r, hitem_c] at hsum
              have weight : owedMidWeight s.nd.cache.val (Owed.Nd out_r) ≤
                  owedMidWeight s.nd.cache.val (Owed.Nd out) := by
                cases target : out.target_link with
                | Resolve => simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, out_r, target]
                | Known =>
                  cases present : (s.nd.cache.val.any (liveCacheMatches out.destination)) <;>
                    cases usable : (s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) <;>
                    simp [owedMidWeight, isUnresNoCache, resolveWithoutLive, isGoodKnown, isBadKnownNoCache, out_r,
                      target, beq_false_of_ne hall, bne_iff_ne.mpr hall, present, usable]
              unfold midRank goodKnownCount badKnownNoCacheCount
              rw [unresolvedNoCacheCount_eq_countP, unresolvedNoCacheCount_eq_countP]
              dsimp only [s_mid]
              rw [hring_mid]
              have h1 := sum_owedMidWeight_eq s.nd.cache.val
                ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_r))
              have h2 := sum_owedMidWeight_eq s.nd.cache.val
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
              omega
            have hnores_mid : ∀ out', Owed.Nd out' ∈ ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8 →
                out'.target_link = .Resolve →
                ∀ n ∈ s_mid.nd.cache.val, n.address ≠ 0#u128 → n.address = out'.destination →
                n.failed = true ∨ n.entry.reach = .Incomplete := by
              intro out' hout' htl'
              change Owed.Nd out' ∈ ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 at hout'
              rw [hring_mid] at hout'
              obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hout'
              by_cases hij : i = j.val
              · subst hij; rw [List.getElem_set_self] at heq; cases heq; exact hnone_c
              · rw [List.getElem_set_ne (Ne.symm hij)] at heq
                exact hnores out' (heq ▸ List.getElem_mem (by rw [List.length_set] at hi; exact hi)) htl'
            obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
            have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
            obtain ⟨s', hloop, hs'_eq, hmid'⟩ :=
              ih s_mid j1 hst hlen (by change j1.val ≤ s.owed_len.val; omega)
                (by change 2 * s.owed_len.val - j1.val ≤ m; omega) hnores_mid hnodup
            refine ⟨s', ?_, by rw [hs'_eq], hmid'.trans hmid_le⟩
            rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
            simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c,
              readCache, ↓reduceIte, hores_exec, mem_owed_mut, array_as_mut_eq]
            change Std.bind (s.owed.to_slice.update idx (Owed.Nd out_r)) (fun updated =>
              Std.bind (j + 1#usize) (fun index =>
                discovery.Link.prune_owed_loop1 Mem s.nd (arrayMutBack s.owed updated)
                  s.owed_start s.owed_len 8#usize index)) = _
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]
            exact hloop
    · have hge : ¬ (j < s.owed_len) := hlt
      refine ⟨s, ?_, rfl, le_refl _⟩
      rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]

end LinkLayerWakeProgress
