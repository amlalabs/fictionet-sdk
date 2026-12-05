import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.Rank

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `neighbour_timer_rank_post`, `timers_loop1_rank_post`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

/-- What `neighbour_timer_rank_post` gives about `s'`, `es`, `q'`. -/
structure NeighbourTimerRankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (place : Usize) (n : nd.Neighbour6) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.neighbour_timer Mem s s.now n = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
      due := s'.due }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  others_kept : (∀ j < 8, j ≠ place.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?)
  cache_post : (∀ n', s'.nd.cache.val[place.val]? = some n' → n'.address ≠ 0#u128 →
      (s'.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n'.failed = false →
      (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
      (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
      ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
        s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
      (n'.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128))
  rank_step : (s'.owed_up_len.val = 0 →
      (n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
      (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val) →
       coreWakeRank s' < coreWakeRank s)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s' = s)
  inv : StateInv c s' q'
  cooldown : FutureFailedAt s' place.val s.now.val
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Rank, quiescence, and strict-decrease postcondition for `discovery.Link.neighbour_timer`. -/
theorem neighbour_timer_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn : n.want_ns = .Nothing)
    (hFailedDue : n.failed = true → n.deadline.val ≤ s.now.val) :
    ∃ s' es q', NeighbourTimerRankPostPost c s q place n s' es q' := by
  obtain ⟨s', es, q', neighbour_timer_spec_post⟩ :=
    neighbour_timer_spec inv place hpl n hn hnz hwn hFailedDue
  have hnt := neighbour_timer_spec_post.run
  have hruns := neighbour_timer_spec_post.runs
  have hsil := neighbour_timer_spec_post.silent
  have hs'_eq := neighbour_timer_spec_post.frame
  have hdue_le := neighbour_timer_spec_post.due_le
  have inv' := neighbour_timer_spec_post.inv
  have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hplace_ok : nd.Nd.place Mem s.nd n.address = ok place := by
    obtain ⟨pl, place_spec_post⟩ := place_spec s.nd n.address
    have hpl_ok := place_spec_post.run
    have hpl_le := place_spec_post.idx_le
    have hpl_lt := place_spec_post.found
    have hpl_ne := place_spec_post.no_dup
    have hpeq : pl = place := by
      by_cases hlt8 : pl.val < 8
      · obtain ⟨-, nb, hnb, haddr⟩ := hpl_lt hlt8
        apply UScalar.eq_of_val_eq
        by_contra hne
        exact inv.cache_nodup pl.val place.val hlt8 hpl hne nb n hnb hn (haddr ▸ hnz) hnz haddr
      · exfalso
        exact hpl_ne (by omega) place.val (by omega) n hn rfl
    rwa [← hpeq]
  have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
  have hn_el : s.nd.cache.val[place.val]'(by omega) = n := by
    have h := List.getElem?_eq_getElem (by omega : place.val < s.nd.cache.val.length)
    rw [hn] at h; exact Option.some.inj h.symm
  by_cases failed : n.failed = true
  · have neighbour_timer_failed_readback_post :=
      LinkLayerNdCore.neighbour_timer_failed_readback place n hpl hn hplace_ok failed hnt
    have rawCache := neighbour_timer_failed_readback_post.cache_set
    have owedLen := neighbour_timer_failed_readback_post.owed_len
    have upLen := neighbour_timer_failed_readback_post.owed_up_len
    have strict := failed_row_timer_rank place n hpl hn hnz failed hplace_ok hnt
    refine ⟨s', es, q',
        { run := hnt, runs := hruns, silent := hsil, frame := hs'_eq,
          owed_up_len_le := by rw [upLen], owed_len_le := by rw [owedLen], rank_le := strict.le,
          others_kept := ?_, cache_post := ?_, rank_step := fun _ _ => strict,
          rank_eq := fun equal => (Nat.ne_of_lt strict equal).elim, inv := inv',
          cooldown := futureFailedAt_empty (by rw [rawCache, List.getElem?_set_self (by omega)]),
          capacity := ?_ }⟩
    · intro j inside different
      rw [rawCache, List.getElem?_set_ne (Ne.symm different)]
    · intro row read nonzero _ _
      rw [rawCache, List.getElem?_set_self (by omega), Option.some.injEq] at read
      subst row
      simp [nd.NO_NEIGHBOUR6] at nonzero
    · intro cap
      apply cap.replace_nd hn (by rw [hs'_eq]) rawCache
      simp [isPendingNd, nd.NO_NEIGHBOUR6, failed, upLen]
  have hlive : n.failed = false := by simpa using failed
  have hunr_same_addr (c' : Std.Array nd.Neighbour6 8#usize) (n' : nd.Neighbour6)
      (hc' : c'.val = s.nd.cache.val.set place.val n')
      (haddr' : n'.address = n.address) (hfailed' : n'.failed = n.failed) :
      unresolvedNoCacheCount { s with nd := { s.nd with cache := c' } } = unresolvedNoCacheCount s := by
    unfold unresolvedNoCacheCount
    change (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP _ = _
    rw [hc']
    apply List.countP_congr
    intro item _
    cases item with
    | Arp _ => rfl
    | Nd out =>
      have same : liveCacheMatches out.destination n' = liveCacheMatches out.destination n := by
        simp [liveCacheMatches, haddr', hfailed']
      cases target : out.target_link with
      | Known => simp [resolveWithoutLive, target]
      | Resolve =>
        simp only [resolveWithoutLive, target, cacheAny_set_eq hn same]
  -- Helper: when `s' = finish_apply6 s place n_new` (updating `place` in-place, same address, no router/own/owed_up changes)
  have hfin_same : ∀ (n_new : nd.Neighbour6) (hs_fin : discovery.Link.finish_apply6 Mem s s.now place n_new = ok s'),
      n_new.address = n.address → n_new.failed = false →
      (n_new.entry.reach ≠ .Incomplete → n.entry.reach ≠ .Incomplete) →
      (∃ place' asrc,
        nd.Nd.assigned_source Mem s.nd = ok asrc ∧
        place'.address = n.address ∧ place'.entry = n_new.entry ∧
        (n_new.want_ns = .Nothing ∨ asrc ≠ 0#u128 → place' = n_new) ∧
        (n_new.want_ns ≠ .Nothing → asrc = 0#u128 →
          place'.want_ns = .Nothing ∧ place'.sent = core.num.U8.saturating_add n_new.sent 1#u8 ∧
          place'.since = s.now) ∧
        s'.owed_up_len = s.owed_up_len ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        s'.nd.routers = s.nd.routers ∧
        s'.nd.cache.val = s.nd.cache.val.set place.val place' ∧
        knownNdCount s' ≤ knownNdCount s ∧
        unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s ∧ place'.failed = false) := by
    intro n_new hs_fin haddr_new hnewLive hres_pre
    obtain ⟨s1, place', asrc, finish_apply6_rank_post⟩ :=
      finish_apply6_rank s place n_new inv.own_len_le (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
        inv.owed_start_lt inv.owed_len_le hpl
        (fun hne _ out hout hdst =>
          resolved_not_resolve_of_stateInv inv hout hn_mem hnz (haddr_new.symm.trans hdst.symm) (hres_pre hne))
    have hasrc := finish_apply6_rank_post.assigned_run
    have hfin1 := finish_apply6_rank_post.run
    have hp_addr := finish_apply6_rank_post.address_eq
    have hp_ent := finish_apply6_rank_post.entry_eq
    have hp_failed := finish_apply6_rank_post.failed_eq
    have hp_same := finish_apply6_rank_post.same_case
    have hp_uns := finish_apply6_rank_post.uns_case
    have hs1_eq := finish_apply6_rank_post.frame
    have hs1_c := finish_apply6_rank_post.cache_set
    have hQueue := finish_apply6_rank_post.owed_len_le
    have hkn1 := finish_apply6_rank_post.known_le
    have hinc1 := finish_apply6_rank_post.incomplete_kept
    have hninc1 := finish_apply6_rank_post.unresolved_le
    rw [hfin1, ok.injEq] at hs_fin; subst hs_fin
    have hunr_le : unresolvedNoCacheCount s1 ≤ unresolvedNoCacheCount s := by
      have hunr_c := hunr_same_addr s1.nd.cache place' hs1_c (hp_addr.trans haddr_new)
        (hp_failed.trans (hnewLive.trans hlive.symm))
      by_cases hinc : n_new.entry.reach = .Incomplete
      · obtain ⟨ho1, ho2, ho3⟩ := hinc1 hinc
        have : unresolvedNoCacheCount s1 = unresolvedNoCacheCount { s with nd := { s.nd with cache := s1.nd.cache } } := by
          unfold unresolvedNoCacheCount; rw [ho1, ho2, ho3]
        omega
      · exact Nat.le_trans (hninc1 hinc) (le_of_eq hunr_c)
    exact ⟨place', asrc, hasrc, hp_addr.trans haddr_new, hp_ent, hp_same,
      fun h1 h2 => let ⟨a, b, c, _⟩ := hp_uns h1 h2; ⟨a, b, c⟩,
      by rw [hs1_eq], hQueue, by rw [hs1_eq], hs1_c, hkn1, hunr_le, hp_failed.trans hnewLive⟩
  cases hrc : n.entry.reach with
  | Stale =>
    have hs'_id : s' = s := by
      unfold discovery.Link.neighbour_timer at hnt
      simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
      rw [hrc, ok.injEq] at hnt; exact hnt.symm
    subst s'
    refine ⟨s, es, q',
        { run := hnt, runs := hruns, silent := hsil, frame := rfl, owed_up_len_le := le_refl _,
          owed_len_le := le_refl _, rank_le := le_refl _, others_kept := fun _ _ _ => rfl,
          cache_post := ?_, rank_step := ?_, rank_eq := fun _ => rfl, inv := inv',
          cooldown := futureFailedAt_unfailed hn hlive, capacity := id }⟩
    · intro n' hn' _ _ _; rw [hn, Option.some.injEq] at hn'; subst hn'
      exact ⟨fun h => (by simp [hrc] at h), fun h => (by simp [hrc] at h),
        fun h _ => (by rcases h with h | h <;> simp [hrc] at h),
        fun hw => absurd hwn hw⟩
    · rintro _ (⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩) <;> (rw [hrc] at h; cases h)
  | Reachable =>
    by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · have hel_t : elapsed s.now n.since s.nd.reachable_ms = ok true := by
        rw [elapsed_spec, decide_eq_true hel]
      let after1 : nd.Entry := { n.entry with reach := .Stale }
      have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some after1, nd.NO_ACTIONS) := by
        dsimp only [after1]
        rcases hne : n.entry with ⟨rc, lk, rt⟩
        rw [hne] at hrc; dsimp only at hrc; subst hrc
        unfold nd.nud_step nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
      have hs_fin : discovery.Link.finish_apply6 Mem s s.now place
          { address := n.address, entry := after1, since := s.now, deadline := core.num.U64.MAX,
            sent := 0#u8, failed := false, want_ns := .Nothing, ns_spaced_from := n.ns_spaced_from } = ok s' := by
        unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
        rw [hrc, hel_t, Std.bind_ok] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, ↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
        unfold discovery.Link.apply6 at hnt
        have hq : nd.NO_ACTIONS.queued = .Keep := by simp [nd.NO_ACTIONS]
        have hnr : nd.NO_ACTIONS.routers = .Keep := by simp [nd.NO_ACTIONS]
        have hns : nd.NO_ACTIONS.solicit = .Nothing := by simp [nd.NO_ACTIONS]
        have hne8 : place ≠ 8#usize := fun h => by rw [h] at hpl; simp at hpl
        have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
        simp only [hlive, Bool.false_or, Bool.or_false, hnr, hq, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hplace_ok, cache_len_eq,
          hne8, mem_cache_ref, array_as_ref_eq, hidx, decide_false, Bool.false_and,
          same_reach_spec, hrc, after1, hns, Bool.true_or, Bool.or_true, not_false_eq_true,
          decide_true, Bool.and_false, Bool.or_false] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, hrc, reduceCtorEq, decide_false, Bool.false_or, not_false_eq_true, decide_true, Bool.true_or,
          ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at hnt
        exact hnt
      obtain ⟨place', asrc, hasrc, hp_addr, hp_ent, hp_same, -, hup_eq, hQueue, hrtr_eq, hc_eq, hkn_le, hunr_le, hp_live⟩ :=
        hfin_same _ hs_fin rfl rfl (fun _ => by rw [hrc]; intro h; cases h)
      have hp_eq := hp_same (Or.inl rfl)
      have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val place' (by omega)
      rw [hn_el] at hsum
      have hw_old : cacheSlotWeight n = 60 := by
        simp [cacheSlotWeight, beq_false_of_ne hnz, hlive, hrc]
      have hw_new : cacheSlotWeight place' = 0 := by
        rw [hp_eq]; simp [cacheSlotWeight, beq_false_of_ne hnz, after1]
      have hcore_lt : coreWakeRank s' < coreWakeRank s := by
        have hcore_s' : coreWakeRank s' =
            (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
            10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
            (s'.nd.cache.val.map cacheSlotWeight).sum +
            40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
          unfold coreWakeRank; conv_lhs => rw [hs'_eq]; rw [hrtr_eq]
          rfl
        rw [hcore_s', hc_eq]; unfold coreWakeRank; omega
      refine ⟨s', es, q',
          { run := hnt,
            runs := hruns,
            silent := hsil,
            frame := hs'_eq,
            owed_up_len_le := by rw [hup_eq],
            owed_len_le := hQueue,
            rank_le := by omega,
            others_kept := fun j hj hne => by rw [hc_eq, List.getElem?_set_ne (Ne.symm hne)],
            cache_post := ?_,
            rank_step := fun _ _ => hcore_lt,
            rank_eq := fun h => by omega,
            inv := inv',
            cooldown := futureFailedAt_unfailed
              (by rw [hc_eq, List.getElem?_set_self (by omega)]) hp_live,
            capacity := fun cap => cap.replace_nd hn (by rw [hs'_eq]) hc_eq (by
              rw [hup_eq]
              simp [isPendingNd, hrc, hp_ent, hp_addr, hp_live, hlive, hnz, after1]) }⟩
      intro n' hn' _ _ _
      rw [hc_eq, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
      rw [hp_eq]
      exact ⟨fun h => (by cases h), fun h => (by cases h),
        fun h _ => (by rcases h with h | h <;> cases h), fun hw => absurd rfl hw⟩
    · have hel_f : elapsed s.now n.since s.nd.reachable_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      have hs'_id : s' = s := by
        unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
        rw [hrc, hel_f, Std.bind_ok] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; exact hnt.symm
      subst s'
      refine ⟨s, es, q',
          { run := hnt, runs := hruns, silent := hsil, frame := rfl, owed_up_len_le := le_refl _,
            owed_len_le := le_refl _, rank_le := le_refl _, others_kept := fun _ _ _ => rfl,
            cache_post := ?_, rank_step := ?_, rank_eq := fun _ => rfl, inv := inv',
            cooldown := futureFailedAt_unfailed hn hlive, capacity := id }⟩
      · intro n' hn' _ _ _; rw [hn, Option.some.injEq] at hn'; subst hn'
        exact ⟨fun _ => (by omega), fun h => (by simp [hrc] at h),
          fun h _ => (by rcases h with h | h <;> simp [hrc] at h),
          fun hw => absurd hwn hw⟩
      · rintro _ (⟨-, h⟩ | ⟨h, -⟩ | ⟨h | h, -⟩)
        · exact absurd h hel
        · rw [hrc] at h; cases h
        · rw [hrc] at h; cases h
        · rw [hrc] at h; cases h
  | Delay =>
    by_cases hel : n.since.val + 5000 ≤ s.now.val
    · have hel_t : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok true := by
        rw [elapsed_spec, h5000, decide_eq_true hel]
      let after1 : nd.Entry := { n.entry with reach := .Probe }
      let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
      have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some after1, acts) := by
        dsimp only [after1, acts]
        rcases hne : n.entry with ⟨rc, lk, rt⟩
        rw [hne] at hrc; dsimp only at hrc; subst hrc
        unfold nd.nud_step nd.soliciting nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
      have hs_fin : discovery.Link.finish_apply6 Mem s s.now place
          { address := n.address, entry := after1, since := s.now, deadline := core.num.U64.MAX,
            sent := 0#u8, failed := false, want_ns := .Unicast, ns_spaced_from := n.ns_spaced_from } = ok s' := by
        unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
        rw [hrc, hel_t, Std.bind_ok] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, ↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
        unfold discovery.Link.apply6 at hnt
        have hq : acts.queued = .Keep := by simp [acts, nd.NO_ACTIONS]
        have hnr : acts.routers = .Keep := by simp [acts, nd.NO_ACTIONS]
        have hns : acts.solicit = .Unicast := by simp [acts]
        have hne8 : place ≠ 8#usize := fun h => by rw [h] at hpl; simp at hpl
        have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
        simp only [hlive, Bool.false_or, Bool.or_false, hnr, hq, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hplace_ok, cache_len_eq,
          hne8, mem_cache_ref, array_as_ref_eq, hidx, decide_false, Bool.false_and,
          same_reach_spec, hrc, after1, hns, Bool.true_or, Bool.or_true, not_false_eq_true,
          decide_true, Bool.and_false, Bool.or_false] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, hrc, reduceCtorEq, decide_false, Bool.false_or, not_false_eq_true, decide_true, Bool.true_or,
          ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at hnt
        exact hnt
      obtain ⟨place', asrc, hasrc, hp_addr, hp_ent, hp_same, hp_uns, hup_eq, hQueue, hrtr_eq, hc_eq, hkn_le, hunr_le, hp_live⟩ :=
        hfin_same _ hs_fin rfl rfl (fun _ => by rw [hrc]; intro h; cases h)
      have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val place' (by omega)
      rw [hn_el] at hsum
      have hw_old : cacheSlotWeight n = 40 := by
        simp [cacheSlotWeight, beq_false_of_ne hnz, hlive, hrc]
      have hw_new : cacheSlotWeight place' ≤ 18 := by
        unfold cacheSlotWeight
        rw [hp_addr, hp_live, hp_ent, beq_false_of_ne hnz]
        simp only [Bool.false_eq_true, ↓reduceIte, after1]
        cases place'.want_ns <;> simp [hp_live] <;> omega
      have hcore_lt : coreWakeRank s' < coreWakeRank s := by
        have hcore_s' : coreWakeRank s' =
            (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
            10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
            (s'.nd.cache.val.map cacheSlotWeight).sum +
            40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
          unfold coreWakeRank; conv_lhs => rw [hs'_eq]; rw [hrtr_eq]
          rfl
        rw [hcore_s', hc_eq]; unfold coreWakeRank; omega
      refine ⟨s', es, q',
          { run := hnt,
            runs := hruns,
            silent := hsil,
            frame := hs'_eq,
            owed_up_len_le := by rw [hup_eq],
            owed_len_le := hQueue,
            rank_le := by omega,
            others_kept := fun j hj hne => by rw [hc_eq, List.getElem?_set_ne (Ne.symm hne)],
            cache_post := ?_,
            rank_step := fun _ _ => hcore_lt,
            rank_eq := fun h => by omega,
            inv := inv',
            cooldown := futureFailedAt_unfailed
              (by rw [hc_eq, List.getElem?_set_self (by omega)]) hp_live,
            capacity := fun cap => cap.replace_nd hn (by rw [hs'_eq]) hc_eq (by
              rw [hup_eq]
              simp [isPendingNd, hrc, hp_ent, hp_addr, hp_live, hlive, hnz, after1]) }⟩
      intro n' hn' _ _ _
      rw [hc_eq, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
      refine ⟨fun h => (by rw [hp_ent] at h; cases h), fun h => (by rw [hp_ent] at h; cases h), fun _ hwn' => ?_, fun hwn' => ?_⟩
      · by_cases has0 : asrc = 0#u128
        · have hsince' := (hp_uns (by simp) has0).2.2
          have hret_pos := inv.retrans_bounds.1
          rw [hsince']; omega
        · have hp_eq := hp_same (Or.inr has0)
          rw [hp_eq] at hwn'; cases hwn'
      · by_cases has0 : asrc = 0#u128
        · exact absurd (hp_uns (by simp) has0).1 hwn'
        · exact ⟨asrc, hasrc, has0⟩
    · have hel_f : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok false := by
        rw [elapsed_spec, h5000, decide_eq_false hel]
      have hs'_id : s' = s := by
        unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
        rw [hrc, hel_f, Std.bind_ok] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; exact hnt.symm
      subst s'
      refine ⟨s, es, q',
          { run := hnt, runs := hruns, silent := hsil, frame := rfl, owed_up_len_le := le_refl _,
            owed_len_le := le_refl _, rank_le := le_refl _, others_kept := fun _ _ _ => rfl,
            cache_post := ?_, rank_step := ?_, rank_eq := fun _ => rfl, inv := inv',
            cooldown := futureFailedAt_unfailed hn hlive, capacity := id }⟩
      · intro n' hn' _ _ _; rw [hn, Option.some.injEq] at hn'; subst hn'
        exact ⟨fun h => (by simp [hrc] at h), fun _ => (by omega),
          fun h _ => (by rcases h with h | h <;> simp [hrc] at h),
          fun hw => absurd hwn hw⟩
      · rintro _ (⟨h, -⟩ | ⟨-, h⟩ | ⟨h | h, -⟩)
        · rw [hrc] at h; cases h
        · exact absurd h hel
        · rw [hrc] at h; cases h
        · rw [hrc] at h; cases h
  | Incomplete | Probe =>
    by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
    · have hel_t : elapsed s.now n.since s.nd.retrans_ms = ok true := by
        rw [elapsed_spec, decide_eq_true hel]
      have hsent_le3 : n.sent.val ≤ 3 := hn_cf.2.2.2.1
      by_cases hlt3 : n.sent.val < 3
      · -- RetransTimeout with `sent < 3`: re-solicit!
        let sol_a : nd.Solicit := match n.entry.reach with | .Incomplete => .Multicast | _ => .Unicast
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := sol_a }
        have hsol_nz : sol_a ≠ .Nothing := by dsimp only [sol_a]; rw [hrc]; intro h; cases h
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
          dsimp only [acts, sol_a]
          have hlt_u8 : n.sent < 3#u8 := hlt3
          rcases hne : n.entry with ⟨rc, lk, rt⟩
          rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
          unfold nd.nud_step nd.retrans_timeout nd.soliciting
          simp only [nd.NO_ACTIONS, nd.MAX_MULTICAST_SOLICIT, nd.MAX_UNICAST_SOLICIT, Std.bind_ok]
          rw [ite_eq_left hlt_u8]
        have hs_fin : discovery.Link.finish_apply6 Mem s s.now place
            { address := n.address, entry := n.entry, since := s.now, deadline := core.num.U64.MAX,
              sent := n.sent, failed := false, want_ns := sol_a, ns_spaced_from := n.ns_spaced_from } = ok s' := by
          unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
          rw [hrc, hel_t, Std.bind_ok] at hnt
          simp only [hlive, Bool.false_or, Bool.or_false, ↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
          unfold discovery.Link.apply6 at hnt
          have hq : acts.queued = .Keep := by simp [acts, nd.NO_ACTIONS]
          have hnr : acts.routers = .Keep := by simp [acts, nd.NO_ACTIONS]
          have hns : acts.solicit = sol_a := by simp [acts]
          have hne8 : place ≠ 8#usize := fun h => by rw [h] at hpl; simp at hpl
          have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
          cases hsol_c : sol_a with
          | Nothing => exact absurd hsol_c hsol_nz
          | Multicast | Unicast =>
            simp only [hlive, Bool.false_or, Bool.or_false, hnr, hq, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hplace_ok, cache_len_eq,
              hne8, mem_cache_ref, array_as_ref_eq, hidx, decide_false, Bool.false_and,
              same_reach_spec, hrc, hns, hsol_c, Bool.true_or, Bool.or_true, not_true_eq_false,
              not_false_eq_true, decide_true, Bool.and_false, Bool.or_false, Bool.and_self] at hnt
            exact hnt
        obtain ⟨place', asrc, hasrc, hp_addr, hp_ent, hp_same, hp_uns, hup_eq, hQueue, hrtr_eq, hc_eq, hkn_le, hunr_le, hp_live⟩ :=
          hfin_same _ hs_fin rfl rfl id
        have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val place' (by omega)
        rw [hn_el] at hsum
        have hw_lt : cacheSlotWeight place' < cacheSlotWeight n := by
          by_cases has0 : asrc = 0#u128
          · obtain ⟨hwn', hsent', -⟩ := hp_uns hsol_nz has0
            have hsent_val : place'.sent.val = n.sent.val + 1 := by
              rw [hsent', u8_sat_add_1 n.sent (by omega)]
            have h1 := cacheSlotWeight_sent_inc n place'.sent hnz hlive (by simp [hrc]) (by omega) hsent_val
            have hpeq : cacheSlotWeight place' = cacheSlotWeight { n with sent := place'.sent, want_ns := .Nothing } := by
              unfold cacheSlotWeight; rw [hp_addr, hp_live, hp_ent, hwn']; simp [hlive]
            omega
          · have hp_eq := hp_same (Or.inr has0)
            have h1 := cacheSlotWeight_retrans_want_ns n sol_a hnz hlive (by simp [hrc]) hwn hsol_nz
            have hpeq : cacheSlotWeight place' = cacheSlotWeight { n with want_ns := sol_a } := by
              rw [hp_eq]
              simp [cacheSlotWeight, hlive]
            omega
        have hcore_lt : coreWakeRank s' < coreWakeRank s := by
          have hcore_s' : coreWakeRank s' =
              (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
              10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
              (s'.nd.cache.val.map cacheSlotWeight).sum +
              40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
            unfold coreWakeRank; conv_lhs => rw [hs'_eq]; rw [hrtr_eq]
            rfl
          rw [hcore_s', hc_eq]; unfold coreWakeRank; omega
        refine ⟨s', es, q',
            { run := hnt,
              runs := hruns,
              silent := hsil,
              frame := hs'_eq,
              owed_up_len_le := by rw [hup_eq],
              owed_len_le := hQueue,
              rank_le := by omega,
              others_kept := fun j hj hne => by rw [hc_eq, List.getElem?_set_ne (Ne.symm hne)],
              cache_post := ?_,
              rank_step := fun _ _ => hcore_lt,
              rank_eq := fun h => by omega,
              inv := inv',
              cooldown := futureFailedAt_unfailed
                (by rw [hc_eq, List.getElem?_set_self (by omega)]) hp_live,
              capacity := fun cap => cap.replace_nd hn (by rw [hs'_eq]) hc_eq (by
                rw [hup_eq]
                simp [isPendingNd, hrc, hp_ent, hp_addr, hp_live, hlive, hnz]) }⟩
        intro n' hn' _ _ _
        rw [hc_eq, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
        refine ⟨fun h => (by rw [hp_ent, hrc] at h; cases h), fun h => (by rw [hp_ent, hrc] at h; cases h), fun _ hwn' => ?_, fun hwn' => ?_⟩
        · by_cases has0 : asrc = 0#u128
          · have hsince' := (hp_uns hsol_nz has0).2.2
            have hret_pos := inv.retrans_bounds.1
            rw [hsince']; omega
          · have hp_eq := hp_same (Or.inr has0)
            rw [hp_eq] at hwn'; exact absurd hwn' hsol_nz
        · by_cases has0 : asrc = 0#u128
          · exact absurd (hp_uns hsol_nz has0).1 hwn'
          · exact ⟨asrc, hasrc, has0⟩
      · -- At the retry limit, incomplete resolution queues a failure and probe expiry clears the row.
        have hsent3 : n.sent = 3#u8 := UScalar.eq_of_val_eq (by change n.sent.val = 3; omega)
        have hrc_or : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe := by rw [hrc]; simp
        rcases hrc_or with hrc_i | hrc_p
        · let acts : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
            rw [hsent3]; dsimp only [acts]
            rcases hne : n.entry with ⟨rc, lk, rt⟩
            rw [hne] at hrc_i; dsimp only at hrc_i; subst hrc_i
            unfold nd.nud_step nd.retrans_timeout
            simp only [nd.MAX_MULTICAST_SOLICIT, Std.bind_ok]
            rw [ite_eq_right (show ¬ (3#u8 < 3#u8) by decide)]
          have hfailure : discovery.Link.fail_resolution6 Mem s s.now n.address = ok s' := by
            unfold discovery.Link.neighbour_timer at hnt
            simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
            rw [hrc_i, hel_t, Std.bind_ok] at hnt
            simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
            simpa [discovery.Link.apply6, acts] using hnt
          by_cases room : s.owed_up_len.val < 32
          · have first : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
              intro j hj nb hnb same
              exact inv.cache_nodup j place.val (by omega) hpl (by omega) _ _ hnb hn (same ▸ hnz) hnz same
            obtain ⟨next, deadline, fail_resolution6_room_post⟩ :=
              fail_resolution6_room s s.now n.address inv.owed_up_start_lt room inv.owed_start_lt
                inv.owed_len_le place hpl n hn rfl hnz first
            have write := fail_resolution6_room_post.run
            have deadlineValue := fail_resolution6_room_post.deadline_val
            have fields := fail_resolution6_room_post.frame
            have cache := fail_resolution6_room_post.cache_val
            have upLen := fail_resolution6_room_post.len_eq
            have queueLen := fail_resolution6_room_post.owed_len_le
            have queue := fail_resolution6_room_post.owed_ring
            have identical := Result.ok_injective (write.symm.trans hfailure)
            subst next
            have unicast : n.address ≠ nd.ALL_NODES := by
              intro all
              have bad := inv.cache_nonmcast n hn_mem hnz
              exact bad (all ▸ (isMulticast_ip6Of_iff nd.ALL_NODES).mp (by rw [ip6Of_allNodes]; decide))
            have unresolved := unresolvedNoCacheCount_fail_le hn unicast cache queue
            have known : knownNdCount s' ≤ knownNdCount s := by
              unfold knownNdCount
              rw [queue]
              exact countP_filter_le _ _ _
            have sum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val
              { n with failed := true, deadline } (by omega)
            rw [hn_el] at sum
            have less := cacheSlotWeight_fail n deadline hnz hlive (Or.inl hrc_i) hsent_le3
            have core : coreWakeRank s' < coreWakeRank s := by
              have solicitation : s'.nd.solicit_at = s.nd.solicit_at := by rw [fields]
              have routers : s'.nd.routers = s.nd.routers := by rw [fields]
              have own : s'.nd.own = s.nd.own := by rw [fields]
              have ownLen : s'.nd.own_len = s.nd.own_len := by rw [fields]
              unfold coreWakeRank
              rw [solicitation, routers, own, ownLen, cache]
              omega
            refine ⟨s', es, q',
                { run := hnt, runs := hruns, silent := hsil, frame := hs'_eq,
                  owed_up_len_le := by omega, owed_len_le := queueLen, rank_le := core.le,
                  others_kept := ?_, cache_post := ?_, rank_step := fun _ _ => core,
                  rank_eq := fun equal => (Nat.ne_of_lt core equal).elim, inv := inv',
                  cooldown := ?_, capacity := ?_ }⟩
            · intro j _ different
              rw [cache, List.getElem?_set_ne (Ne.symm different)]
            · intro row read _ _ live
              rw [cache, List.getElem?_set_self (by omega), Option.some.injEq] at read
              subst row
              cases live
            · intro row read _ _ half
              rw [cache, List.getElem?_set_self (by omega), Option.some.injEq] at read
              subst row
              change s.now.val < deadline.val
              have duration : UNREACHABLE_MS.val = 3000 := by rw [UNREACHABLE_MS]; rfl
              rw [deadlineValue, duration]
              have := u64_max_nat
              omega
            · intro cap
              apply cap.replace_nd hn (by rw [fields]) cache
              simp [isPendingNd, hrc_i, hnz, hlive, upLen]
          · have unchanged := fail_resolution6_full s s.now n.address room
            have identical := Result.ok_injective (unchanged.symm.trans hfailure)
            subst s'
            refine ⟨s, es, q',
                { run := hnt, runs := hruns, silent := hsil, frame := rfl,
                  owed_up_len_le := le_refl _, owed_len_le := le_refl _, rank_le := le_refl _,
                  others_kept := fun _ _ _ => rfl, cache_post := ?_, rank_step := ?_,
                  rank_eq := fun _ => rfl, inv := inv',
                  cooldown := futureFailedAt_unfailed hn hlive, capacity := id }⟩
            · intro _ _ _ allowed _
              rcases allowed with empty | cap
              · omega
              · exact (room (cap.room_for_nd hn_mem (by simp [isPendingNd, hnz, hlive, hrc_i]))).elim
            · intro empty _
              omega
        · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
            rw [hsent3]
            rcases hne : n.entry with ⟨rc, lk, rt⟩
            rw [hne] at hrc_p; dsimp only at hrc_p; subst hrc_p
            unfold nd.nud_step nd.retrans_timeout
            simp only [nd.MAX_UNICAST_SOLICIT, Std.bind_ok]
            rw [ite_eq_right (show ¬ (3#u8 < 3#u8) by decide)]
          have happly : discovery.Link.apply6 Mem s s.now n.address none nd.NO_ACTIONS .No = ok s' := by
            unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
            rw [hrc_p, hel_t, Std.bind_ok] at hnt
            simp only [hlive, Bool.false_or, Bool.or_false, ↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
            exact hnt
          unfold discovery.Link.apply6 at happly
          have hpl_lt8 : place < 8#usize := hpl
          have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
          let s4 : ArrayLink := { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld n.ns_spaced_from } }
          have hnote : discovery.Link.note_ns_evicted Mem s n.ns_spaced_from = ok s4 := note_ns_evicted_spec s n.ns_spaced_from
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s4.nd.cache.to_slice place nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s4.nd.cache sl2
          have hc_val : c_arr.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
            have hb : sl2.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
              rw [hsl2v, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s4.nd.cache sl2 (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
          have hs'_val : s' = { s4 with nd := { s4.nd with cache := c_arr } } := by
            have hr0 : nd.NO_ACTIONS.routers = .Keep := by simp [nd.NO_ACTIONS]
            have hq0 : nd.NO_ACTIONS.queued = .Keep := by simp [nd.NO_ACTIONS]
            simp only [hr0, hq0, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
              hplace_ok, cache_len_eq, hpl_lt8, mem_cache_ref, array_as_ref_eq, hidx, hnote,
              mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl2, ok.injEq] at happly
            exact happly.symm
          have hunr_eq : unresolvedNoCacheCount s' = unresolvedNoCacheCount s := by
            have hcache_s' : s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by rw [hs'_val]; exact hc_val
            have how_s' : s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
              rw [hs'_val]; exact ⟨rfl, rfl, rfl⟩
            unfold unresolvedNoCacheCount
            rw [how_s'.1, how_s'.2.1, how_s'.2.2, hcache_s']
            apply List.countP_congr
            intro x hx
            cases x with
            | Arp _ => rfl
            | Nd out =>
              cases htl : out.target_link with
              | Known => simp [resolveWithoutLive, htl]
              | Resolve =>
                have hne_dst : out.destination ≠ n.address := by
                  intro hdst
                  have hkn := resolved_not_resolve_of_stateInv inv hx hn_mem hnz hdst.symm (by rw [hrc_p]; intro h; cases h)
                  rw [htl] at hkn; cases hkn
                have hsame : liveCacheMatches out.destination nd.NO_NEIGHBOUR6 =
                    liveCacheMatches out.destination n := by
                  simp [liveCacheMatches, nd.NO_NEIGHBOUR6, hlive, beq_false_of_ne hne_dst.symm]
                simp only [resolveWithoutLive, htl, cacheAny_set_eq hn hsame]
          have hkn_eq : knownNdCount s' = knownNdCount s := by rw [hs'_val]; rfl
          have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val nd.NO_NEIGHBOUR6 (by omega)
          rw [hn_el] at hsum
          have hw_del := cacheSlotWeight_delete n hnz hlive (Or.inr hrc_p) hsent_le3
          have hcore_lt : coreWakeRank s' < coreWakeRank s := by
            have hcore_s' : coreWakeRank s' =
                (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
                10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
                10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
                ((s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6).map cacheSlotWeight).sum +
                40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
              have h1 : s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.routers = s.nd.routers ∧
                  s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
                  s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
                rw [hs'_val]; exact ⟨rfl, rfl, rfl, rfl, hc_val⟩
              unfold coreWakeRank; rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
            rw [hcore_s', hunr_eq, hkn_eq]; unfold coreWakeRank; omega
          refine ⟨s', es, q',
              { run := hnt,
                runs := hruns,
                silent := hsil,
                frame := hs'_eq,
                owed_up_len_le := by rw [hs'_val],
                owed_len_le := by rw [hs'_val],
                rank_le := by omega,
                others_kept := fun j hj hne => by rw [hs'_val]; dsimp only; rw [hc_val, List.getElem?_set_ne (Ne.symm hne)],
                cache_post := ?_,
                rank_step := fun _ _ => hcore_lt,
                rank_eq := fun h => by omega,
                inv := inv',
                cooldown := futureFailedAt_empty (by
                  rw [hs'_val]
                  dsimp only
                  rw [hc_val, List.getElem?_set_self (by omega)]),
                capacity := ?_ }⟩
          · intro n' hn' hnz' _ _
            rw [hs'_val] at hn'; dsimp only at hn'
            rw [hc_val, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
            simp [nd.NO_NEIGHBOUR6] at hnz'
          · intro cap
            apply cap.replace_nd hn (by rw [hs'_eq]) (by rw [hs'_val]; exact hc_val)
            rw [hs'_val]
            simp [isPendingNd, nd.NO_NEIGHBOUR6, hrc_p, s4]
    · have hel_f : elapsed s.now n.since s.nd.retrans_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      have hs'_id : s' = s := by
        unfold discovery.Link.neighbour_timer at hnt; simp only [hlive, Bool.false_eq_true, ↓reduceIte] at hnt
        rw [hrc, hel_f, Std.bind_ok] at hnt
        simp only [hlive, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; exact hnt.symm
      subst s'
      refine ⟨s, es, q',
          { run := hnt, runs := hruns, silent := hsil, frame := rfl, owed_up_len_le := le_refl _,
            owed_len_le := le_refl _, rank_le := le_refl _, others_kept := fun _ _ _ => rfl,
            cache_post := ?_, rank_step := ?_, rank_eq := fun _ => rfl, inv := inv',
            cooldown := futureFailedAt_unfailed hn hlive, capacity := id }⟩
      · intro n' hn' _ _ _; rw [hn, Option.some.injEq] at hn'; subst hn'
        exact ⟨fun h => (by simp [hrc] at h), fun h => (by simp [hrc] at h),
          fun _ _ => (by omega), fun hw => absurd hwn hw⟩
      · rintro _ (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
        · rw [hrc] at h; cases h
        · rw [hrc] at h; cases h
        · exact absurd h hel

/-- What `timers_loop1_rank_post` gives about `s'`, `es`, `q'`. -/
structure TimersLoop1RankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (place : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop1 Mem s s.now place = ok
      (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
       s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
       s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
       s'.now, s'.due, s'.unheld_since, s'.arp_due)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
      due := s'.due }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  due_le : s'.due.val ≤ s.due.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  before_place : (∀ j < place.val, s'.nd.cache.val[j]? = s.nd.cache.val[j]?)
  post_slots : (∀ j, place.val ≤ j → j < 8 → ∀ n', s'.nd.cache.val[j]? = some n' → n'.address ≠ 0#u128 →
      (s'.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n'.failed = false →
      (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
      (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
      ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
        s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
      (n'.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128))
  strict : (s'.owed_up_len.val = 0 →
      (∃ j, place.val ≤ j ∧ j < 8 ∧ ∃ n, s.nd.cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧
        n.failed = false ∧ ((n.want_ns = .Nothing ∧
          ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
           (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
           ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
         (n.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s.nd = ok 0#u128))) →
      coreWakeRank s' < coreWakeRank s)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s' = s)
  inv : StateInv c s' q'
  cooldown : (∀ j, place.val ≤ j → j < 8 → FutureFailedAt s' j s.now.val)
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Loop rank & quiescence postcondition for `discovery.Link.timers_loop1`. -/
theorem timers_loop1_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize),
      place.val ≤ 8 → 8 - place.val = k →
      s.due.val ≤ s.now.val →
      ∃ s' es q', TimersLoop1RankPostPost c s q place s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv place hpl hdiff _
    have hge : ¬ (place < 8#usize) := fun h => by have : place.val < 8 := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
      fun _ _ => rfl, fun j h1 h2 => by omega, fun _ ⟨j, h1, h2, _⟩ => by omega, fun _ => rfl, inv, fun j lower upper => by omega, id⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv place hpl hdiff hdue_le
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have hn_el : s.nd.cache.val[place.val]'(by omega) = n := by
      have h := List.getElem?_eq_getElem (by omega : place.val < s.nd.cache.val.length)
      rw [hn_get] at h; exact Option.some.inj h.symm
    obtain ⟨asrc, hasrc, -, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
      (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
    have hbody : ∃ s1 es1 q1,
        (if n.address != 0#u128 then do
            let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i1 ← nd.Nd.assigned_source Mem s.nd
            if (¬ b) && (i1 = 0#u128) then do
              let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
              let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
              let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
              let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
              let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
                else ok (entry.deadline, fun s3 => s3)
              let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
              let s4 := back s3
              let t := as_mut_back s4
              ok { s with nd := { s.nd with cache := t } }
            else
              let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              if b1 && (n.deadline <= s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ } else ok s
          else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with
            cache := s1.nd.cache, routers := s1.nd.routers, dests := s1.nd.dests,
            generation := s1.nd.generation, ns_unheld := s1.nd.ns_unheld }
          owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len
          due := s1.due } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        s1.owed_len.val ≤ s.owed_len.val ∧
        s1.due.val ≤ s.due.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ n', s1.nd.cache.val[place.val]? = some n' → n'.address ≠ 0#u128 →
          (s1.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n'.failed = false →
          (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
          (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
          ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
            s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
          (n'.want_ns ≠ .Nothing → asrc ≠ 0#u128)) ∧
        (n.address ≠ 0#u128 → s1.owed_up_len.val = 0 → n.failed = false →
          ((n.want_ns = .Nothing ∧
            ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
             (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
             ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
           (n.want_ns ≠ .Nothing ∧ asrc = 0#u128)) →
          coreWakeRank s1 < coreWakeRank s) ∧
        (coreWakeRank s1 = coreWakeRank s → s1 = s) ∧
        StateInv c s1 q1 ∧ FutureFailedAt s1 place.val s.now.val ∧
        (ResolutionCapacity s → ResolutionCapacity s1) := by
      by_cases hnz : n.address = 0#u128
      · refine ⟨s, [], q, by simp [hnz], .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
          fun _ _ _ => rfl, ?_, fun h => absurd hnz h, fun _ => rfl, inv, ?_, id⟩
        · intro n' hn' hnz'; rw [hn_get, Option.some.injEq] at hn'; subst hn'; exact absurd hnz hnz'
        · intro row hrow nonzero _ _
          rw [hn_get, Option.some.injEq] at hrow
          subst row
          exact (nonzero hnz).elim
      · have hnz_b : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        have hcf := inv.cache_fields n (List.mem_of_getElem? hn_get) hnz
        cases hwn : n.want_ns with
        | Nothing =>
          have hrec_n : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp at hwn; subst hwn; rfl
          have hd_nt : decide (¬ true = true) = false := by decide
          have hd_nT : decide (¬ True) = false := by decide
          by_cases hdl : n.deadline ≤ s.now
          · have hd_dl : decide (n.deadline ≤ s.now) = true := decide_eq_true hdl
            obtain ⟨s1, es1, q1, neighbour_timer_rank_post_post⟩ :=
              neighbour_timer_rank_post inv place hpl8 n hn_get hnz hwn (fun _ => hdl)
            have hnt := neighbour_timer_rank_post_post.run
            have hr1 := neighbour_timer_rank_post_post.runs
            have hs1 := neighbour_timer_rank_post_post.silent
            have h1eq := neighbour_timer_rank_post_post.frame
            have hup1 := neighbour_timer_rank_post_post.owed_up_len_le
            have hol1 := neighbour_timer_rank_post_post.owed_len_le
            have hcore1 := neighbour_timer_rank_post_post.rank_le
            have hoth1 := neighbour_timer_rank_post_post.others_kept
            have hpost1 := neighbour_timer_rank_post_post.cache_post
            have hstr1 := neighbour_timer_rank_post_post.rank_step
            have hrtr1 := neighbour_timer_rank_post_post.rank_eq
            have hinv1 := neighbour_timer_rank_post_post.inv
            have cooldown1 := neighbour_timer_rank_post_post.cooldown
            have cap1 := neighbour_timer_rank_post_post.capacity
            have hdue1 : s1.due.val ≤ s.due.val := by
              obtain ⟨s1', _, _, neighbour_timer_post⟩ := neighbour_timer_spec inv place hpl8 n hn_get hnz hwn (fun _ => hdl)
              have hnt' := neighbour_timer_post.run
              have hd1 := neighbour_timer_post.due_le
              rw [hnt, ok.injEq] at hnt'; subst hnt'; exact hd1
            refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hol1, hdue1, hcore1, hoth1, ?_, ?_, hrtr1, hinv1, cooldown1, cap1⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and,
                Bool.false_eq_true, Bool.true_and, hd_dl, hrec_n, hnt]
            · intro n' hn' hnz' allowed live
              obtain ⟨p1, p2, p3, p4⟩ := hpost1 n' hn' hnz' allowed live
              refine ⟨p1, p2, p3, fun hwn' => ?_⟩
              obtain ⟨asrc', hasrc', hne'⟩ := p4 hwn'
              rw [hasrc, ok.injEq] at hasrc'; subst hasrc'; exact hne'
            · rintro _ empty _ (⟨-, hcond⟩ | ⟨hwn', -⟩)
              · exact hstr1 empty hcond
              · exact absurd rfl hwn'
          · have hd_dl : decide (n.deadline ≤ s.now) = false := decide_eq_false hdl
            have hnow_lt_dl : s.now.val < n.deadline.val := by scalar_tac
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
              fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv, ?_, id⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and,
                Bool.false_eq_true, Bool.true_and, hd_dl]
            · intro n' hn' _ _ live
              rw [hn_get, Option.some.injEq] at hn'; subst hn'
              have hdl_eq := hcf.2.2.2.2.2.2.2.2.1 live
              refine ⟨fun hr => ?_, fun hr => ?_, fun hr _ => ?_, fun hw => absurd hwn hw⟩
              · simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.reachable_ms.val) (U64.max - 1); omega
              · simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + 5000) (U64.max - 1); omega
              · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq <;>
                  have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1) <;> omega
            · intro _ _ live
              have hdl_eq := hcf.2.2.2.2.2.2.2.2.1 live
              rintro (⟨-, ⟨hr, hle⟩ | ⟨hr, hle⟩ | ⟨hr | hr, hle⟩⟩ | ⟨hwn', -⟩)
              · exfalso; simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.reachable_ms.val) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + 5000) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1); omega
              · exact absurd rfl hwn'
            · intro row hrow _ _ _
              rw [hn_get, Option.some.injEq] at hrow
              subst row
              exact hnow_lt_dl
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by simp [hwn]
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nF : decide (¬ False) = true := by decide
          by_cases has0 : asrc = 0#u128
          · have hno_ass : ¬ ∃ a, q.nd.assigned a = true := by
              rintro ⟨a, ha⟩
              unfold _root_.Link.Calls.NdState.assigned at ha
              rw [inv.own_eq, List.any_eq_true] at ha
              obtain ⟨x, hx, hxp⟩ := ha
              obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
              cases hst : o.state <;> simp [hst] at hfm
              · subst hfm; simp at hxp
              · exact hasrc_z has0 o ho hst
            obtain ⟨dl1, s1, es1, q1, hdl1, hs1_def, hr1, hs1, hinv1⟩ :=
              LinkLayerNdCore.timers_loop1_ns_unsendable inv hdue_le place hpl8 n hn_get hnz hwn_nz hno_ass
            obtain ⟨⟨en0, hb0⟩, hm0, hen0v, hb0v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
            have hen0_eq : en0 = n := by
              have h := List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8 : place.val < s.nd.cache.val.length)
              rw [hn_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
            have hreach_ip := (hcf.2.2.2.2.2.2.1 hwn_nz).2
            have hsent_lt3 := (hcf.2.2.2.2.2.2.1 hwn_nz).1
            have hd_as0 : decide (asrc = 0#u128) = true := decide_eq_true has0
            let n_new : nd.Neighbour6 :=
              { n with since := s.now, deadline := dl1, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            have hs1_cval : s1.nd.cache.val = s.nd.cache.val.set place.val n_new := by
              rw [hs1_def]
              have hb : (s.nd.cache.to_slice.set place n_new).val = s.nd.cache.val.set place.val n_new := by
                rw [slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
            have hunr_eq : unresolvedNoCacheCount s1 = unresolvedNoCacheCount s := by
              have hs1_ow : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len := by
                rw [hs1_def]; exact ⟨rfl, rfl, rfl⟩
              unfold unresolvedNoCacheCount
              rw [hs1_ow.1, hs1_ow.2.1, hs1_ow.2.2, hs1_cval]
              apply List.countP_congr
              intro item _
              cases item with
              | Arp _ => rfl
              | Nd out =>
                cases target : out.target_link with
                | Known => simp [resolveWithoutLive, target]
                | Resolve =>
                  have hsame : liveCacheMatches out.destination n_new = liveCacheMatches out.destination n := rfl
                  simp only [resolveWithoutLive, target, cacheAny_set_eq hn_get hsame]
            have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val n_new (by omega)
            rw [hn_el] at hsum
            have hsent_val : n_new.sent.val = n.sent.val + 1 := by
              dsimp only [n_new]; exact u8_sat_add_1 n.sent (by omega)
            have hw_lt : cacheSlotWeight n_new + 2 ≤ cacheSlotWeight n := by
              have live := live_of_want inv (List.mem_of_getElem? hn_get) hnz (by simp [hwn])
              have h1 := cacheSlotWeight_sent_inc n n_new.sent hnz live hreach_ip (by omega) hsent_val
              have h2 : cacheSlotWeight n_new = cacheSlotWeight { n with sent := n_new.sent, want_ns := .Nothing } := by
                unfold cacheSlotWeight; rfl
              omega
            have hcore_lt : coreWakeRank s1 < coreWakeRank s := by
              have hcore_s1 : coreWakeRank s1 =
                  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
                  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
                  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
                  ((s.nd.cache.val.set place.val n_new).map cacheSlotWeight).sum +
                  40 * unresolvedNoCacheCount s1 + 100 * knownNdCount s := by
                have hkn1 : knownNdCount s1 = knownNdCount s := by rw [hs1_def]; rfl
                unfold coreWakeRank; rw [hkn1, hs1_cval]; conv_lhs => rw [hs1_def]
                rw [← hs1_cval, hs1_def]
              rw [hcore_s1, hunr_eq]; unfold coreWakeRank; omega
            refine ⟨s1, es1, q1, ?_, hr1, hs1, by rw [hs1_def], by rw [hs1_def], by rw [hs1_def], by rw [hs1_def],
              by omega, fun j hj hne => by rw [hs1_cval, List.getElem?_set_ne (Ne.symm hne)],
              ?_, fun _ _ _ _ => hcore_lt, fun h => by omega, hinv1, ?_, ?_⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_nF, hd_as0, Bool.true_and,
                mem_cache_mut, array_as_mut_eq, hm0, lift]
              rcases hreach_ip with hrc | hrc <;>
                (simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1]; rw [hs1_def, hen0_eq, hb0v])
            · intro n' hn' _ _ _
              rw [hs1_cval, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
              have hret_pos := inv.retrans_bounds.1
              refine ⟨fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun _ _ => (by dsimp only [n_new]; omega),
                fun h => absurd rfl h⟩
            · apply futureFailedAt_unfailed (row := n_new)
              · rw [hs1_cval, List.getElem?_set_self (by omega)]
              · change n.failed = false
                exact live_of_want inv (List.mem_of_getElem? hn_get) hnz hwn_nz
            · intro cap
              apply cap.replace_nd hn_get (by rw [hs1_def]) hs1_cval
              have same : isPendingNd n_new = isPendingNd n := rfl
              rw [same, hs1_def]
          · have hd_as0 : decide (asrc = 0#u128) = false := decide_eq_false has0
            have hreach_ip := (hcf.2.2.2.2.2.2.1 hwn_nz).2
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _, le_refl _,
              fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv,
              futureFailedAt_unfailed hn_get (live_of_want inv (List.mem_of_getElem? hn_get) hnz hwn_nz), id⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_nF, hd_as0,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            · intro n' hn' _ _ _
              rw [hn_get, Option.some.injEq] at hn'; subst hn'
              exact ⟨fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun _ h => (by simp [hwn] at h), fun _ => has0⟩
            · rintro _ _ _ (⟨h, -⟩ | ⟨-, h⟩)
              · cases h
              · exact absurd h has0
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hol1, hdue1, hcore1, hoth1, hpost1, hstr1, hrtr1, hinv1, hCool1, cap1⟩ := hbody
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_asrc : nd.Nd.assigned_source Mem s1.nd = ok asrc := by
      have hown_eq : s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]; exact ⟨rfl, rfl⟩
      unfold nd.Nd.assigned_source at hasrc ⊢
      unfold nd.Nd.owned at hasrc ⊢
      rw [hown_eq.1, hown_eq.2]; exact hasrc
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hol2, hdue2, hcore2, hpre2, hpost2, hstr2, hrtr2, hinv', hCool2, cap2⟩ :=
      ih hinv1 pl1 (by omega) (by omega) (by rw [hs1_now]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega, by omega, by omega, ?_, ?_, ?_,
      fun hceq => (hrtr2 (by omega)).trans (hrtr1 (by omega)), hinv', ?_, fun cap => cap2 (cap1 cap)⟩
    · rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, hn]
      exact (congrArg (fun r => Std.bind r (fun self1 => do let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1)) hs1_exec).trans
        (by rw [Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop2)
    · intro j hj; rw [hpre2 j (by omega), hoth1 j (by omega) (by omega)]
    · intro j hj1 hj2 n' hn' hnz' allowed live
      by_cases hjp : j = place.val
      · subst hjp
        rw [hpre2 place.val (by omega)] at hn'
        obtain ⟨p1, p2, p3, p4⟩ := hpost1 n' hn' hnz' (allowed.imp (fun empty => by omega) id) live
        exact ⟨p1, p2, p3, fun hwn' => ⟨asrc, hasrc, p4 hwn'⟩⟩
      · obtain ⟨p1, p2, p3, p4⟩ := hpost2 j (by omega) hj2 n' hn' hnz' (allowed.imp id cap1) live
        rw [hs1_now, hs1_rch] at p1; rw [hs1_now] at p2; rw [hs1_now, hs1_ret] at p3
        refine ⟨p1, p2, p3, fun hwn' => ?_⟩
        obtain ⟨asrc', hasrc', hne'⟩ := p4 hwn'
        rw [hs1_asrc, ok.injEq] at hasrc'; subst hasrc'
        exact ⟨asrc, hasrc, hne'⟩
    · rintro empty ⟨j, hj1, hj2, nj, hnj, hnjz, live, hcond⟩
      by_cases hjp : j = place.val
      · subst hjp
        rw [hn_get, Option.some.injEq] at hnj; subst hnj
        have hcond' : (n.want_ns = .Nothing ∧
            ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
             (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
             ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
            (n.want_ns ≠ .Nothing ∧ asrc = 0#u128) := by
          rcases hcond with h1 | ⟨hwn', has0'⟩
          · exact Or.inl h1
          · rw [hasrc, ok.injEq] at has0'; exact Or.inr ⟨hwn', has0'⟩
        have := hstr1 hnjz (by omega) live hcond'
        omega
      · have hnj1 : s1.nd.cache.val[j]? = some nj := by rw [hoth1 j hj2 hjp]; exact hnj
        have hcond1 : (nj.want_ns = .Nothing ∧
            ((nj.entry.reach = .Reachable ∧ nj.since.val + s1.nd.reachable_ms.val ≤ s1.now.val) ∨
             (nj.entry.reach = .Delay ∧ nj.since.val + 5000 ≤ s1.now.val) ∨
             ((nj.entry.reach = .Incomplete ∨ nj.entry.reach = .Probe) ∧ nj.since.val + s1.nd.retrans_ms.val ≤ s1.now.val))) ∨
            (nj.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s1.nd = ok 0#u128) := by
          rw [hs1_now, hs1_rch, hs1_ret]
          rcases hcond with h1 | ⟨hwn', has0'⟩
          · exact Or.inl h1
          · rw [hasrc, ok.injEq] at has0'; exact Or.inr ⟨hwn', has0' ▸ hs1_asrc⟩
        have := hstr2 empty ⟨j, by omega, hj2, nj, hnj1, hnjz, live, hcond1⟩
        omega
    · intro j lower upper
      by_cases atPlace : j = place.val
      · subst j
        intro row present nonzero failed
        rw [hpre2 place.val (by omega)] at present
        exact hCool1 row present nonzero failed
      · rw [← hs1_now]
        exact hCool2 j (by omega) upper

end LinkLayerWakeProgress
