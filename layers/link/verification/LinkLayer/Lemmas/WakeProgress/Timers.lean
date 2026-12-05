import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.NeighbourTimer
import LinkLayer.Lemmas.WakeProgress.Rank

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `timers_loop2_rank_post`, `timers_rank_post`, `timers_preserves_resolution_capacity`, `timers_rank_le`, `goodKnownCount`, `badKnownNoCacheCount`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

/-- Pure slot-wise characterization of `discovery.Link.timers_loop2` (no `StateInv` needed). -/
private theorem timers_loop2_pure :
    ∀ (k : Nat) (nd0 : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = k →
      ∃ n' : ArrayNd,
        discovery.Link.timers_loop2 Mem nd0 now r = ok n' ∧
        (∀ j < r.val, n'.routers.val[j]? = nd0.routers.val[j]?) ∧
        (∀ j, r.val ≤ j → j < 2 → ∀ rt rt',
          nd0.routers.val[j]? = some rt → n'.routers.val[j]? = some rt' →
          rt' = if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)
            then nd.NO_ROUTER6 else rt) := by
  intro k
  induction k with
  | zero =>
    intro nd0 now r hr hdiff
    have hge : ¬ (r < 2#usize) := fun h => by have : r.val < 2 := h; omega
    refine ⟨nd0, ?_, fun _ _ => rfl, fun j h1 h2 => by omega⟩
    rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro nd0 now r hr hdiff
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    have hlen2 : nd0.routers.val.length = 2 := routers_len_2 nd0
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec nd0.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
    have hrt_get : nd0.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [hlen2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hel_eq : elapsed now rt.since rt.lifetime_ms = ok (decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) :=
      elapsed_spec now rt.since rt.lifetime_ms
    have hstep1 : ∃ n1 : ArrayNd,
        (if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val) then do
            let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut nd0.routers
            let s2 ← Slice.update s1 r nd.NO_ROUTER6
            let t3 := as_mut_back s2
            let n1_ ← nd.Nd.drop_router Mem { nd0 with routers := t3 } rt.address
            let i15 ← lift (core.num.U64.wrapping_add n1_.generation 1#u64)
            ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
              n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
              n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
              n1_.random, i15, n1_.dests, n1_.enabled, n1_.enabled_at, n1_.rs_delay,
              n1_.last_rs, n1_.ns_unheld, n1_.dest_next)
          else
            ok (nd0.own, nd0.own_len, nd0.cache, nd0.routers, nd0.base_reachable_ms,
              nd0.reachable_ms, nd0.retrans_ms, nd0.cur_hop_limit, nd0.link_mtu,
              nd0.dad_transmits, nd0.loopback, nd0.solicitations, nd0.solicit_at,
              nd0.random, nd0.generation, nd0.dests, nd0.enabled, nd0.enabled_at, nd0.rs_delay,
              nd0.last_rs, nd0.ns_unheld, nd0.dest_next)) = ok
          (n1.own, n1.own_len, n1.cache, n1.routers, n1.base_reachable_ms,
           n1.reachable_ms, n1.retrans_ms, n1.cur_hop_limit, n1.link_mtu,
           n1.dad_transmits, n1.loopback, n1.solicitations, n1.solicit_at,
           n1.random, n1.generation, n1.dests, n1.enabled, n1.enabled_at, n1.rs_delay,
           n1.last_rs, n1.ns_unheld, n1.dest_next) ∧
        n1.routers.val = nd0.routers.val.set r.val
          (if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)
            then nd.NO_ROUTER6 else rt) := by
      by_cases hc : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = true
      · obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec nd0.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
        let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack nd0.routers sl2
        have hr_val : r_arr.val = nd0.routers.val.set r.val nd.NO_ROUTER6 := by
          have hb : sl2.val = nd0.routers.val.set r.val nd.NO_ROUTER6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val nd0.routers sl2 (by rw [hb, List.length_set, hlen2]; rfl)).trans hb
        obtain ⟨n_drop, drop_router_post⟩ := drop_router_spec { nd0 with routers := r_arr } rt.address
        have hdrop := drop_router_post.run
        have hdrop_eq := drop_router_post.frame
        let n1 : ArrayNd := { n_drop with generation := core.num.U64.wrapping_add n_drop.generation 1#u64 }
        refine ⟨n1, ?_, by simp only [hc, ↓reduceIte, n1]; rw [hdrop_eq]; exact hr_val⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hsl2, lift]
        change (do
          let n1_ ← nd.Nd.drop_router Mem { nd0 with routers := r_arr } rt.address
          ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
            n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
            n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
            n1_.random, core.num.U64.wrapping_add n1_.generation 1#u64, n1_.dests,
            n1_.enabled, n1_.enabled_at, n1_.rs_delay, n1_.last_rs, n1_.ns_unheld,
            n1_.dest_next)) = _
        rw [hdrop, bind_tc_ok]
      · refine ⟨nd0, by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)], ?_⟩
        simp only [hc, ↓reduceIte]
        have hself : nd0.routers.val.set r.val rt = nd0.routers.val := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases hjr : j = r.val
          · subst hjr; rw [List.getElem_set_self]
            have h := List.getElem?_eq_getElem hj2; rw [hrt_get] at h; exact Option.some.inj h
          · rw [List.getElem_set_ne (Ne.symm hjr)]
        exact hself.symm
    obtain ⟨n1, hn1_exec, hn1_rtr⟩ := hstep1
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    obtain ⟨n', hloop2, hpre2, hpost2⟩ := ih n1 now r1 (by omega) (by omega)
    refine ⟨n', ?_, ?_, ?_⟩
    · rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok, hrt, hel_eq, hn1_exec, uncurry_apply_pair, hr1]
      exact hloop2
    · intro j hj; rw [hpre2 j (by omega), hn1_rtr, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2 rt0 rt' h0 h'
      by_cases hjr : j = r.val
      · subst hjr
        rw [hrt_get, Option.some.injEq] at h0; subst h0
        rw [hpre2 r.val (by omega), hn1_rtr, List.getElem?_set_self (by omega), Option.some.injEq] at h'
        exact h'.symm
      · have h0' : n1.routers.val[j]? = some rt0 := by rw [hn1_rtr, List.getElem?_set_ne (Ne.symm hjr)]; exact h0
        exact hpost2 j (by omega) hj2 rt0 rt' h0' h'

/-- What `timers_loop2_rank_post` gives about `n'`, `es`, `q'`. -/
structure TimersLoop2RankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (n' : ArrayNd) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop2 Mem s.nd s.now 0#usize = ok n'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : n' = { s.nd with routers := n'.routers, dests := n'.dests, generation := n'.generation }
  routers_live : (∀ r ∈ n'.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
  rank_le : coreWakeRank { s with nd := n' } ≤ coreWakeRank s
  rank_lt : ((∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) →
      coreWakeRank { s with nd := n' } < coreWakeRank s)
  routers_eq : (coreWakeRank { s with nd := n' } = coreWakeRank s → n'.routers = s.nd.routers)
  inv : StateInv c { s with nd := n' } q'

/-- Loop rank & strict-decrease postcondition for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ n' es q', TimersLoop2RankPostPost c s q n' es q' := by
  obtain ⟨n', es, q', timers_loop2_post⟩ :=
    timers_loop2_spec 2 inv 0#usize (by decide) rfl
  have hl2 := timers_loop2_post.run
  have hruns := timers_loop2_post.runs
  have hsil := timers_loop2_post.silent
  have hn'_eq := timers_loop2_post.frame
  have hlive := timers_loop2_post.routers_live
  have inv' := timers_loop2_post.inv
  obtain ⟨n_p, hl2_p, -, hpost_p⟩ := timers_loop2_pure 2 s.nd s.now 0#usize (by decide) rfl
  rw [hl2, ok.injEq] at hl2_p; subst hl2_p
  have hlive_mem : ∀ r ∈ n'.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val := by
    intro r hr hnz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
    exact hlive j hj2 (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) hnz
  have hlen2 : s.nd.routers.val.length = 2 := routers_len_2 s.nd
  have hlen2' : n'.routers.val.length = 2 := routers_len_2 n'
  have hpair : ∃ ra rb : nd.Router6, s.nd.routers.val = [ra, rb] := by
    cases h : s.nd.routers.val with
    | nil => simp [h] at hlen2
    | cons a tl =>
      cases tl with
      | nil => simp [h] at hlen2
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen2
        | nil => exact ⟨a, b, rfl⟩
  have hpair' : ∃ ra' rb' : nd.Router6, n'.routers.val = [ra', rb'] := by
    cases h : n'.routers.val with
    | nil => simp [h] at hlen2'
    | cons a tl =>
      cases tl with
      | nil => simp [h] at hlen2'
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen2'
        | nil => exact ⟨a, b, rfl⟩
  obtain ⟨ra, rb, hp⟩ := hpair
  obtain ⟨ra', rb', hp'⟩ := hpair'
  have ha' := hpost_p 0 (Nat.zero_le _) (by decide) ra ra' (by rw [hp]; rfl) (by rw [hp']; rfl)
  have hb' := hpost_p 1 (Nat.zero_le _) (by decide) rb rb' (by rw [hp]; rfl) (by rw [hp']; rfl)
  have hcnt_le : (n'.routers.val.countP fun r => r.address != 0#u128) ≤
      (s.nd.routers.val.countP fun r => r.address != 0#u128) := by
    rw [hp, hp', ha', hb']
    simp only [List.countP_cons, List.countP_nil]
    by_cases h1 : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = true <;>
      by_cases h2 : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = true <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, nd.NO_ROUTER6, bne_self_eq_false] <;>
      (cases ra.address != 0#u128 <;> cases rb.address != 0#u128 <;> decide)
  have hcore_eq : ∀ a b : Nat,
      (n'.routers.val.countP fun r => r.address != 0#u128) = a →
      (s.nd.routers.val.countP fun r => r.address != 0#u128) = b →
      coreWakeRank { s with nd := n' } + 10 * b = coreWakeRank s + 10 * a := by
    intro a b ha hb
    have hcore_n' : coreWakeRank { s with nd := n' } =
        (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
        10 * (n'.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
        (s.nd.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount s + 100 * knownNdCount s := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount
      conv_lhs => rw [hn'_eq]
    rw [hcore_n', ha]; unfold coreWakeRank; rw [hb]; omega
  have hstr_rtr : (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) →
      coreWakeRank { s with nd := n' } < coreWakeRank s := by
    rintro ⟨r, hr, hnz, hle⟩
    have hcnt_lt : (n'.routers.val.countP fun r => r.address != 0#u128) <
        (s.nd.routers.val.countP fun r => r.address != 0#u128) := by
      rw [hp] at hr
      rw [hp, hp', ha', hb']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [List.countP_cons, List.countP_nil]
      rcases hr with rfl | rfl
      · have hca : ((r.address != 0#u128) && decide (r.since.val + r.lifetime_ms.val ≤ s.now.val)) = true := by
          simp [hnz, hle]
        simp only [hca, ↓reduceIte, nd.NO_ROUTER6, bne_self_eq_false, bne_iff_ne.mpr hnz]
        by_cases h2 : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = true <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true, nd.NO_ROUTER6, bne_self_eq_false] <;>
          (cases rb.address != 0#u128 <;> simp [hle])
      · have hcb : ((r.address != 0#u128) && decide (r.since.val + r.lifetime_ms.val ≤ s.now.val)) = true := by
          simp [hnz, hle]
        simp only [hcb, ↓reduceIte, nd.NO_ROUTER6, bne_self_eq_false, bne_iff_ne.mpr hnz]
        by_cases h1 : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, nd.NO_ROUTER6, bne_self_eq_false] <;>
          (cases ra.address != 0#u128 <;> simp [hle])
    have := hcore_eq _ _ rfl rfl; omega
  refine ⟨n', es, q', { run := hl2,
                        runs := hruns,
                        silent := hsil,
                        frame := hn'_eq,
                        routers_live := hlive_mem,
                        rank_le := (by have := hcore_eq _ _ rfl rfl; omega),
                        rank_lt := hstr_rtr,
                        routers_eq := ?_,
                        inv := inv' }⟩
  intro hceq
  have hna : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = false := by
    cases hc : (ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      have := hstr_rtr ⟨ra, by rw [hp]; simp, hc.1, hc.2⟩; omega
  have hnb : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = false := by
    cases hc : (rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      have := hstr_rtr ⟨rb, by rw [hp]; simp, hc.1, hc.2⟩; omega
  rw [hna] at ha'; rw [hnb] at hb'; simp only [Bool.false_eq_true, ↓reduceIte] at ha' hb'
  exact (Std.Array.eq_iff n'.routers s.nd.routers).mpr (by rw [hp', hp, ha', hb'])

/-- Full rank, quiescence, `SolicitAtInv`, and strict-decrease postcondition for `discovery.Link.timers`. -/
structure TimersRankPost (s s' : ArrayLink) : Prop where
  now : s'.now = s.now
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  unheld_since : s'.unheld_since = s.unheld_since
  arp_due : s'.arp_due = s.arp_due
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  due_eq : s'.due.val = pureNextDue s'
  wake_rank_le : wakeRank s' ≤ wakeRank s
  solicit_at_inv : SolicitAtInv s → SolicitAtInv s'
  own_quiescent : ∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.state = .Tentative →
    o.dad.sent.val = 0 ∨ s'.now.val < o.last.val + s'.nd.retrans_ms.val
  cache_quiescent : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
    (s'.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n.failed = false →
    (n.entry.reach = .Reachable → s'.now.val < n.since.val + s'.nd.reachable_ms.val) ∧
    (n.entry.reach = .Delay → s'.now.val < n.since.val + 5000) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
      s'.now.val < n.since.val + s'.nd.retrans_ms.val) ∧
    (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)
  routers_quiescent : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s'.now.val < r.since.val + r.lifetime_ms.val
  rs_quiescent : s'.nd.solicit_at ≠ core.num.U64.MAX → s'.nd.solicitations = 0#u8 →
    s'.nd.solicit_at.val ≤ s'.now.val → s'.now.val < s'.nd.enabled_at.val + 1001
  strict_decrease : s'.owed_up_len.val = 0 →
    (s.due.val < pureNextDue s ∨
      (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧
         o.state = .Tentative ∧ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∨
      (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.failed = false ∧
         ((n.want_ns = .Nothing ∧
           ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
            (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
          (n.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s.nd = ok 0#u128))) ∨
      (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) ∨
      (s.nd.solicit_at ≠ core.num.U64.MAX ∧ s.nd.solicit_at.val ≤ s.now.val ∧
       s.nd.solicitations = 0#u8 ∧ s.nd.enabled_at.val + 1001 ≤ s.now.val)) →
    wakeRank s' < wakeRank s
  same_rank_fields : wakeRank s' = wakeRank s →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
    s'.nd.ns_unheld = s.nd.ns_unheld ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
    s'.nd.last_rs = s.nd.last_rs
  cooldown_future : CooldownFuture s'
  res_cap : ResolutionCapacity s → ResolutionCapacity s'

/-- Full rank, quiescence, `SolicitAtInv`, and strict-decrease postcondition for `discovery.Link.timers`. -/
theorem timers_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    TimersRankPost s s' := by
  obtain ⟨s1, _, q1, timers_loop0_rank_post_post⟩ :=
    timers_loop0_rank_post s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_rank_post_post.run
  have hs1_eq := timers_loop0_rank_post_post.frame
  have hup1 := timers_loop0_rank_post_post.owed_up_len_le
  have hcore1 := timers_loop0_rank_post_post.rank_le
  have hpost0 := timers_loop0_rank_post_post.own_post
  have hstr0 := timers_loop0_rank_post_post.rank_step
  have hown_eq0 := timers_loop0_rank_post_post.rank_eq
  have inv1 := timers_loop0_rank_post_post.inv
  have cap1 := timers_loop0_rank_post_post.capacity
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, _, q2, timers_loop1_rank_post_post⟩ :=
    timers_loop1_rank_post 8 inv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue)
  have hl1 := timers_loop1_rank_post_post.run
  have hs2_eq := timers_loop1_rank_post_post.frame
  have hup2 := timers_loop1_rank_post_post.owed_up_len_le
  have hcore2 := timers_loop1_rank_post_post.rank_le
  have hpost1 := timers_loop1_rank_post_post.post_slots
  have hstr1 := timers_loop1_rank_post_post.strict
  have hrtr_eq1 := timers_loop1_rank_post_post.rank_eq
  have inv2 := timers_loop1_rank_post_post.inv
  have hCool2 := timers_loop1_rank_post_post.cooldown
  have cap2 := timers_loop1_rank_post_post.capacity
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, _, q3, timers_loop2_rank_post_post⟩ :=
    timers_loop2_rank_post inv2
  have hl2 := timers_loop2_rank_post_post.run
  have hn3_eq := timers_loop2_rank_post_post.frame
  have hlive3 := timers_loop2_rank_post_post.routers_live
  have hcore3 := timers_loop2_rank_post_post.rank_le
  have hstr2 := timers_loop2_rank_post_post.rank_lt
  have hrtr_eq2 := timers_loop2_rank_post_post.routers_eq
  have inv3 := timers_loop2_rank_post_post.inv
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
      (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.enabled_at 1001#u64 = ok (decide (n3.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.solicit_at
  let s4_pre : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
  obtain ⟨d4, hd4, -, -⟩ := LinkLayerNdCore.next_due_spec s4_pre (by change n3.own_len.val ≤ 4; exact inv3.own_len_le)
  have hd4_pure : d4.val = pureNextDue s4_pre := next_due_eq_pureNextDue s4_pre (by change n3.own_len.val ≤ 4; exact inv3.own_len_le) hd4
  let s_out : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s_out := by
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    change (do
      let p ← discovery.Link.timers_loop1 Mem s1 s.now 0#usize
      let afterLoop := linkOfFields p
      let n1 ← discovery.Link.timers_loop2 Mem afterLoop.nd s.now 0#usize
      let i32 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let b ← elapsed s.now n1.enabled_at i32
      let i33 ← if ((n1.solicit_at ≤ s.now) && (n1.solicitations = 0#u8)) && b then ok core.num.U64.MAX else ok n1.solicit_at
      let prepared := { afterLoop with nd := { n1 with solicit_at := i33 } }
      let i34 ← discovery.Link.next_due Mem prepared
      ok { prepared with due := i34 }) = ok s_out
    rw [← hs1_now, hl1, Std.bind_ok]; dsimp only [linkOfFields]
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now, h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok, ← hs2_now]
    change (do let i34 ← discovery.Link.next_due Mem s4_pre; ok { s4_pre with due := i34 }) = ok s_out
    rw [hd4, Std.bind_ok]
  rw [ht_exec, ok.injEq] at htm; subst htm
  -- Unchanged fields
  have hnow' : s_out.now = s.now := hs2_now
  have haddr4' : s_out.addresses_len = s.addresses_len := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hnb' : s_out.neighbours = s.neighbours := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hkm' : s_out.keep_ms = s.keep_ms := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hunh' : s_out.unheld_since = s.unheld_since := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have harp' : s_out.arp_due = s.arp_due := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hup_eq' : s_out.owed_up_len.val = s2.owed_up_len.val := rfl
  have hpure_out : pureNextDue s_out = pureNextDue s4_pre := rfl
  -- Core rank across `sol3`
  have hcore4_le : coreWakeRank s_out ≤ coreWakeRank { s2 with nd := n3 } := by
    have h1 : coreWakeRank s_out =
        (if sol3 == core.num.U64.MAX then 0 else 10) +
        10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
        (n3.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount { s2 with nd := n3 } +
        100 * knownNdCount { s2 with nd := n3 } := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
    rw [h1]; unfold coreWakeRank
    dsimp only [sol3]
    by_cases hc : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hc, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
  have hcore_all : coreWakeRank s_out ≤ coreWakeRank s := by omega
  have hunh_live_eq : unheldZeroLive s_out = unheldZeroLive s := by
    unfold unheldZeroLive; rw [haddr4', hunh', hnow', hkm']
  have harp_pure_eq : pureExactArpDue s_out = pureExactArpDue s := by
    unfold pureExactArpDue arpRetryAt; rw [haddr4', hunh', hnow', hkm', hnb']
  have hwake_out : wakeRank s_out = coreWakeRank s_out +
      (if unheldZeroLive s then 4 else 0) +
      (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0) +
      (if s.now.val < U64.max / 2 then 1 else 0) := by
    rw [wakeRank_eq_core, hunh_live_eq, harp_pure_eq, harp', hnow']
    have hd_out : s_out.due.val = pureNextDue s_out := hd4_pure
    rw [hd_out]; simp [Nat.lt_irrefl]
  have hwake_s := wakeRank_eq_core s
  -- Unchanged RS fields up to `n3`
  have hn3_rs : n3.solicit_at = s.nd.solicit_at ∧ n3.solicitations = s.nd.solicitations ∧
      n3.enabled_at = s.nd.enabled_at ∧ n3.rs_delay = s.nd.rs_delay ∧ n3.last_rs = s.nd.last_rs := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hsol_pres : SolicitAtInv s → SolicitAtInv s_out := by
    intro hsol hne
    change sol3 ≠ core.num.U64.MAX at hne
    have hsol3_eq : sol3 = n3.solicit_at := by
      dsimp only [sol3] at hne ⊢
      split_ifs at hne ⊢
      · exact absurd rfl hne
      · rfl
    have hne0 : s.nd.solicit_at ≠ core.num.U64.MAX := by rw [← hn3_rs.1, ← hsol3_eq]; exact hne
    change (n3.solicitations = 0#u8 ∧ sol3.val = activeAt (n3.enabled_at.val + n3.rs_delay.val)) ∨
      (0 < n3.solicitations.val ∧ n3.solicitations.val < 3 ∧
        ∃ l : U64, n3.last_rs = .At l ∧ sol3.val = activeAt (l.val + 4000))
    rw [hsol3_eq, hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2]
    exact hsol hne0
  have hn3_own : n3.own = s1.nd.own ∧ n3.own_len = s.nd.own_len ∧ n3.retrans_ms = s.nd.retrans_ms ∧
      n3.reachable_ms = s.nd.reachable_ms ∧ n3.cache = s2.nd.cache := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hnow', haddr4', hnb', hkm', hunh', harp', by omega, hd4_pure, by omega, hsol_pres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi o ho hst
    change i < n3.own_len.val at hi
    change n3.own.val[i]? = some o at ho
    rw [hn3_own.1] at ho; rw [hn3_own.2.1] at hi
    have h := hpost0 i (Nat.zero_le _) hi o ho hst
    rw [hnow']; change o.dad.sent.val = 0 ∨ s.now.val < o.last.val + n3.retrans_ms.val
    rw [hn3_own.2.2.1]; exact h
  · intro n hn hnz allowed live
    change n ∈ n3.cache.val at hn; rw [hn3_own.2.2.2.2] at hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have allowed2 : s2.owed_up_len.val = 0 ∨ ResolutionCapacity s1 := allowed.imp id cap1
    obtain ⟨p1, p2, p3, p4⟩ := hpost1 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hnz allowed2 live
    rw [hnow']; change (_ → s.now.val < _ + n3.reachable_ms.val) ∧ (_ → s.now.val < _ + 5000) ∧
      (_ → _ → s.now.val < _ + n3.retrans_ms.val) ∧ _
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    rw [hn3_own.2.2.2.1, hn3_own.2.2.1]
    refine ⟨by rw [hs1_now, hs1_rch] at p1; exact p1, by rw [hs1_now] at p2; exact p2,
      by rw [hs1_now, hs1_ret] at p3; exact p3, fun hwn' => ?_⟩
    obtain ⟨asrc, hasrc, hne⟩ := p4 hwn'
    refine ⟨asrc, ?_, hne⟩
    have hown_eq : s_out.nd.own = s1.nd.own ∧ s_out.nd.own_len = s1.nd.own_len := by
      change n3.own = _ ∧ n3.own_len = _; rw [hn3_own.1, hn3_own.2.1, hs1_eq]; exact ⟨rfl, rfl⟩
    unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
    rw [hown_eq.1, hown_eq.2]; exact hasrc
  · intro r hr hnz
    rw [hnow', ← hs2_now]; exact hlive3 r hr hnz
  · intro hne hsol0 hle
    change sol3 ≠ core.num.U64.MAX at hne
    change n3.solicitations = 0#u8 at hsol0
    change sol3.val ≤ s_out.now.val at hle
    rw [hnow'] at hle ⊢
    change s.now.val < n3.enabled_at.val + 1001
    by_contra hge
    have hge' : n3.enabled_at.val + 1001 ≤ s.now.val := by omega
    have hle_b : n3.solicit_at ≤ s.now := by
      dsimp only [sol3] at hne hle
      split_ifs at hne hle with hc
      · exact absurd rfl hne
      · exact hle
    have hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true := by
      simp [hle_b, hsol0, hge']
    dsimp only [sol3] at hne
    simp only [hcond, ↓reduceIte] at hne
    exact hne rfl
  · -- Strict decrease
    intro empty htrig
    have empty2 : s2.owed_up_len.val = 0 := empty
    rcases htrig with hdue_lt | hdad_t | hcache_t | hrtr_t | hrs_t
    · rw [hwake_out, hwake_s]
      have h1 : (if s.due.val < pureNextDue s then 1 else 0) = 1 := ite_eq_left hdue_lt
      omega
    · obtain ⟨i, hi, o, ho, hst, hs1v, hle⟩ := hdad_t
      have := hstr0 ⟨i, Nat.zero_le _, hi, o, ho, hst, hs1v, hle⟩
      omega
    · obtain ⟨n, hn, hnz, live, hcond⟩ := hcache_t
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hn1 : s1.nd.cache.val[j]? = some (s.nd.cache.val[j]'hj) := by
        rw [hs1_eq]; exact List.getElem?_eq_getElem hj
      by_cases hcore1_lt : coreWakeRank s1 < coreWakeRank s
      · omega
      · have heq_own : s1.nd.own = s.nd.own := hown_eq0 (by omega)
        have hasrc_eq : nd.Nd.assigned_source Mem s1.nd = nd.Nd.assigned_source Mem s.nd := by
          unfold nd.Nd.assigned_source nd.Nd.owned
          have hlen_eq : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
          rw [heq_own, hlen_eq]
        have hcond1 : ((s.nd.cache.val[j]'hj).want_ns = .Nothing ∧
            (((s.nd.cache.val[j]'hj).entry.reach = .Reachable ∧ (s.nd.cache.val[j]'hj).since.val + s1.nd.reachable_ms.val ≤ s1.now.val) ∨
             ((s.nd.cache.val[j]'hj).entry.reach = .Delay ∧ (s.nd.cache.val[j]'hj).since.val + 5000 ≤ s1.now.val) ∨
             (((s.nd.cache.val[j]'hj).entry.reach = .Incomplete ∨ (s.nd.cache.val[j]'hj).entry.reach = .Probe) ∧
               (s.nd.cache.val[j]'hj).since.val + s1.nd.retrans_ms.val ≤ s1.now.val))) ∨
            ((s.nd.cache.val[j]'hj).want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s1.nd = ok 0#u128) := by
          have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
          have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
          rw [hs1_now, hs1_rch, hs1_ret, hasrc_eq]; exact hcond
        have := hstr1 empty2 ⟨j, Nat.zero_le _, hj8, _, hn1, hnz, live, hcond1⟩
        omega
    · obtain ⟨r, hr, hnz, hle⟩ := hrtr_t
      by_cases hcore12_lt : coreWakeRank s2 < coreWakeRank s
      · omega
      · have hrtr2 : s2.nd.routers = s.nd.routers := by
          have h1 : s2 = s1 := hrtr_eq1 (by omega)
          rw [h1, hs1_eq]
        have := hstr2 ⟨r, by rw [hrtr2]; exact hr, hnz, by rw [hs2_now]; exact hle⟩
        omega
    · obtain ⟨hne, hle, hsol0, hge⟩ := hrs_t
      have hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true := by
        rw [hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1]
        have hle_b : s.nd.solicit_at ≤ s.now := hle
        simp [hle_b, hsol0, hge]
      have hcore4_lt : coreWakeRank s_out < coreWakeRank { s2 with nd := n3 } := by
        have h1 : coreWakeRank s_out =
            (if sol3 == core.num.U64.MAX then 0 else 10) +
            10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
            (n3.cache.val.map cacheSlotWeight).sum +
            40 * unresolvedNoCacheCount { s2 with nd := n3 } +
            100 * knownNdCount { s2 with nd := n3 } := by
          unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
        rw [h1]; unfold coreWakeRank
        have hsol3_max : sol3 = core.num.U64.MAX := by dsimp only [sol3]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hbn : (n3.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne (hn3_rs.1 ▸ hne)
        rw [hsol3_max, hbn]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
      omega
  · -- Field preservation when `wakeRank s_out = wakeRank s`
    intro hwk_eq
    have hcore_eq : coreWakeRank s_out = coreWakeRank s := by
      rw [hwake_out, hwake_s] at hwk_eq; omega
    have hown1 : s1.nd.own = s.nd.own := hown_eq0 (by omega)
    have hs2_s1 : s2 = s1 := hrtr_eq1 (by omega)
    have hsol3_eq : sol3 = n3.solicit_at := by
      dsimp only [sol3]
      by_cases hc : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
      · simp only [hc, ↓reduceIte]
        by_cases hm : n3.solicit_at = core.num.U64.MAX
        · exact hm.symm
        · exfalso
          have h1 : coreWakeRank s_out =
              (if sol3 == core.num.U64.MAX then 0 else 10) +
              10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
              (n3.cache.val.map cacheSlotWeight).sum +
              40 * unresolvedNoCacheCount { s2 with nd := n3 } +
              100 * knownNdCount { s2 with nd := n3 } := by
            unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
          have hsol3_m : sol3 = core.num.U64.MAX := by dsimp only [sol3]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          have hbn : (n3.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne hm
          rw [hsol3_m] at h1
          have hlt4 : coreWakeRank s_out < coreWakeRank { s2 with nd := n3 } := by
            rw [h1]; unfold coreWakeRank; rw [hbn]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
          omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hcache_s2 : s2.nd.cache = s.nd.cache ∧ s2.nd.ns_unheld = s.nd.ns_unheld ∧ s2.nd.routers = s.nd.routers := by
      rw [hs2_s1, hs1_eq]; exact ⟨rfl, rfl, rfl⟩
    have hrtr3 : n3.routers = s.nd.routers := (hrtr_eq2 (by omega)).trans hcache_s2.2.2
    refine ⟨by change n3.own = _; rw [hn3_own.1, hown1],
      hn3_own.2.1,
      by change n3.cache = _; rw [hn3_own.2.2.2.2, hcache_s2.1],
      by change n3.routers = _; exact hrtr3,
      by change n3.ns_unheld = _; rw [hn3_eq, hcache_s2.2.1],
      hn3_own.2.2.1, hn3_own.2.2.2.1,
      by change sol3 = _; rw [hsol3_eq, hn3_rs.1],
      hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2⟩

  · intro row member nonzero failed half
    change row ∈ n3.cache.val at member
    rw [hn3_own.2.2.2.2] at member
    obtain ⟨slot, bound, atSlot⟩ := List.getElem_of_mem member
    have below : slot < 8 := by rw [cache_len_8] at bound; exact bound
    rw [hnow', ← hs1_now] at half ⊢
    exact hCool2 slot (by simp) below row (by rw [List.getElem?_eq_getElem bound, atSlot]) nonzero failed half

  · intro cap
    exact (cap2 (cap1 cap)).frame rfl hn3_own.2.2.2.2 (by rw [hup_eq'])

/-- The timer pass leaves a slot reserved for each incomplete resolution. -/
theorem timers_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (run : discovery.Link.timers Mem s s.now = ok s') (cap : ResolutionCapacity s) :
    ResolutionCapacity s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, preserves⟩ :=
    timers_rank_post inv hdue run
  exact preserves cap

/-- `discovery.Link.timers` never increases `wakeRank`. -/
theorem timers_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (timers_rank_post inv hdue htm).wake_rank_le

/-! ## Section 3: `midRank`, `expire_anycast_owed`, `resolve6_now`, and `prune_owed_rank_le` -/

def isResolvedReach : nd.Reach → Bool
  | .Incomplete => false
  | _ => true

theorem isResolvedReach_iff (r : nd.Reach) : isResolvedReach r = true ↔ r ≠ .Incomplete := by
  cases r <;> simp [isResolvedReach]

def isGoodKnown (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with
    | .Resolve => false
    | .Known => (out.destination == nd.ALL_NODES) ||
        (cache.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach)

def isBadKnownNoCache (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with
    | .Resolve => false
    | .Known => (out.destination != nd.ALL_NODES) &&
        !(cache.any (liveCacheMatches out.destination))

abbrev isUnresNoCache := resolveWithoutLive

private def isKnownOwed : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with | .Known => true | .Resolve => false

def owedMidWeight (cache : List nd.Neighbour6) (x : Owed) : Nat :=
  (if isUnresNoCache cache x then 40 else 0) +
  (if isGoodKnown cache x then 100 else 0) +
  (if isBadKnownNoCache cache x then 40 else 0)

def goodKnownCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (isGoodKnown s.nd.cache.val)

def badKnownNoCacheCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (isBadKnownNoCache s.nd.cache.val)

def midRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  40 * unresolvedNoCacheCount s +
  100 * goodKnownCount s +
  40 * badKnownNoCacheCount s

theorem sum_owedMidWeight_eq (cache : List nd.Neighbour6) (l : List Owed) :
    (l.map (owedMidWeight cache)).sum =
      40 * l.countP (isUnresNoCache cache) +
      100 * l.countP (isGoodKnown cache) +
      40 * l.countP (isBadKnownNoCache cache) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, owedMidWeight]
    cases isUnresNoCache cache x <;> cases isGoodKnown cache x <;> cases isBadKnownNoCache cache x <;>
      simp <;> omega

theorem unresolvedNoCacheCount_eq_countP (s : ArrayLink) :
    unresolvedNoCacheCount s =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (isUnresNoCache s.nd.cache.val) := by
  unfold unresolvedNoCacheCount
  apply List.countP_congr
  intro x _; cases x with
  | Arp _ => rfl
  | Nd out => cases out.target_link <;> rfl

private theorem knownNdCount_eq_countP (s : ArrayLink) :
    knownNdCount s =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP isKnownOwed := by
  unfold knownNdCount
  apply List.countP_congr
  intro x _; cases x with
  | Arp _ => rfl
  | Nd out => cases out.target_link <;> rfl

theorem midRank_le_coreWakeRank (s : ArrayLink) : midRank s ≤ coreWakeRank s := by
  have hpart : ∀ l : List Owed,
      100 * l.countP (isGoodKnown s.nd.cache.val) + 40 * l.countP (isBadKnownNoCache s.nd.cache.val) ≤
      100 * l.countP isKnownOwed := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      cases x with
      | Arp _ => simp [isGoodKnown, isBadKnownNoCache, isKnownOwed]; exact ih
      | Nd out =>
        cases htl : out.target_link with
        | Resolve => simp [isGoodKnown, isBadKnownNoCache, isKnownOwed, htl]; exact ih
        | Known =>
          simp only [isGoodKnown, isBadKnownNoCache, isKnownOwed, htl, ↓reduceIte]
          by_cases hall : out.destination = nd.ALL_NODES
          · simp [hall]; omega
          · have hne_b : (out.destination == nd.ALL_NODES) = false := beq_false_of_ne hall
            have hne_b2 : (out.destination != nd.ALL_NODES) = true := bne_iff_ne.mpr hall
            simp only [hne_b, Bool.false_or, hne_b2, Bool.true_and]
            by_cases hany : (s.nd.cache.val.any (liveCacheMatches out.destination)) = true
            · simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases (s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) <;>
                simp <;> omega
            · have hany_f : (s.nd.cache.val.any (liveCacheMatches out.destination)) = false :=
                Bool.eq_false_iff.mpr hany
              have hgood_f : (s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach) = false := by
                cases h : s.nd.cache.val.any fun n => liveCacheMatches out.destination n && isResolvedReach n.entry.reach
                · rfl
                · exfalso; apply hany
                  rw [List.any_eq_true] at h ⊢
                  obtain ⟨nb, hnb, hp⟩ := h
                  simp only [Bool.and_eq_true] at hp
                  exact ⟨nb, hnb, by simp [hp.1]⟩
              simp only [hany_f, hgood_f, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              omega
  unfold midRank coreWakeRank goodKnownCount badKnownNoCacheCount
  rw [knownNdCount_eq_countP]
  have := hpart (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  omega

theorem midRank_eq_coreWakeRank_of_clean (s : ArrayLink)
    (hclean : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Known → out.destination ≠ nd.ALL_NODES →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.failed = false ∧
        n.address = out.destination ∧ n.entry.reach ≠ .Incomplete) :
    midRank s = coreWakeRank s := by
  have hgood : goodKnownCount s = knownNdCount s := by
    unfold goodKnownCount; rw [knownNdCount_eq_countP]
    apply List.countP_congr
    intro x hx
    cases x with
    | Arp _ => rfl
    | Nd out =>
      cases htl : out.target_link with
      | Resolve => simp [isGoodKnown, isKnownOwed, htl]
      | Known =>
        simp only [isGoodKnown, isKnownOwed, htl, iff_true, Bool.or_eq_true, beq_iff_eq]
        by_cases hall : out.destination = nd.ALL_NODES
        · exact Or.inl hall
        · right
          obtain ⟨n, hn, hnz, hlive, hna, hrc⟩ := hclean out hx htl hall
          rw [List.any_eq_true]
          refine ⟨n, hn, ?_⟩
          simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true',
            hlive, isResolvedReach_iff]
          exact ⟨⟨⟨hnz, trivial⟩, hna⟩, hrc⟩
  have hbad : badKnownNoCacheCount s = 0 := by
    unfold badKnownNoCacheCount
    rw [List.countP_eq_zero]
    intro x hx
    cases x with
    | Arp _ => simp [isBadKnownNoCache]
    | Nd out =>
      cases htl : out.target_link with
      | Resolve => simp [isBadKnownNoCache, htl]
      | Known =>
        simp only [isBadKnownNoCache, htl, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, not_and, not_not]
        intro hne
        obtain ⟨n, hn, hnz, hlive, hna, -⟩ := hclean out hx htl hne
        rw [List.any_eq_true]
        refine ⟨n, hn, ?_⟩
        simp only [liveCacheMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true', hlive]
        exact ⟨⟨hnz, trivial⟩, hna⟩
  unfold midRank coreWakeRank
  rw [hgood, hbad]; omega

private theorem expire_anycast_owed_loop_rank :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      ∃ s',
        discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len,
           s'.ipv4_broadcasts,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s ∧
        knownNdCount s' ≤ knownNdCount s := by
  intro m; induction m with
  | zero =>
    intro s k hst hlen hk hm
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _, le_refl _⟩
    rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]
  | succ m ih =>
    intro s k hst hlen hk hm
    by_cases hlt : k < s.owed_len
    · have hk_lt : k.val < s.owed_len.val := hlt
      have hk8 : k.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hst hk8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
        obtain ⟨s', hloop, hs'_eq, hst', hlen', hunr', hkn'⟩ :=
          ih s k1 hst hlen (by omega) (by omega)
        refine ⟨s', ?_, hs'_eq, hst', hlen', hunr', hkn'⟩
        rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
          rwa [this] at hr
        have hexp_comp : ∃ expired : Bool,
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i) = ok expired := by
          cases out.anycast_at with
          | Never => exact ⟨false, rfl⟩
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            exact ⟨decide (t.val + 1001 ≤ s.now.val), by simp only [h1001, Std.bind_ok, hel]⟩
        obtain ⟨expired, hexp_exec⟩ := hexp_comp
        by_cases hexp_t : expired = true
        · obtain ⟨_, s1, pop_owed_post⟩ :=
            pop_owed_spec s k hst hlen hk_lt
          have hpop := pop_owed_post.run
          have hs1_st := pop_owed_post.owed_start_lt
          have hs1_len := pop_owed_post.owed_len_dec
          have hs1_eq := pop_owed_post.frame
          have hpop_split := pop_owed_post.split
          have hpop_ring := pop_owed_post.ring
          have hs1_now : s1.now = s.now := by rw [hs1_eq]
          have hs1_nd : s1.nd = s.nd := by rw [hs1_eq]
          have hunr1 : unresolvedNoCacheCount s1 ≤ unresolvedNoCacheCount s := by
            unfold unresolvedNoCacheCount
            rw [hs1_nd, hpop_ring, List.countP_append]
            conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
            omega
          have hkn1 : knownNdCount s1 ≤ knownNdCount s := by
            unfold knownNdCount
            rw [hpop_ring, List.countP_append]
            conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
            omega
          obtain ⟨s', hloop, hs'_eq, hst', hlen', hunr', hkn'⟩ :=
            ih s1 k hs1_st (by omega) (by omega) (by omega)
          refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], hst', by omega, by omega, by omega⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1 ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1) =
              discovery.Link.expire_anycast_owed_loop Mem s1 s.now 8#usize k := by
            rw [hexp_exec, Std.bind_ok, ite_eq_left hexp_t, hpop, Std.bind_ok]; rfl
          exact hstep_b.trans (by rw [← hs1_now]; exact hloop)
        · have hexp_f : expired = false := by cases expired <;> simp at hexp_t ⊢
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          obtain ⟨s', hloop, hs'_eq, hst', hlen', hunr', hkn'⟩ :=
            ih s k1 hst hlen (by omega) (by omega)
          refine ⟨s', ?_, hs'_eq, hst', hlen', hunr', hkn'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1_ ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1_) =
              discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1 := by
            rw [hexp_exec, Std.bind_ok, hexp_f]; simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
          exact hstep_b.trans hloop
    · have hge : ¬ (k < s.owed_len) := hlt
      refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _, le_refl _⟩
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

theorem expire_anycast_owed_rank_post (s : ArrayLink) (hst : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8) {s' : ArrayLink}
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
    coreWakeRank s' ≤ coreWakeRank s ∧
    wakeRank s' ≤ wakeRank s := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s_out, hloop, hs'_eq, -, -, hunr', hkn'⟩ :=
    expire_anycast_owed_loop_rank s.owed_len.val s 0#usize hst hlen (Nat.zero_le _) (by simp)
  have h_exec : discovery.Link.expire_anycast_owed Mem s s.now = ok s_out := by
    unfold discovery.Link.expire_anycast_owed
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop, uncurry_apply_pair]
  rw [h_exec, ok.injEq] at hexp; subst hexp
  have hcore_le : coreWakeRank s_out ≤ coreWakeRank s := by
    have hnd : s_out.nd = s.nd := by rw [hs'_eq]
    unfold coreWakeRank
    rw [hnd]; omega
  have hwake_le : wakeRank s_out ≤ wakeRank s := by
    have h1 := wakeRank_eq_core s_out
    have h2 := wakeRank_eq_core s
    have hnd : s_out.nd = s.nd := by rw [hs'_eq]
    have hdue : s_out.due = s.due := by rw [hs'_eq]
    have hnow : s_out.now = s.now := by rw [hs'_eq]
    have hunh : unheldZeroLive s_out = unheldZeroLive s := by unfold unheldZeroLive; rw [hs'_eq]
    have hpnd : pureNextDue s_out = pureNextDue s := by unfold pureNextDue; rw [hnd]
    have hpa : pureExactArpDue s_out = pureExactArpDue s := by unfold pureExactArpDue arpRetryAt; rw [hs'_eq]
    have harp : s_out.arp_due = s.arp_due := by rw [hs'_eq]
    rw [h1, h2, hunh, hdue, hpnd, harp, hpa, hnow]; omega
  exact ⟨hs'_eq, hcore_le, hwake_le⟩

theorem sum_map_le_of_forall {l : List Owed} {f g : Owed → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := hle b List.mem_cons_self
    have hys := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
    omega

end LinkLayerWakeProgress
