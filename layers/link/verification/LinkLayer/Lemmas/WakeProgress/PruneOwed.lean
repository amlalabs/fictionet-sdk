import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.MidRank
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Lemmas.Progress.NdBuild

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `prune_owed_rank_post`, `prune_owed_preserves_resolution_capacity`, `prune_owed_rank_le`, `prepare_preserves_resolution_capacity`, `call_preserves_resolution_capacity`, `pull_preserves_resolution_capacity`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

/-- Full rank, field-preservation, and quiescence postcondition for `discovery.Link.prune_owed`. -/
structure PruneOwedRankPost (s s' : ArrayLink) : Prop where
  now : s'.now = s.now
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  unheld_since : s'.unheld_since = s.unheld_since
  arp_due : s'.arp_due = s.arp_due
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  wake_rank_le : wakeRank s' ≤ wakeRank s
  solicit_at_inv : SolicitAtInv s → SolicitAtInv s'
  same_rank_fields : wakeRank s' = wakeRank s →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
    s'.nd.ns_unheld = s.nd.ns_unheld ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
    s'.nd.last_rs = s.nd.last_rs ∧
    (s.now.val < s.due.val → s'.due = s.due)
  before_due_fields : s.now.val < s.due.val →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.routers = s.nd.routers ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧ s'.nd.last_rs = s.nd.last_rs ∧
    (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
      nb ∈ s.nd.cache.val ∨
      (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
        ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
    (∀ l, whenReady l s.nd.retrans_ms.val ≤
      whenReady l s'.nd.retrans_ms.val)
  at_due_quiescent : s.due.val ≤ s.now.val →
    (∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val = 0 ∨ s'.now.val < o.last.val + s'.nd.retrans_ms.val) ∧
    (∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
      (s'.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n.failed = false →
      (n.entry.reach = .Reachable → s'.now.val < n.since.val + s'.nd.reachable_ms.val) ∧
      (n.entry.reach = .Delay → s'.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s'.now.val < n.since.val + s'.nd.retrans_ms.val) ∧
      (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
    (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s'.now.val < r.since.val + r.lifetime_ms.val) ∧
    (s'.nd.solicit_at ≠ core.num.U64.MAX → s'.nd.solicitations = 0#u8 →
      s'.nd.solicit_at.val ≤ s'.now.val → s'.now.val < s'.nd.enabled_at.val + 1001)
  cooldown_future : CooldownFuture s'
  res_cap : ResolutionCapacity s → ResolutionCapacity s'

/-- Full rank, field-preservation, and quiescence postcondition for `discovery.Link.prune_owed`. -/
theorem prune_owed_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    PruneOwedRankPost s s' := by
  -- Stage 0: optional `timers`
  have hst0 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧
      s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
      s1.keep_ms = s.keep_ms ∧ s1.unheld_since = s.unheld_since ∧ s1.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s1.owed_up_len.val ∧
      wakeRank s1 ≤ wakeRank s ∧
      (SolicitAtInv s → SolicitAtInv s1) ∧
      (s.now.val < s.due.val → s1 = s) ∧
      (wakeRank s1 = wakeRank s →
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.cache = s.nd.cache ∧ s1.nd.routers = s.nd.routers ∧
        s1.nd.ns_unheld = s.nd.ns_unheld ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
        s1.nd.enabled_at = s.nd.enabled_at ∧ s1.nd.rs_delay = s.nd.rs_delay ∧
        s1.nd.last_rs = s.nd.last_rs) ∧
      (s.due.val ≤ s.now.val →
        (∀ i < s1.nd.own_len.val, ∀ o, s1.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s1.now.val < o.last.val + s1.nd.retrans_ms.val) ∧
        (∀ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 →
        (s1.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n.failed = false →
          (n.entry.reach = .Reachable → s1.now.val < n.since.val + s1.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s1.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s1.now.val < n.since.val + s1.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s1.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s1.nd.solicit_at ≠ core.num.U64.MAX → s1.nd.solicitations = 0#u8 →
          s1.nd.solicit_at.val ≤ s1.now.val → s1.now.val < s1.nd.enabled_at.val + 1001)) ∧
      StateInv c s1 q1 ∧ CooldownFuture s1 ∧ (ResolutionCapacity s → ResolutionCapacity s1) := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, _, q1, timers_spec_post⟩ := timers_spec inv hdue
      have htm := timers_spec_post.run
      have hinv1 := timers_spec_post.inv
      have timers_rank_res :=
        timers_rank_post inv hdue htm
      have hnow1 := timers_rank_res.now
      have ha1 := timers_rank_res.addresses_len
      have hnb1 := timers_rank_res.neighbours
      have hkm1 := timers_rank_res.keep_ms
      have huh1 := timers_rank_res.unheld_since
      have had1 := timers_rank_res.arp_due
      have hup1 := timers_rank_res.owed_up_len_le
      have hrk1 := timers_rank_res.wake_rank_le
      have hsol1 := timers_rank_res.solicit_at_inv
      have qo1 := timers_rank_res.own_quiescent
      have qc1 := timers_rank_res.cache_quiescent
      have qr1 := timers_rank_res.routers_quiescent
      have qrs1 := timers_rank_res.rs_quiescent
      have heq1 := timers_rank_res.same_rank_fields
      have hc1 := timers_rank_res.cooldown_future
      have cap1 := timers_rank_res.res_cap
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htm, hnow1, ha1, hnb1, hkm1, huh1, had1, hup1,
        hrk1, hsol1, fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega, heq1, fun _ => ⟨qo1, qc1, qr1, qrs1⟩, hinv1, hc1, cap1⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, le_refl _,
        id, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun hle => by exfalso; exact hdue hle, inv,
        cooldownFuture_of_due_future inv (Nat.lt_of_not_ge hdue), id⟩
  obtain ⟨s1, q1, hs1_exec, hnow1, ha1, hnb1, hkm1, huh1, had1, hup1, hrk1, hsol1, hs1_lt, hs1_eq_wk, hs1_quiet, hinv1, hc1, cap1⟩ := hst0
  -- Stage 1: `expire_anycast_owed`
  obtain ⟨s2, _, q2, expire_anycast_owed_spec_post⟩ := expire_anycast_owed_spec hinv1
  have hexp := expire_anycast_owed_spec_post.run
  have hs2_eq_s := expire_anycast_owed_spec_post.frame
  have hinv2 := expire_anycast_owed_spec_post.inv
  obtain ⟨hs2_eq, hcore2_le, hwake2_le⟩ := expire_anycast_owed_rank_post s1 hinv1.owed_start_lt hinv1.owed_len_le hexp
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have hs2_nd : s2.nd = s1.nd := by rw [hs2_eq]
  have hs2_due : s2.due = s1.due := by rw [hs2_eq]
  -- Stage 2: `prune_owed_loop0`
  obtain ⟨s3, q3, prune_owed_loop0_midRank_res⟩ :=
    prune_owed_loop0_midRank_post s2.owed_len.val hinv2 0#usize (Nat.zero_le _) (by simp)
  have hloop0 := prune_owed_loop0_midRank_res.run
  have hmr3 := prune_owed_loop0_midRank_res.rank
  have hnow3 := prune_owed_loop0_midRank_res.now_eq
  have how3 := prune_owed_loop0_midRank_res.owed_eq
  have host3 := prune_owed_loop0_midRank_res.owed_start_eq
  have holen3 := prune_owed_loop0_midRank_res.owed_len_eq
  have hup3 := prune_owed_loop0_midRank_res.owed_up_len_eq
  have ha3 := prune_owed_loop0_midRank_res.addresses_len_eq
  have hnb3 := prune_owed_loop0_midRank_res.neighbours_eq
  have huh3 := prune_owed_loop0_midRank_res.unheld_since_eq
  have hkm3 := prune_owed_loop0_midRank_res.keep_ms_eq
  have had3 := prune_owed_loop0_midRank_res.arp_due_eq
  have hown3 := prune_owed_loop0_midRank_res.nd_own_eq
  have hownl3 := prune_owed_loop0_midRank_res.own_len_eq
  have hrtr3 := prune_owed_loop0_midRank_res.routers_eq
  have hsa3 := prune_owed_loop0_midRank_res.solicit_at_eq
  have hsols3 := prune_owed_loop0_midRank_res.solicitations_eq
  have hea3 := prune_owed_loop0_midRank_res.enabled_at_eq
  have hrsd3 := prune_owed_loop0_midRank_res.rs_delay_eq
  have hlrs3 := prune_owed_loop0_midRank_res.last_rs_eq
  have hret3 := prune_owed_loop0_midRank_res.retrans_ms_eq
  have hrch3 := prune_owed_loop0_midRank_res.reachable_ms_eq
  have hdue3 := prune_owed_loop0_midRank_res.due_le
  have hcm3 := prune_owed_loop0_midRank_res.cache_members
  have hnsm3 := prune_owed_loop0_midRank_res.retrans_mono
  have hinv3 := prune_owed_loop0_midRank_res.inv
  have cap3 := prune_owed_loop0_midRank_res.capacity
  -- Stage 3: `prune_owed_loop1`
  have hnores3 : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
      out.target_link = .Resolve →
      ∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.address = out.destination →
        n.failed = true ∨ n.entry.reach = .Incomplete := by
    intro out hout htl n hn hnz hna
    right
    by_contra hne
    have hkn := resolved_not_resolve_of_stateInv hinv3 hout hn hnz hna hne
    rw [htl] at hkn; cases hkn
  obtain ⟨s4, hloop1, hs4_eq, hmid4_le⟩ :=
    prune_owed_loop1_midRank_post (2 * s3.owed_len.val) s3 0#usize hinv3.owed_start_lt hinv3.owed_len_le
      (Nat.zero_le _) (by simp) hnores3 hinv3.cache_nodup
  -- Match `s4` with `s'` via `discovery.Link.prune_owed`
  have hlen8 : s2.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  have hpr_exec : discovery.Link.prune_owed Mem s s.now = ok s4 := by
    unfold discovery.Link.prune_owed
    rw [hs1_exec, Std.bind_ok, ← hnow1, hexp, Std.bind_ok, ← hs2_now]
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
    rw [hloop0, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [hloop1, Std.bind_ok]
    congr 1
    exact hs4_eq.symm
  rw [hpr_exec, ok.injEq] at hpr; subst hpr
  -- Get post-prune cleanliness (`coreWakeRank s4 = midRank s4`) from `prune_owed_spec`
  obtain ⟨s4', _, q4', prune_owed_spec_post⟩ := prune_owed_spec inv
  have hpr_sp := prune_owed_spec_post.run
  have hknown4 := prune_owed_spec_post.known
  have hinv4 := prune_owed_spec_post.inv
  rw [hpr_exec, ok.injEq] at hpr_sp; subst hpr_sp
  have hcore4_eq_mid4 : midRank s4 = coreWakeRank s4 := by
    apply midRank_eq_coreWakeRank_of_clean
    intro out hout hkn hne_all
    obtain ⟨_, lv, -, -, hlive⟩ := hinv4.owed_nd_rel
    have hout_nd : out ∈ owedNds (ringElems s4.owed.val s4.owed_start.val s4.owed_len.val 8) :=
      List.mem_filterMap.mpr ⟨Owed.Nd out, hout, rfl⟩
    obtain ⟨sol, -, hrel⟩ := list_forall2_mem_left hlive hout_nd
    have hsrc := ndNaRel_non_allNodes_src hrel hne_all
    have hnm : _root_.Link.Nd.isMulticast (ip6Of out.destination) = false := by
      rw [hsrc.2]; exact hrel.src_nonmcast
    obtain ⟨en, hq_en, hrc_ne, -⟩ := hknown4 out hout hkn hnm
    rw [hinv4.cache_eq] at hq_en
    cases hfd : s4.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of out.destination)) with
    | none => rw [hfd] at hq_en; simp at hq_en
    | some nb =>
      rw [hfd] at hq_en
      have hlive_c : nb.failed = false := by
        cases hfl : nb.failed
        · rfl
        · simp [hfl] at hq_en
      simp only [Option.bind_some, hlive_c, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hq_en
      have hp := List.find?_some hfd
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      refine ⟨nb, List.mem_of_find?_eq_some hfd, hp.1, hlive_c, ip6Of_inj hp.2, ?_⟩
      intro hinc; rw [← hq_en, readEntry, hinc] at hrc_ne; exact hrc_ne rfl
  -- Compare `wakeRank s4` with `wakeRank s2`
  have hs4_now : s4.now = s2.now := by rw [hs4_eq, hnow3]
  have hs4_nd3 : s4.nd = s3.nd := by rw [hs4_eq]
  have hs4_arp_fields : s4.addresses_len = s2.addresses_len ∧ s4.neighbours = s2.neighbours ∧
      s4.keep_ms = s2.keep_ms ∧ s4.unheld_since = s2.unheld_since ∧ s4.arp_due = s2.arp_due := by
    rw [hs4_eq]; exact ⟨ha3, hnb3, hkm3, huh3, had3⟩
  have hunh_42 : unheldZeroLive s4 = unheldZeroLive s2 := by
    unfold unheldZeroLive; rw [hs4_arp_fields.1, hs4_arp_fields.2.2.2.1, hs4_now, hs4_arp_fields.2.2.1]
  have hpa_42 : pureExactArpDue s4 = pureExactArpDue s2 := by
    unfold pureExactArpDue arpRetryAt; rw [hs4_arp_fields.1, hs4_arp_fields.2.1, hs4_arp_fields.2.2.1, hs4_arp_fields.2.2.2.1, hs4_now]
  have hwk4 := wakeRank_eq_core s4
  have hwk2 := wakeRank_eq_core s2
  have hmid2_le := midRank_le_coreWakeRank s2
  have hwk4_le2 : wakeRank s4 ≤ wakeRank s2 ∧ (s3 = s2 ∨ wakeRank s4 < wakeRank s2) := by
    rcases hmr3 with hs3_s2 | hdrop3
    · have hs4_nd2 : s4.nd = s2.nd := by rw [hs4_eq, hs3_s2]
      have hs4_due2 : s4.due = s2.due := by rw [hs4_eq, hs3_s2]
      have hpnd42 : pureNextDue s4 = pureNextDue s2 := by unfold pureNextDue; rw [hs4_nd2]
      have hcore4_le2 : coreWakeRank s4 ≤ coreWakeRank s2 := by rw [← hcore4_eq_mid4]; rw [hs3_s2] at hmid4_le; omega
      rw [hwk4, hwk2, hunh_42, hs4_due2, hpnd42, hs4_arp_fields.2.2.2.2, hpa_42, hs4_now]
      exact ⟨by omega, Or.inl hs3_s2⟩
    · have hcore4_lt2 : coreWakeRank s4 + 24 ≤ coreWakeRank s2 := by rw [← hcore4_eq_mid4]; omega
      rw [hwk4, hwk2, hunh_42, hs4_arp_fields.2.2.2.2, hpa_42, hs4_now]
      have hlag : (if s4.due.val < pureNextDue s4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      exact ⟨by omega, Or.inr (by omega)⟩
  have hsol_all : SolicitAtInv s → SolicitAtInv s4 := by
    intro hsol hne
    have hsol2 : SolicitAtInv s2 := by
      have hs := hsol1 hsol
      intro h; have h1 := hs (by rw [← hs2_nd]; exact h); rw [hs2_nd]; exact h1
    have hrs4 : s4.nd.solicit_at = s2.nd.solicit_at ∧ s4.nd.solicitations = s2.nd.solicitations ∧
        s4.nd.enabled_at = s2.nd.enabled_at ∧ s4.nd.rs_delay = s2.nd.rs_delay ∧ s4.nd.last_rs = s2.nd.last_rs := by
      rw [hs4_nd3]; exact ⟨hsa3, hsols3, hea3, hrsd3, hlrs3⟩
    rw [hrs4.1, hrs4.2.1, hrs4.2.2.1, hrs4.2.2.2.1, hrs4.2.2.2.2]
    exact hsol2 (hrs4.1 ▸ hne)
  have hu4_eq : s4.owed_up_len = s1.owed_up_len := by
    have hu4 : s4.owed_up_len = s3.owed_up_len := by rw [hs4_eq]
    have hu2 : s2.owed_up_len = s1.owed_up_len := by rw [hs2_eq]
    rw [hu4, hup3, hu2]
  refine
      { now := hs4_now.trans (hs2_now.trans hnow1),
        addresses_len := hs4_arp_fields.1.trans (by rw [hs2_eq]; exact ha1),
        neighbours := hs4_arp_fields.2.1.trans (by rw [hs2_eq]; exact hnb1),
        keep_ms := hs4_arp_fields.2.2.1.trans (by rw [hs2_eq]; exact hkm1),
        unheld_since := hs4_arp_fields.2.2.2.1.trans (by rw [hs2_eq]; exact huh1),
        arp_due := hs4_arp_fields.2.2.2.2.trans (by rw [hs2_eq]; exact had1),
        owed_up_len_le := by rw [hu4_eq]; exact hup1,
        wake_rank_le := Nat.le_trans hwk4_le2.1 (Nat.le_trans hwake2_le hrk1),
        solicit_at_inv := hsol_all,
        same_rank_fields := ?_,
        before_due_fields := ?_,
        at_due_quiescent := ?_,
        cooldown_future := ?_,
        res_cap := ?_ }
  · -- Field preservation when `wakeRank s4 = wakeRank s`
    intro hwk_eq
    rcases hwk4_le2.2 with hs3_s2 | hlt42
    · have hs4_nd1 : s4.nd = s1.nd := by rw [hs4_nd3, hs3_s2, hs2_nd]
      have hs4_due1 : s4.due = s1.due := by rw [hs4_eq, hs3_s2, hs2_due]
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := hs1_eq_wk (by omega)
      rw [hs4_nd1]
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, fun hlt => by rw [hs4_due1, hs1_lt hlt]⟩
    · omega
  · -- `s.now < s.due`: `s1 = s`
    intro hlt
    have hs1_s : s1 = s := hs1_lt hlt
    have hs2_nd_s : s2.nd = s.nd := by rw [hs2_nd, hs1_s]
    have hs2_now_s : s2.now = s.now := by rw [hs2_now, hs1_s]
    rw [hs4_nd3]
    refine ⟨by rw [hown3, hs2_nd_s], by rw [hownl3, hs2_nd_s], by rw [hrtr3, hs2_nd_s],
      by rw [hret3, hs2_nd_s], by rw [hrch3, hs2_nd_s],
      by rw [hsa3, hs2_nd_s], by rw [hsols3, hs2_nd_s], by rw [hea3, hs2_nd_s],
      by rw [hrsd3, hs2_nd_s], by rw [hlrs3, hs2_nd_s], ?_, ?_⟩
    · intro nb hnb hnbz
      rw [← hs2_nd_s, ← hs2_now_s]; exact hcm3 nb hnb hnbz
    · intro l; rw [← hs2_nd_s]; exact hnsm3 l
  · -- `s.due ≤ s.now`: post-timers quiescence survives `loop0`
    intro hdue
    obtain ⟨q_own, q_cache, q_rtr, q_rs⟩ := hs1_quiet hdue
    have h4now1 : s4.now = s1.now := hs4_now.trans hs2_now
    have h4own : s4.nd.own = s1.nd.own ∧ s4.nd.own_len = s1.nd.own_len ∧
        s4.nd.retrans_ms = s1.nd.retrans_ms ∧ s4.nd.reachable_ms = s1.nd.reachable_ms ∧
        s4.nd.routers = s1.nd.routers ∧ s4.nd.solicit_at = s1.nd.solicit_at ∧
        s4.nd.solicitations = s1.nd.solicitations ∧ s4.nd.enabled_at = s1.nd.enabled_at := by
      rw [hs4_nd3, hown3, hownl3, hret3, hrch3, hrtr3, hsa3, hsols3, hea3, hs2_nd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi o ho hst
      rw [h4own.2.1] at hi; rw [h4own.1] at ho; rw [h4now1, h4own.2.2.1]
      exact q_own i hi o ho hst
    · intro n hn hnz allowed live
      rw [hs4_nd3] at hn
      rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
      · rw [hs2_nd] at hn2
        obtain ⟨c1, c2, c3, c4⟩ := q_cache n hn2 hnz (allowed.imp (fun empty => by rw [← hu4_eq]; exact empty) id) live
        rw [h4now1, h4own.2.2.1, h4own.2.2.2.1]
        refine ⟨c1, c2, c3, fun hwn => ?_⟩
        obtain ⟨asrc, hasrc, hne⟩ := c4 hwn
        refine ⟨asrc, ?_, hne⟩
        unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
        rw [h4own.1, h4own.2.1]; exact hasrc
      · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
          (fun _ h => by rw [hwn] at h; cases h), (fun _ => ⟨asrc, (by rw [hs4_nd3]; exact hasrc), hne⟩)⟩
    · intro r hr hnz
      rw [h4own.2.2.2.2.1] at hr; rw [h4now1]
      exact q_rtr r hr hnz
    · intro hne hsol0 hle
      rw [h4own.2.2.2.2.2.1] at hne hle
      rw [h4own.2.2.2.2.2.2.1] at hsol0
      rw [h4now1] at hle ⊢
      rw [h4own.2.2.2.2.2.2.2]
      exact q_rs hne hsol0 hle

  · intro row mem nonzero failed half
    have mem3 : row ∈ s3.nd.cache.val := by rwa [hs4_nd3] at mem
    rcases hcm3 row mem3 nonzero with old | ⟨_, _, wanting, _⟩
    · rw [hs2_nd] at old
      rw [hs4_now, hs2_now] at half ⊢
      exact hc1 row old nonzero failed half
    · have live := live_of_want hinv4 mem nonzero (by rw [wanting]; intro eq; cases eq)
      simp [live] at failed

  · intro cap
    have cap2 : ResolutionCapacity s2 :=
      (cap1 cap).frame (by rw [hs2_eq]) (by rw [hs2_nd]) (by rw [hs2_eq])
    exact (cap3 cap2).frame (by rw [hs4_eq]) (by rw [hs4_nd3]) (by rw [hs4_eq])

/-- Pruning preserves reservations, including those allocated during a cache miss. -/
theorem prune_owed_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (run : discovery.Link.prune_owed Mem s s.now = ok s') (cap : ResolutionCapacity s) :
    ResolutionCapacity s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, preserves⟩ := prune_owed_rank_post inv run
  exact preserves cap

/-- `discovery.Link.prune_owed` never increases `wakeRank`. -/
theorem prune_owed_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (prune_owed_rank_post inv hpr).wake_rank_le

/-- Native preparation keeps a terminal notice reserved for every live resolution. -/
theorem prepare_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {output}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (output, s')) : ResolutionCapacity s' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at run
  rw [advance_spec, Std.bind_ok] at run
  change (do
    let self2 ← if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 s1.now else ok self2
    let ready ← discovery.Link.ready_owed_offset Mem self3
    if ready = self3.owed_len then
      if s1.now >= self3.due then do
        let len ← discovery.Link.nd_ready_len Mem self3 s1.now
        if len > 0#usize then
          ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
        else do
          let due ← discovery.Link.next_due Mem self3
          if s1.now < self3.arp_due then ok (none, { self3 with due := due }) else Link.request_header Mem { self3 with due := due }
      else if s1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
    else do
      let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
      let index ← ring_at self3.owed_start ready (Slice.len sl)
      let item ← Slice.index_usize sl index
      let len ← Link.owed_len_of Mem item
      ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) =
      ok (output, s') at run
  obtain ⟨s2, q2, timerRun, clock2, inv2, capacity2⟩ :
      ∃ s2 q2, (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        s2.now = s1.now ∧ StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases due : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 due
      have timers := timers_post.run
      have clock2 := timers_post.now_eq
      have inv2 := timers_post.inv
      exact ⟨s2, q2, by rw [ite_eq_left due]; exact timers, clock2, inv2,
        timers_preserves_resolution_capacity inv1 due timers capacity1⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right due], rfl, inv1, capacity1⟩
  rw [timerRun, Std.bind_ok] at run
  obtain ⟨s3, q3, pruneRun, inv3, capacity3⟩ :
      ∃ s3 q3, (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        StateInv c s3 q3 ∧ ResolutionCapacity s3 := by
    by_cases work : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have prune := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, by rw [ite_eq_left work, ← clock2]; exact prune, inv3,
        prune_owed_preserves_resolution_capacity inv2 prune capacity2⟩
    · exact ⟨s2, q2, by rw [ite_eq_right work], inv2, capacity2⟩
  rw [pruneRun, Std.bind_ok] at run
  have finishHeader (candidate : ArrayLink) (valid : StateInv c candidate q3)
      (frame : candidate = { s3 with due := candidate.due })
      (result : (if s1.now < s3.arp_due then ok (none, candidate) else Link.request_header Mem candidate) =
        ok (output, s')) : ResolutionCapacity s' := by
    have available : ResolutionCapacity candidate := capacity3.frame (by rw [frame]) (by rw [frame]) (by rw [frame])
    by_cases early : s1.now < s3.arp_due
    · rw [ite_eq_left early, ok.injEq, Prod.mk.injEq] at result
      rw [← result.2]
      exact available
    · rw [ite_eq_right early] at result
      exact request_header_preserves_resolution_capacity valid result available
  obtain ⟨ready, ready_owed_offset_post⟩ :=
    LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have readReady := ready_owed_offset_post.run
  have readyBound := ready_owed_offset_post.le
  rw [readReady, Std.bind_ok] at run
  by_cases allWaiting : ready = s3.owed_len
  · rw [ite_eq_left allWaiting] at run
    by_cases due : s3.due ≤ s1.now
    · rw [ite_eq_left due] at run
      obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have lengthRead := nd_ready_len_post.len_run
      rw [lengthRead, Std.bind_ok] at run
      by_cases readyNd : len > 0#usize
      · rw [ite_eq_left readyNd, ok.injEq, Prod.mk.injEq] at run
        rw [← run.2]
        exact capacity3
      · rw [ite_eq_right readyNd] at run
        obtain ⟨deadline, next, bounded, _⟩ := next_due_spec s3 inv3.own_len_le
        rw [next, Std.bind_ok] at run
        exact finishHeader { s3 with due := deadline } (inv3.with_due bounded) rfl run
    · rw [ite_eq_right due] at run
      exact finishHeader s3 inv3 rfl run
  · rw [ite_eq_right allWaiting] at run
    have length : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.val_to_slice]
    have notEnd : ready.val ≠ s3.owed_len.val := fun equal => allWaiting (UScalar.eq_of_val_eq equal)
    have readySmall : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨index, readIndex, indexValue⟩ :=
      ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt readySmall (by decide)
    have indexSmall : index.val < 8 := by
      have : index.val = (s3.owed_start.val + ready.val) % 8 := by simpa using indexValue
      omega
    obtain ⟨item, readItem, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice index (by simp [Slice.length, Array.val_to_slice]; exact indexSmall))
    obtain ⟨_, readLength, _⟩ := LinkLayerNdWire.owed_len_of_spec item
    simp only [array_as_ref_eq, length, readIndex, readItem, readLength, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact capacity3

#print axioms prepare_preserves_resolution_capacity

/-- Native Link commands preserve the resolution reservation carried by the driver. -/
theorem call_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {call : fictionet_interface_packets.LinkCall} {answer}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : fictionet_layer_link.Link.call Mem s now call = ok (answer, s')) : ResolutionCapacity s' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  unfold fictionet_layer_link.Link.call at run
  rw [advance_spec, Std.bind_ok] at run
  cases call with
  | Address4 request =>
    obtain ⟨next, _, address4_spec_with_frame_post⟩ := address4_spec_with_frame inv1 request
    have native := address4_spec_with_frame_post.run
    have frame := address4_spec_with_frame_post.frame
    change (do
      let next ← fictionet_layer_link.Link.address4 Mem s1 request
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, bind_tc_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2, frame]
    exact capacity1.frame rfl rfl (le_refl _)
  | Address request =>
    obtain ⟨next, _, _, _, request_spec_with_capacity_post⟩ :=
      LinkLayerNdCore.request_spec_with_capacity inv1 request
    have native := request_spec_with_capacity_post.run
    have keepsCapacity := request_spec_with_capacity_post.capacity
    change (do
      let next ← discovery.Link.request Mem s1 s1.now request
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, bind_tc_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact keepsCapacity capacity1
  | Confirm confirm =>
    obtain ⟨next, _, _, confirm6_spec_with_capacity_post⟩ :=
      LinkLayerNdCore.confirm6_spec_with_capacity inv1 confirm
    have native := confirm6_spec_with_capacity_post.run
    have keepsCapacity := confirm6_spec_with_capacity_post.capacity
    change (do
      let next ← discovery.Link.confirm6 Mem s1 s1.now confirm
      ok (fictionet_interface_packets.LinkAnswer.Done, next)) = ok (answer, s') at run
    simp only [native, bind_tc_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact keepsCapacity capacity1
  | Report address =>
    obtain ⟨report, native, _⟩ := LinkLayerNdCore.report_spec inv1 address
    change (do
      let report ← discovery.Link.report Mem s1 address
      match report with
      | none => ok (fictionet_interface_packets.LinkAnswer.Unreported, s1)
      | some value => ok (fictionet_interface_packets.LinkAnswer.Reported value, s1)) = ok (answer, s') at run
    cases report <;> simp only [native, bind_tc_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run <;>
      rw [← run.2] <;> exact capacity1
  | Parameters =>
    obtain ⟨parameters, native, _⟩ := LinkLayerNdCore.parameters_spec inv1
    change (do
      let parameters ← discovery.Link.parameters Mem s1
      ok (fictionet_interface_packets.LinkAnswer.Parameters parameters, s1)) = ok (answer, s') at run
    simp only [native, bind_tc_ok, Std.bind_ok, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact capacity1

#print axioms call_preserves_resolution_capacity

/-- Timers spend their reservations and a successful upward pull frees its queue slot. -/
theorem pull_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {output}
    (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem s now = ok (output, s')) : ResolutionCapacity s' := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at run
  by_cases fast : (s.owed_up_len = 0#usize) && (now < s.due)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true fast), ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact cap
  rw [ite_eq_right_of_eq_false _ _ (eq_false fast)] at run
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have clock : s.now.val ≤ now1.val := by
    dsimp only [now1]
    split_ifs with later
    · exact Nat.le_of_lt later
    · rfl
  have inv1 := inv.tick now1 clock
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  unfold Link.pull_owed at run
  rw [advance_spec, Std.bind_ok] at run
  change (do
    let swept ← if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let scanned ← if s1.now ≥ swept.arp_due then Link.fail_due_arp Mem swept s1.now else ok swept
    if scanned.owed_up_len = 0#usize then ok (.Nothing, scanned) else do
      let item ← Array.index_usize scanned.owed_up scanned.owed_up_start
      let width ← UP_CAPACITY
      let next ← after scanned.owed_up_start width
      let remaining ← scanned.owed_up_len - 1#usize
      let final := { scanned with owed_up_start := next, owed_up_len := remaining }
      match item with
      | .Address report => ok (.Up (.Address report), final)
      | .Parameters params => ok (.Up (.Parameters params), final)
      | .Unreachable hop =>
        let address ← lift (core.num.U128.to_be_bytes hop)
        let packet ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
        ok (.Up (.Unreachable { next_hop := .V6 address, packet }), final)
      | .Unreachable4 hop =>
        let address ← lift (core.num.U32.to_be_bytes hop)
        let packet ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
        ok (.Up (.Unreachable { next_hop := .V4 address, packet }), final)) = ok (output, s') at run
  obtain ⟨s2, q2, timerRun, inv2, capacity2⟩ :
      ∃ s2 q2, (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases due : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 due
      have timers := timers_post.run
      have inv2 := timers_post.inv
      exact ⟨s2, q2, by rw [ite_eq_left due]; exact timers, inv2,
        timers_preserves_resolution_capacity inv1 due timers capacity1⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right due], inv1, capacity1⟩
  rw [timerRun, Std.bind_ok] at run
  obtain ⟨s3, scanRun, head, capacity3⟩ :
      ∃ s3, (if s1.now ≥ s2.arp_due then Link.fail_due_arp Mem s2 s1.now else ok s2) = ok s3 ∧
        s3.owed_up_start.val < 32 ∧ ResolutionCapacity s3 := by
    by_cases due : s2.arp_due ≤ s1.now
    · obtain ⟨s3, _, scanned, trace⟩ := fail_due_arp_read s2 s1.now inv2.owed_up_start_lt inv2.owed_up_len_le
      have sameHead := (arp_scan_keeps_upper_queue trace).2.1
      exact ⟨s3, by rw [ite_eq_left due]; exact scanned,
        by rw [sameHead]; exact inv2.owed_up_start_lt, trace.preserves_capacity capacity2⟩
    · exact ⟨s2, by rw [ite_eq_right due], inv2.owed_up_start_lt, capacity2⟩
  rw [scanRun, Std.bind_ok] at run
  by_cases empty : s3.owed_up_len = 0#usize
  · rw [ite_eq_left empty, ok.injEq, Prod.mk.injEq] at run
    rw [← run.2]
    exact capacity3
  rw [ite_eq_right empty] at run
  obtain ⟨item, itemRead, _⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec s3.owed_up s3.owed_up_start
      (by simpa [Array.length, s3.owed_up.property] using head))
  obtain ⟨next, headRead, _⟩ := after_spec s3.owed_up_start 32#usize head (by scalar_tac)
  have positive : 0 < s3.owed_up_len.val := Nat.pos_of_ne_zero (fun zero => empty (UScalar.eq_of_val_eq zero))
  obtain ⟨remaining, lengthRead, length⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := s3.owed_up_len) (y := 1#usize) (by scalar_tac))
  rw [itemRead, Std.bind_ok, up_capacity_spec, Std.bind_ok, headRead, Std.bind_ok, lengthRead, Std.bind_ok] at run
  have available : ResolutionCapacity { s3 with owed_up_start := next, owed_up_len := remaining } :=
    capacity3.frame rfl rfl (by change remaining.val ≤ s3.owed_up_len.val; omega)
  have packet :
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
  cases item <;> simp only [lift, Std.bind_ok, packet, ok.injEq, Prod.mk.injEq] at run <;>
    rw [← run.2] <;> exact available

#print axioms pull_preserves_resolution_capacity

/-! ## Section 4: Quiet, pull, and ARP helpers -/

export LinkLayerNdCore (arp_scan_keeps_upper_queue owed_up_zero_of_pull_nothing pull_up_of_owed_up_pos)

/-- Unclamped quietness implies `¬ q.nd.Overdue c (s.now.val + 1)` at EVERY `s.now : U64`
(even when `s.now ≥ U64.max - 1` and `activeAt` clamps). -/
theorem not_overdue_next_of_raw_quiet {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hown : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
      (o.dad.sent.val = 1 ∧ s.now.val < o.last.val + s.nd.retrans_ms.val) ∨
      (o.dad.sent.val = 0 ∧ s.now.val < ownRetryAt o s.nd.retrans_ms))
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
      (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s.now.val < n.since.val + s.nd.retrans_ms.val))
    (hns : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      match n.ns_spaced_from with
      | .Never => False
      | .At t => s.now.val < t.val + s.nd.retrans_ms.val)
    (hrouters : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (howed : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox; subst hox
        obtain ⟨-, -, -, -, hsent1⟩ := inv.own_dad_inv i hi_len o ho_get hst
        rcases hown i hi_len o ho_get hst with ⟨hs1, hlt_last⟩ | ⟨hs0, hlt_retry⟩
        · obtain ⟨hdt, -, -⟩ := hsent1 hs1
          rcases hcase with ⟨hlt1, -⟩ | ⟨-, hlt2⟩
          · dsimp only at hlt1; omega
          · rw [← haeq, hdt] at hlt2
            simp only [List.getLast?_singleton, Option.getD_some] at hlt2
            rw [hret_eq] at hlt2; omega
        · rcases hcase with ⟨-, hlt2⟩ | ⟨heq1, -⟩
          · rw [← haeq, inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
            omega
          · dsimp only at heq1; omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox; split at hox <;> cases hox
    | Duplicate => simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc; subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      obtain ⟨hsince, -, -, -, -, -, hwn_reach, -, -, -⟩ := inv.cache_fields n hn_mem hnz
      replace hsince := hsince hlive
      obtain ⟨hc_del, hc_ip⟩ := hcache n hn_mem hnz hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        have hlt_d := hc_del hnr
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← hsince, hdp] at hlt; omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        · have hlt_r := hc_ip (Or.inl hnr) hwn
          rw [← haeq, ← hsince, hret_eq] at hlt; omega
        · have hlt_r := hc_ip (Or.inr hnr) hwn
          rw [← haeq, ← hsince, hret_eq] at hlt; omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := fun h => by rw [h] at hn_eq; cases hn_eq
      have hns_gt := hns n hn_mem hnz hwn
      have haeq : ip6Of n.address = a := by
        cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
        · exact hn_eq.1
        · exact hn_eq.1
      have hsn : n.since.val = q.nd.since a :=
        haeq ▸ (inv.cache_fields n hn_mem hnz).1 (live_of_want inv hn_mem hnz hwn)
      have hwr_le : s.now.val < q.nd.since a + s.nd.retrans_ms.val := by
        cases hl : n.ns_spaced_from with
        | Never => rw [hl] at hns_gt; exact False.elim hns_gt
        | At l =>
          have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
          rw [hl] at hns_gt; dsimp only at hns_gt; omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
        le_max_right _ _
      have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
            q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 4: ready anycast owedNa
    obtain ⟨out, hout_mem, hrel⟩ := forall₂_mem_right hlive (hperm.mem_iff.mp hsol)
    have htl_res := howed out (list_mem_owedNds_iff.mp hout_mem)
    obtain ⟨-, -, -, -, htl_rel, -⟩ := hrel
    simp only [htl_res] at htl_rel
    obtain ⟨hnot_mcast, hall_inc⟩ := htl_rel
    have hnot_unspec : isUnspecified sol.ip.src = false := by
      cases hu : isUnspecified sol.ip.src
      · rfl
      · have heq := (isUnspecified_iff_eq _).mp hu
        simp only [naReply, heq, ↓reduceIte, allNodes_props.2.2] at hnot_mcast
        cases hnot_mcast
    have hdst_eq : (naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = sol.ip.src := by
      simp only [naReply]
      have hne : sol.ip.src ≠ unspecified := fun h => by
        rw [(isUnspecified_iff_eq _).mpr h] at hnot_unspec; cases hnot_unspec
      simp [hne]
    rw [hdst_eq] at hall_inc
    rcases hready with hu | hres
    · rw [hnot_unspec] at hu; cases hu
    · cases hc : q.nd.cache sol.ip.src with
      | none => rw [hc] at hres; cases hres
      | some en =>
        rw [hc] at hres hall_inc
        simp only [Option.any_some, Option.all_some, bne_iff_ne, beq_iff_eq] at hres hall_inc
        exact hres hall_inc
  · -- Case 5: a default router, alive at `s.now`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hal := hrouters r hr_mem hp.1
      omega

export LinkLayerProgress (lt_pureExactArpDue_of_request_header_none)

end LinkLayerWakeProgress
