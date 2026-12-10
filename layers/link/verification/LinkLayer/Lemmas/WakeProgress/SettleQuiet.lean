import LinkLayer.Lemmas.WakeProgress.WakeAfter

/-! # What `prepare`'s timers and prune leave quiet

From a link at the clock a call moves it to (`s1`), `prepare` runs the
timers when they are due (`s2`) and prunes the owed ring when frames are
owed (`s3`). Every DAD test, live Neighbor Cache row, router and Router
Solicitation timer is then later than the clock, a wanted solicitation has
an address to go from or is not ready yet, and the invariant holds
(`settle_quiet`). Shared by `wake_step_progress` and the no-hangs proofs. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- **What `prepare`'s timers and prune leave quiet** at the link's clock. -/
theorem settle_quiet {c : _root_.Link.Calls.Config} {s1 : ArrayLink}
    {q1 : _root_.Link.Calls.State} (inv1 : StateInv c s1 q1) (hsol1 : SolicitAtInv s1) :
    ∃ s2 q2,
      LinkEffect.PrepareTimers Mem s1 s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      SolicitAtInv s2 ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 →
          s2.owed_up_len.val = 0 → n.failed = false →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s2.nd.solicit_at ≠ core.num.U64.MAX → s2.nd.solicitations = 0#u8 →
          s2.nd.solicit_at.val ≤ s2.now.val → s2.now.val < s2.nd.enabled_at.val + 1001)) ∧
      StateInv c s2 q2 ∧ CooldownFuture s2 ∧
    ∃ s3 q3,
      LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      SolicitAtInv s3 ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 →
          s3.owed_up_len.val = 0 → n.failed = false →
          (n.entry.reach = .Reachable → s3.now.val < n.since.val + s3.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val)) ∧
        (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s3.nd.solicit_at ≠ core.num.U64.MAX → s3.nd.solicitations = 0#u8 →
          s3.nd.solicit_at.val ≤ s3.now.val → s3.now.val < s3.nd.enabled_at.val + 1001)) ∧
      StateInv c s3 q3 ∧ CooldownFuture s3 := by
  have hs2_ex : ∃ s2 q2,
      LinkEffect.PrepareTimers Mem s1 s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      SolicitAtInv s2 ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 →
          s2.owed_up_len.val = 0 → n.failed = false →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s2.nd.solicit_at ≠ core.num.U64.MAX → s2.nd.solicitations = 0#u8 →
          s2.nd.solicit_at.val ≤ s2.now.val → s2.now.val < s2.nd.enabled_at.val + 1001)) ∧
      StateInv c s2 q2 ∧ CooldownFuture s2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 hge
      have htm := timers_post.run
      have hinv2 := timers_post.inv
      obtain ⟨hnow2, -, -, -, -, hup2, -, -, hsol2, qo2, qc2, qr2, qrs2, -, -, hc2, -⟩ := timers_rank_post inv1 hge htm
      exact ⟨s2, q2, .due hge htm, hnow2, hup2, hsol2 hsol1,
        fun hlt => by have : s1.due.val ≤ s1.now.val := hge; omega, fun _ => ⟨qo2, fun n hn hnz empty => qc2 n hn hnz (Or.inl empty), qr2, qrs2⟩, hinv2, hc2⟩
    · exact ⟨s1, q1, .early hge, rfl, le_refl _, hsol1, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1,
        cooldownFuture_of_due_future inv1 (Nat.lt_of_not_ge hge)⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hsol2, hs2_lt, hs2_quiet, inv2, hc2⟩ := hs2_ex
  have hs3_ex : ∃ s3 q3,
      LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      SolicitAtInv s3 ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 →
          s3.owed_up_len.val = 0 → n.failed = false →
          (n.entry.reach = .Reachable → s3.now.val < n.since.val + s3.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val)) ∧
        (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s3.nd.solicit_at ≠ core.num.U64.MAX → s3.nd.solicitations = 0#u8 →
          s3.nd.solicit_at.val ≤ s3.now.val → s3.now.val < s3.nd.enabled_at.val + 1001)) ∧
      StateInv c s3 q3 ∧ CooldownFuture s3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      obtain ⟨hnow3, -, -, -, -, hup3, -, hsol3, -, hlt3, hge3, hc3, -⟩ := prune_owed_rank_post inv2 hpr
      refine ⟨s3, q3, .owed hpos (by rw [← hs2_now]; exact hpr), hnow3.trans hs2_now, hup3, hsol3 hsol2, ?_, inv3, hc3⟩
      by_cases hd2 : s2.due.val ≤ s2.now.val
      · obtain ⟨qo, qc, qr, qrs⟩ := hge3 hd2
        exact ⟨qo, fun n hn hnz empty live => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz (Or.inl empty) live; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩, qr, qrs⟩
      · have hlt2 : s2.now.val < s2.due.val := by omega
        obtain ⟨ho3, hol3, hrtr3, hret3, hrch3, hsa3, hsols3, hea3, -, -, hcm3, hnsm3⟩ := hlt3 hlt2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi o ho hst
          rw [hol3] at hi; rw [ho3] at ho; rw [hnow3, hret3]
          have i_dad := inv2.own_dad_inv i hi o ho hst
          have hsle := i_dad.sent_le
          have hs1 := i_dad.sent_once
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s2.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz _ live
          rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
          · have hcf2 := inv2.cache_fields n hn2 hnz
            have hdb2 := inv2.due_bound.2.2.1 n hn2 hnz
            have hdl2 := hcf2.deadline_eq live
            rw [hnow3, hret3, hrch3]
            refine ⟨fun hr => ?_, fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + s2.nd.reachable_ms.val := hdl2 ▸ Nat.min_le_left _ _
              omega
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + 5000 := hdl2 ▸ Nat.min_le_left _ _
              omega
            · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl2 <;>
                have : n.deadline.val ≤ n.since.val + s2.nd.retrans_ms.val := hdl2 ▸ Nat.min_le_left _ _ <;> omega
            · right
              have hdb_ns := hdb2.2 hwn
              have hmin : activeAt (whenReady n.ns_spaced_from s2.nd.retrans_ms.val) ≤
                  whenReady n.ns_spaced_from s2.nd.retrans_ms.val := Nat.min_le_left _ _
              have hmono := hnsm3 n.ns_spaced_from
              rw [hret3] at hmono
              omega
          · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
              (fun _ h => by rw [hwn] at h; cases h), (fun _ => Or.inl ⟨asrc, hasrc, hne⟩)⟩
        · intro r hr hnz
          rw [hrtr3] at hr; rw [hnow3]
          have hrf := (inv2.routers_fields r hr hnz).2
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hmin : r.until.val ≤ r.since.val + r.lifetime_ms.val := hrf ▸ Nat.min_le_left _ _
          omega
        · intro _ _ hle
          rw [hsa3, hnow3] at hle
          have hdb := inv2.due_bound.1
          omega
    · refine ⟨s2, q2, .empty hpos, hs2_now, le_refl _, hsol2, ?_, inv2, hc2⟩
      by_cases hd1 : s1.due.val ≤ s1.now.val
      · obtain ⟨qo, qc, qr, qrs⟩ := hs2_quiet hd1
        exact ⟨qo, fun n hn hnz empty live => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz empty live; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩, qr, qrs⟩
      · have hs2_s1 : s2 = s1 := hs2_lt (by omega)
        subst s2
        have hlt1 : s1.now.val < s1.due.val := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi o ho hst
          have i_dad := inv2.own_dad_inv i hi o ho hst
          have hsle := i_dad.sent_le
          have hs1 := i_dad.sent_once
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz _ live
          have hcf := inv2.cache_fields n hn hnz
          have hdb := inv2.due_bound.2.2.1 n hn hnz
          have hdl := hcf.deadline_eq live
          refine ⟨fun hr => ?_, fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + s1.nd.reachable_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + 5000 := hdl ▸ Nat.min_le_left _ _
            omega
          · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl <;>
              have : n.deadline.val ≤ n.since.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _ <;> omega
          · right
            have hdb_ns := hdb.2 hwn
            have hmin : activeAt (whenReady n.ns_spaced_from s1.nd.retrans_ms.val) ≤
                whenReady n.ns_spaced_from s1.nd.retrans_ms.val := Nat.min_le_left _ _
            omega
        · intro r hr hnz
          have hrf := (inv2.routers_fields r hr hnz).2
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hmin : r.until.val ≤ r.since.val + r.lifetime_ms.val := hrf ▸ Nat.min_le_left _ _
          omega
        · intro _ _ hle
          have hdb := inv2.due_bound.1; omega
  obtain ⟨s3, q3, hs3_exec, hs3_now, hs3_up, hsol3, hs3_quiet, inv3, hc3⟩ := hs3_ex
  exact ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hsol2, hs2_lt, hs2_quiet, inv2, hc2,
    s3, q3, hs3_exec, hs3_now, hs3_up, hsol3, hs3_quiet, inv3, hc3⟩

end LinkLayerWakeProgress
