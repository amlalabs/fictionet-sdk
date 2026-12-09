import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Top.Deps.Macros
import LinkLayer.Lemmas.WakeProgress.HeldQuiet
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers
import LinkLayer.Step.Nd.Bridge.Ops.RequestTop
import LinkLayer.Step.Nd.Bridge.Ops.Resolve6Top

/-! # What `prepare`'s settle leaves: the timers that ran and what is quiet

`prepare` advances the clock, runs the timers when due and prunes the owed
ring (`LinkEffect.PrepareSettle`). After it, no Duplicate Address Detection
end, Neighbor Cache timer or router deadline is past the link's time, and a
wanted solicitation has an address to go from or is not ready yet
(`prepare_prefix_quiet`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerWakeProgress

open LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

/-- `prepare`'s settle, with what it leaves quiet. -/
theorem prepare_prefix_quiet {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (cap : ResolutionCapacity s) (now : U64) :
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    ∃ s2 q2,
        LinkEffect.PrepareTimers Mem s1 s2 ∧
        s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
        (s1.now.val < s1.due.val → s2 = s1) ∧
        (s1.due.val ≤ s1.now.val →
          (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
            o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
          (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
            (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
              s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
            (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
          (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val)) ∧
        StateInv c s2 q2 ∧ ResolutionCapacity s2 ∧
      ∃ s3 q3, (
        LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
        s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
        ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
            o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
          (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
            (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
              s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
            (n.want_ns ≠ .Nothing →
              (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
              s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val)) ∧
        (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val)) ∧
        StateInv c s3 q3) := by
  intro now1 s1
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have capacity1 : ResolutionCapacity s1 := cap.frame rfl rfl (le_refl _)
  have hs2_ex : ∃ s2 q2,
      LinkEffect.PrepareTimers Mem s1 s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val)) ∧
      StateInv c s2 q2 ∧ ResolutionCapacity s2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, timers_post⟩ := timers_spec inv1 hge
      have htm := timers_post.run
      have hinv2 := timers_post.inv
      obtain ⟨hnow2, -, -, -, -, hup2, -, -, -, qo2, qc2, qr2, -, -, -, -, capacity2⟩ := timers_rank_post inv1 hge htm
      exact ⟨s2, q2, .due hge htm, hnow2, hup2,
        fun hlt => by have : s1.due.val ≤ s1.now.val := hge; omega,
        fun _ => ⟨qo2, fun n hn hnz => qc2 n hn hnz (Or.inr capacity1), qr2⟩, hinv2,
        capacity2 capacity1⟩
    · exact ⟨s1, q.at now1.val, .early hge, rfl, le_refl _, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1, capacity1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hs2_lt, hs2_quiet, inv2, capacity2⟩ := hs2_ex
  have hs3_ex : ∃ s3 q3,
      LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val)) ∧
      (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val)) ∧
      StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have inv3 := prune_owed_post.inv
      obtain ⟨hnow3, -, -, -, -, hup3, -, -, -, hlt3, hge3, -, -⟩ := prune_owed_rank_post inv2 hpr
      refine ⟨s3, q3, .owed hpos (by rw [← hs2_now]; exact hpr), hnow3.trans hs2_now, hup3, ?_, inv3⟩
      by_cases hd2 : s2.due.val ≤ s2.now.val
      · obtain ⟨qo, qc, qr, -⟩ := hge3 hd2
        exact ⟨qo, fun n hn hnz live => let ⟨_, c2, c3, c4⟩ := qc n hn hnz (Or.inr capacity2) live; ⟨c2, c3, fun hw => Or.inl (c4 hw)⟩, qr⟩
      · have hlt2 : s2.now.val < s2.due.val := by omega
        obtain ⟨ho3, hol3, hrt3, hret3, -, -, -, -, -, -, hcm3, hnsm3⟩ := hlt3 hlt2
        refine ⟨?_, ?_, ?_⟩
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
        · intro n hn hnz live
          rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
          · have hcf2 := inv2.cache_fields n hn2 hnz
            have hdb2 := inv2.due_bound.2.2.1 n hn2 hnz
            have hdl2 := hcf2.deadline_eq live
            rw [hnow3, hret3]
            refine ⟨fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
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
          · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun _ h => by rw [hwn] at h; cases h),
              (fun _ => Or.inl ⟨asrc, hasrc, hne⟩)⟩
        · intro r hr hnz
          rw [hrt3] at hr; rw [hnow3]
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hdl := (inv2.routers_fields r hr hnz).2
          rw [hdl] at hdb; unfold activeAt at hdb; omega
    · refine ⟨s2, q2, .empty hpos, hs2_now, le_refl _, ?_, inv2⟩
      by_cases hd1 : s1.due.val ≤ s1.now.val
      · obtain ⟨qo, qc, qr⟩ := hs2_quiet hd1
        exact ⟨qo, fun n hn hnz live => let ⟨_, c2, c3, c4⟩ := qc n hn hnz live; ⟨c2, c3, fun hw => Or.inl (c4 hw)⟩, qr⟩
      · have hs2_s1 : s2 = s1 := hs2_lt (by omega)
        subst hs2_s1
        have hlt1 : s1.now.val < s1.due.val := by omega
        refine ⟨?_, ?_, ?_⟩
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
        · intro n hn hnz live
          have hcf := inv2.cache_fields n hn hnz
          have hdb := inv2.due_bound.2.2.1 n hn hnz
          have hdl := hcf.deadline_eq live
          refine ⟨fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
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
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hdl := (inv2.routers_fields r hr hnz).2
          rw [hdl] at hdb; unfold activeAt at hdb; omega
  obtain ⟨s3, q3, h3⟩ := hs3_ex
  exact ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hs2_lt, hs2_quiet, inv2, capacity2, s3, q3, h3⟩

/-- `prepare`'s settle is a function of the link and the time. -/
theorem prepareSettle_unique {s : ArrayLink} {now : U64} {s1 s2 s3 t1 t2 t3 : ArrayLink}
    (h : LinkEffect.PrepareSettle Mem s now s1 s2 s3)
    (h' : LinkEffect.PrepareSettle Mem s now t1 t2 t3) : s3 = t3 := by
  have e1 : s1 = t1 := by
    have := h.advance.symm.trans h'.advance
    simpa using this
  subst e1
  have e2 : s2 = t2 := by
    cases h.timers with
    | due hd hr =>
      cases h'.timers with
      | due _ hr' => have := hr.symm.trans hr'; simpa using this
      | early hn => exact absurd hd hn
    | early hn =>
      cases h'.timers with
      | due hd _ => exact absurd hd hn
      | early _ => rfl
  subst e2
  cases h.prune with
  | owed hp hr =>
    cases h'.prune with
    | owed _ hr' => have := hr.symm.trans hr'; simpa using this
    | empty hn => exact absurd hp hn
  | empty hn =>
    cases h'.prune with
    | owed hp _ => exact absurd hp hn
    | empty _ => rfl

/-- After `prepare`'s settle, a wanted solicitation has an address to go
from or is not ready yet. -/
theorem prepare_ns_ready {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (cap : ResolutionCapacity s)
    {now : U64} {s1 s2 s3 : ArrayLink} (settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3) :
    ∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
      s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val := by
  obtain ⟨t2, -, ht2, -, -, -, -, -, -, t3, q3, ht3, -, -, hquiet, inv3⟩ := prepare_prefix_quiet inv cap now
  have settle' : LinkEffect.PrepareSettle Mem s now _ t2 t3 :=
    { advance := advance_spec s now, timers := ht2, prune := ht3 }
  have e := prepareSettle_unique settle' settle
  subst e
  intro n hn hnz hwn
  exact (hquiet.2.1 n hn hnz (live_of_want inv3 hn hnz hwn)).2.2 hwn

/-- After `prepare`'s settle, the timers with no frame are quiet. -/
theorem prepare_settled {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (cap : ResolutionCapacity s)
    {now : U64} {s1 s2 s3 : ArrayLink} (settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3) :
    SettledQuiet s3 := by
  obtain ⟨t2, -, ht2, -, -, -, -, -, -, t3, q3, ht3, -, -, hquiet, -⟩ := prepare_prefix_quiet inv cap now
  have settle' : LinkEffect.PrepareSettle Mem s now _ t2 t3 :=
    { advance := advance_spec s now, timers := ht2, prune := ht3 }
  have e := prepareSettle_unique settle' settle
  subst e
  obtain ⟨qo, qc, qr⟩ := hquiet
  exact ⟨qo, fun n hn hnz live => ⟨(qc n hn hnz live).1, (qc n hn hnz live).2.1⟩, qr⟩

end LinkLayerWakeProgress
