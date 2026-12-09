import LinkLayer.Lemmas.WakeProgress.WakeAfter

/-! # Wake-step progress for `Link<Arrays>`

This file: `wake_step_progress`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- Progress across a finite wake step: after `prepare Mem s now = ok (none, s')` and
`pull Mem s' now = ok (.Nothing, s'')` with `wake Mem s' = ok w`, `w.val ≠ U64.max`, and
`max s.now.val (min now.val (U64.max - 1)) < U64.max / 2`, we have `max s.now.val (min now.val (U64.max - 1)) < w.val` and stepping
`prepare Mem s' w = ok (o'', s3)` either produces a header, queues an up-event, or strictly
decreases `wakeRank`. -/
theorem wake_step_progress {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (now : U64) (s' s'' : ArrayLink) (w : U64)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s'))
    (hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s' now = ok (.Nothing, s''))
    (hwake : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hhalf : max s.now.val (min now.val (U64.max - 1)) < U64.max / 2) :
    max s.now.val (min now.val (U64.max - 1)) < w.val ∧
      ∃ o'' s3, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨
          (∃ x s4, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s3 = ok w'' ∧
            w''.val = U64.max ∧
            Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Nothing, s4)) ∨
          wakeRank s3 < wakeRank s') := by
  -- Phase A: Analyze `prepare Mem s now = ok (none, s')` to get `StateInv c s' q'`, `SolicitAtInv s'`,
  -- `s'.now.val = max s.now.val (min now.val (U64.max - 1))`, `s'.now.val < s'.due.val`, `s'.now.val < s'.arp_due.val`,
  -- `s'.owed_up_len = 0#usize`, and `ready_owed_offset s' = ok s'.owed_len`.
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have hsol1 : SolicitAtInv s1 := hsol
  have hhalf1 : s1.now.val < U64.max / 2 := by change now1.val < _; rw [hnow1_val]; exact hhalf
  have run := (LinkEffect.prepare_effect Mem s now none s').mp hprep
  -- Step A1: `timers` on `s1`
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
    · exact ⟨s1, q.at now1.val, .early hge, rfl, le_refl _, hsol1, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1,
        cooldownFuture_of_due_future inv1 (Nat.lt_of_not_ge hge)⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hsol2, hs2_lt, hs2_quiet, inv2, hc2⟩ := hs2_ex
  -- Step A2: `prune_owed` on `s2`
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
        subst hs2_s1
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
  -- Step A3: `s3.owed_len = 0`
  have settle : LinkEffect.PrepareSettle Mem s now s1 s2 s3 :=
    { advance := advance_spec s now, timers := hs2_exec, prune := hs3_exec }
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · -- `prepare` answered none because the layer below deferred a frame at the
    -- link's time: `s'` is `s3`, with the next deadline stored when the timers
    -- were due and ND had no frame.
    obtain ⟨-, tail⟩ := run.held_of settle hheld
    have hs'_eq : s' = { s3 with due := s'.due } := tail.with_due
    have hinv' : ∃ qP, StateInv c s' qP := by
      rcases tail.eq_or_due with h | ⟨len, d, -, -, -, -, hd, h⟩
      · exact ⟨q3, by rw [h]; exact inv3⟩
      · obtain ⟨d', hd', hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, ok.injEq] at hd'
        subst hd'
        exact ⟨q3, by rw [h]; exact inv3.with_due hdb_d⟩
    obtain ⟨qP, inv'⟩ := hinv'
    have hs'_now_val : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
      rw [hs'_eq]; change s3.now.val = _; rw [hs3_now]; exact hnow1_val
    have hsol' : SolicitAtInv s' := by unfold SolicitAtInv; rw [hs'_eq]; exact hsol3
    have hnow_le' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now_val]; exact le_max_right _ _
    have hup0' : s'.owed_up_len = 0#usize := owed_up_zero_of_pull_nothing inv' hnow_le' hpull
    have hdef' : LinkEffect.deferredAt s'.deferred s'.now = true := by rw [hs'_eq]; exact hheld
    have hhalf' : s'.now.val < U64.max / 2 := by rw [hs'_now_val]; exact hhalf
    obtain ⟨w0, hw0, wrun⟩ := LinkEffect.wake_effect Mem s'
    rw [hwake, ok.injEq] at hw0
    subst hw0
    rw [← hs'_now_val]
    cases wrun with
    | plain h => rw [hdef'] at h; cases h
    | held _ d =>
      cases d with
      | up hpos => exfalso; rw [hup0'] at hpos; simp at hpos
      | next _ hnow hv =>
        -- A frame is owed at the link's time: the wake is the next time.
        have hw_val : w.val = s'.now.val + 1 := by rw [hv]; omega
        have hlast : s'.last_deferral = .At s'.now :=
          inv'.deferred_last s'.now (LinkEffect.deferredAt_true.mp hdef')
        refine ⟨by omega, wake_prepare_progress w inv' hsol' hhalf' (by omega) hw_ne ?_⟩
        rcases hnow with ho | ha | hd
        · exact Or.inr (Or.inr ⟨ho, by simp [LinkEffect.deferredBefore, LinkEffect.whenAt, hlast, hw_val]⟩)
        · have : s'.arp_due.val ≤ s'.now.val := ha
          exact Or.inl (by omega)
        · have : s'.due.val ≤ s'.now.val := hd
          exact Or.inr (Or.inl (by omega))
      | timer _ hnow =>
        -- Nothing owed at the link's time: the wake is the first timer.
        simp only [LinkEffect.owedNow, not_or] at hnow
        obtain ⟨-, ha, hd⟩ := hnow
        have ha' : s'.now.val < s'.arp_due.val := by
          have : ¬ (s'.arp_due.val ≤ s'.now.val) := ha; omega
        have hd' : s'.now.val < s'.due.val := by
          have : ¬ (s'.due.val ≤ s'.now.val) := hd; omega
        refine ⟨?_, wake_prepare_progress _ inv' hsol' hhalf' ?_ hw_ne ?_⟩
        · split_ifs <;> assumption
        · split_ifs <;> assumption
        · split_ifs
          · exact Or.inl (le_refl _)
          · exact Or.inr (Or.inl (le_refl _))
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  have hreq_len : s3.owed_len = 0#usize := by
    by_contra hne
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
        (by simp [Slice.length, Array.val_to_slice]; exact inv3.owed_start_lt))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    cases (run.owed_of settle hdef hne (mem_owed_ref s3.owed) ho holen).1
  -- Step A4: Finish `prepare Mem s now` to get `inv'`, `hsol'`, `s'.now < s'.arp_due`, `s'.now < s'.due`
  have hfin_a : ∃ qPrepared, StateInv c s' qPrepared ∧
      s' = { s3 with
        neighbours := s'.neighbours
        owed_up := s'.owed_up
        owed_up_len := s'.owed_up_len
        due := s'.due
        arp_due := s'.arp_due } ∧
      (s'.owed_up_len.val = 0 → s'.now.val < s'.arp_due.val ∧ s3.owed_up_len.val = 0) ∧
      (s3.now.val < s3.due.val → s'.due = s3.due) ∧
      (s3.due.val ≤ s3.now.val → discovery.Link.nd_ready_len Mem s3 s1.now = ok 0#usize ∧ s'.due.val = pureNextDue s3) := by
    have hreq_branch : ∀ (t : ArrayLink) (invt : StateInv c t q3),
        t = { s3 with due := t.due } →
        LinkEffect.PrepareArp Mem s1.now t none s' →
        ∃ qPrepared, StateInv c s' qPrepared ∧
          s' = { s3 with
            neighbours := s'.neighbours
            owed_up := s'.owed_up
            owed_up_len := s'.owed_up_len
            due := t.due
            arp_due := s'.arp_due } ∧
          (s'.owed_up_len.val = 0 → s'.now.val < s'.arp_due.val ∧ s3.owed_up_len.val = 0) := by
      intro t invt ht tail
      have ht_now : t.now = s1.now := by rw [ht, hs3_now]
      by_cases ha : s1.now < s3.arp_due
      · have hs'_t : s' = t := (tail.quiet_of (by rw [show t.arp_due = s3.arp_due by rw [ht]]; exact ha)).2.symm
        subst hs'_t
        refine ⟨q3, invt, by rw [ht], ?_⟩
        intro empty
        have arpDue : s'.arp_due = s3.arp_due := congrArg (·.arp_due) ht
        exact ⟨by rw [ht_now, arpDue]; exact ha, by rw [ht] at empty; exact empty⟩
      · have hbr := tail.request_of (by rw [show t.arp_due = s3.arp_due by rw [ht]]; exact ha)
        obtain ⟨o, s_r, _, qPrepared, request_header_post⟩ := request_header_spec invt
        have run := request_header_post.run
        have fields := request_header_post.frame
        have valid := request_header_post.inv
        rw [run, ok.injEq, Prod.mk.injEq] at hbr
        have hs'_r : s' = s_r := hbr.2.symm
        rw [hs'_r]
        have noneRun : Link.request_header Mem t = ok (none, s_r) := by
          simpa only [hbr.1] using run
        have dueNow : t.arp_due.val ≤ t.now.val := by
          rw [ht_now, congrArg (·.arp_due) ht]
          exact Nat.le_of_not_lt ha
        have clock : s_r.now = t.now := congrArg (·.now) fields
        have half : t.now.val < U64.max / 2 := by rw [ht_now]; exact hhalf1
        refine ⟨qPrepared, valid, by rw [fields, ht], ?_⟩
        intro empty
        have future := lt_pureExactArpDue_of_request_header_none invt noneRun dueNow half empty
        have actual := (linkRank_request_header_none_strict invt noneRun half dueNow empty).1
        have quiet := (request_header_none_exact invt noneRun).quiet empty
        exact ⟨by rw [clock, actual]; exact future, by rw [quiet, ht] at empty; exact empty⟩
    by_cases hge3 : s1.now >= s3.due
    · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hlen_ok := nd_ready_len_post.len_run
      by_cases hpos_l : len > 0#usize
      · cases (run.nd_of settle hdef hreq_len hge3 hlen_ok hpos_l).1
      · have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
        obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        have inv3d : StateInv c { s3 with due := d } q3 := inv3.with_due hdb_d
        obtain ⟨qPrepared, inv', hs'_eq, hlt_a⟩ := hreq_branch { s3 with due := d } inv3d rfl
          (run.due_of settle hdef hreq_len hge3 hlen_ok hpos_l hd)
        have hdue_d : s'.due = d := by rw [hs'_eq]
        refine ⟨qPrepared, inv', by rw [← hdue_d] at hs'_eq; exact hs'_eq, hlt_a,
          fun hlt => by exfalso; rw [hs3_now] at hlt; have : s3.due.val ≤ s1.now.val := hge3; omega,
          fun _ => ⟨hlen0 ▸ hlen_ok, by rw [hdue_d]; exact next_due_eq_pureNextDue s3 inv3.own_len_le hd⟩⟩
    · obtain ⟨qPrepared, inv', hs'_eq, hlt_a⟩ := hreq_branch s3 inv3 rfl (run.idle_of settle hdef hreq_len hge3)
      have hdue_3 : s'.due = s3.due := by rw [hs'_eq]
      exact ⟨qPrepared, inv', by rw [← hdue_3] at hs'_eq; exact hs'_eq, hlt_a, fun _ => hdue_3,
        fun hle => by exfalso; apply hge3; rw [← hs3_now]; exact hle⟩
  obtain ⟨qPrepared, inv', hs'_eq3, hquietArp, hs'_due_lt, hs'_due_ge⟩ := hfin_a
  have hs'_now : s'.now = s1.now := by rw [hs'_eq3, hs3_now]
  have hs'_now_val : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by rw [hs'_now]; exact hnow1_val
  have hsol' : SolicitAtInv s' := by unfold SolicitAtInv; rw [hs'_eq3]; exact hsol3
  have hnow_le' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now_val]; exact le_max_right _ _
  have hup0' : s'.owed_up_len = 0#usize := owed_up_zero_of_pull_nothing inv' hnow_le' hpull
  obtain ⟨hs'_lt_arp, quiet_s3⟩ := hquietArp (by rw [hup0']; rfl)
  have hs'_lt_due : s'.now.val < s'.due.val := by
    by_cases hlt3 : s3.now.val < s3.due.val
    · rw [hs'_due_lt hlt3, hs'_now, ← hs3_now]; exact hlt3
    · obtain ⟨hnd0, hdue_eq⟩ := hs'_due_ge (by omega)
      obtain ⟨qo, qc, qr, qrs⟩ := hs3_quiet
      rw [hdue_eq, hs'_now, ← hs3_now]
      exact lt_pureNextDue_of_quiet_and_zero_ready inv3 hsol3 (by rw [hs3_now]; exact hhalf1)
        (by rw [hs3_now]; exact hnd0) qo (fun n hn hnz live => qc n hn hnz quiet_s3 live) hc3 qr qrs
  -- Evaluate `wake Mem s' = ok w`
  have hwake' := wake_eval s' (by rw [hs'_eq3]; exact hdef)
  change linkLayer.wake s' = ok w at hwake
  rw [hwake, ok.injEq] at hwake'
  have howed0' : s'.owed_len = 0#usize := by rw [show s'.owed_len = s3.owed_len by rw [hs'_eq3]]; exact hreq_len
  have hw_min : w = (if s'.arp_due < s'.due then s'.arp_due else s'.due) := by
    rw [hwake', howed0', hup0']
    simp
  have hlt_w : max s.now.val (min now.val (U64.max - 1)) < w.val := by
    rw [← hs'_now_val, hw_min]
    split_ifs <;> assumption
  refine ⟨hlt_w, ?_⟩
  exact wake_prepare_progress w inv' hsol' (by rw [hs'_now_val]; exact hhalf)
    (by rw [hs'_now_val]; exact hlt_w) hw_ne (by
      by_cases harpd : s'.arp_due < s'.due
      · exact Or.inl (le_of_eq (by rw [hw_min, ite_eq_left harpd]))
      · exact Or.inr (Or.inl (le_of_eq (by rw [hw_min, ite_eq_right harpd]))))

end LinkLayerWakeProgress
