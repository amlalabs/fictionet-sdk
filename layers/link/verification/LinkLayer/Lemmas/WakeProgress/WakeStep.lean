import LinkLayer.Lemmas.WakeProgress.SettleQuiet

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
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hsol2, hs2_lt, hs2_quiet, inv2, hc2,
    s3, q3, hs3_exec, hs3_now, hs3_up, hsol3, hs3_quiet, inv3, hc3⟩ := settle_quiet inv1 hsol1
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
