import LinkLayer.Lemmas.NoHangs.PrepareNone
import LinkLayer.Lemmas.WakeProgress.WakeAfter

/-! # Wake-step progress for a host's link

This file: `wake_step_progress`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Progress across a finite wake step: after `prepare lm.mem s now = ok (none, s')` with nothing owed up
and `wake lm.mem s' = ok w`, `w.val ≠ U64.max`, and
`max s.now.val (min now.val (U64.max - 1)) < U64.max / 2`, we have `max s.now.val (min now.val (U64.max - 1)) < w.val` and stepping
`prepare lm.mem s' w = ok (o'', s3)` either produces a header, queues an up-event, or strictly
decreases `wakeRank`. -/
theorem wake_step_progress {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (now : U64) (s' : lm.State) (w : U64)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now = ok (none, s'))
    (hup0' : s'.owed_up_len = 0#usize)
    (hwake : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hhalf : max s.now.val (min now.val (U64.max - 1)) < U64.max / 2) :
    max s.now.val (min now.val (U64.max - 1)) < w.val ∧
      ∃ o'' s3, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨
          (∃ x s4, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s3 = ok w'' ∧
            w''.val = U64.max ∧
            Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s3 w = ok (.Nothing, s4)) ∨
          wakeRank s3 < wakeRank s') := by
  -- Phase A: Analyze `prepare lm.mem s now = ok (none, s')` to get `StateInv c s' q'`, `SolicitAtInv s'`,
  -- `s'.now.val = max s.now.val (min now.val (U64.max - 1))`, `s'.now.val < s'.due.val`, `s'.now.val < s'.arp_due.val`,
  -- `s'.owed_up_len = 0#usize`, and `ready_owed_offset s' = ok s'.owed_len`.
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have hsol1 : SolicitAtInv s1 := hsol
  have hhalf1 : s1.now.val < U64.max / 2 := by change now1.val < _; rw [hnow1_val]; exact hhalf
  have run := (LinkEffect.prepare_effect lm.mem s now none s').mp hprep
  -- Step A1: `timers` on `s1`
  obtain ⟨_, s2, s3, settle⟩ := run.settles
  obtain rfl := Library.ok_inj ((advance_spec s now).symm.trans settle.advance)
  obtain ⟨q3, hs3_now, inv3, settled3, asks, -⟩ := settle_post inv settle
  have hsol3 := asks hsol1
  -- Step A3: `s3.owed_len = 0`
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · -- `prepare` answered none because the layer below deferred a frame at the
    -- link's time: `s'` is `s3`, with the next deadline stored when the timers
    -- were due and ND had no frame.
    obtain ⟨-, tail⟩ := run.held_of settle hheld
    have hs'_eq : s' = { s3 with due := s'.due } := tail.with_due
    have hinv' : ∃ qP, StateInv c s' qP := by
      rcases tail.eq_or_due with h | ⟨len, d, -, -, -, hd, h⟩
      · exact ⟨q3, by rw [h]; exact inv3⟩
      · obtain ⟨d', hd', hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, ok.injEq] at hd'
        subst hd'
        exact ⟨q3, by rw [h]; exact inv3.with_due hdb_d⟩
    obtain ⟨qP, inv'⟩ := hinv'
    have hs'_now_val : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
      rw [hs'_eq]; change s3.now.val = _; rw [hs3_now]; exact hnow1_val
    have hsol' : SolicitAtInv s' := by unfold SolicitAtInv; rw [hs'_eq]; exact hsol3
    have hdef' : LinkEffect.deferredAt s'.deferred s'.now = true := by rw [hs'_eq]; exact hheld
    have hhalf' : s'.now.val < U64.max / 2 := by rw [hs'_now_val]; exact hhalf
    obtain ⟨w0, hw0, wrun⟩ := LinkEffect.wake_effect lm.mem s'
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
  -- Step A4: `prepare` asked nothing and owes nothing, so both timers are after the clock.
  obtain ⟨ask, howed0'⟩ := run.rest_of settle hdef
  have hdef' : LinkEffect.deferredAt s'.deferred s'.now = false := by rw [ask.frame]; exact hdef
  have hs'_now_val : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by rw [ask.frame, hs3_now]; exact hnow1_val
  have hsol' : SolicitAtInv s' := by unfold SolicitAtInv; rw [ask.frame]; exact hsol3
  obtain ⟨⟨qPrepared, inv'⟩, -, free⟩ := LinkNoHangs.prepare_none_read inv hsol hprep
  obtain ⟨-, -, ahead⟩ := (free.resolve_left (by simp [hdef'])).2 (by rw [hup0']; rfl)
  obtain ⟨hs'_lt_arp, hs'_lt_due⟩ := ahead (hs'_now_val ▸ hhalf)
  -- Evaluate `wake lm.mem s' = ok w`
  have hwake' := wake_eval s' hdef'
  change lm.layer.wake s' = ok w at hwake
  rw [hwake, ok.injEq] at hwake'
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
