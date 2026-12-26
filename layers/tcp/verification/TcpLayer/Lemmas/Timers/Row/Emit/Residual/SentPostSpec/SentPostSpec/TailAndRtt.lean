import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec.Preserves

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SentPostSpec


namespace SentPostSpecInternal

theorem sentArm_preserves {B E : Type}
    (c self5 selfMid : conn.Conn B E) (pl : output.Plan) (end1 now rto : U64) (tc0 timerMid : Bool)
    (hcmsMid : ColdMaskSound selfMid)
    (hsMid : SentMidPres pl c.incarnation.send.max end1 now self5 selfMid)
    (htcMid : timerMid = false → selfMid.incarnation.timers = self5.incarnation.timers ∧ tc0 = false)
    (hpersMid : selfMid.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      selfMid.incarnation.timers.persist = seq.FAR)
    (hretMid : end1 = pl.seq → selfMid.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) :
    let cp := TcpEffect.sentArmRow c self5 selfMid pl end1 now rto timerMid
    let tc_out := (TcpEffect.sentArmFields c self5 selfMid pl end1 now rto timerMid).timerChanged
    ColdMaskSound cp ∧
    SentMidPres pl c.incarnation.send.max end1 now self5 cp ∧
    (tc_out = false → cp.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (cp.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      cp.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → cp.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) := by
  let arm := TcpEffect.sentArmFields c self5 selfMid pl end1 now rto timerMid
  have hqf :
      arm.retrans.r2_syn_ms = selfMid.incarnation.retrans.r2_syn_ms ∧
      arm.retrans.probe_since = selfMid.incarnation.retrans.probe_since ∧
      arm.retrans.probe_at = selfMid.incarnation.retrans.probe_at ∧
      (arm.timerChanged = false → arm.retransAt = selfMid.incarnation.timers.retransmit ∧ timerMid = false) ∧
      (selfMid.incarnation.retrans.una_since.val ≤ now.val → arm.retrans.una_since.val ≤ now.val) ∧
      (end1 = pl.seq → arm.retransAt = selfMid.incarnation.timers.retransmit) ∧
      (arm.retrans.first_handoff = .None ∨ arm.retrans.first_handoff = selfMid.incarnation.retrans.first_handoff) ∧
      (arm.retrans.retry_since = selfMid.incarnation.retrans.retry_since ∨ arm.retrans.retry_since = now) := by
    dsimp only [arm]; unfold TcpEffect.sentArmFields
    by_cases hcond_q : ((end1 != pl.seq) && (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
        decide (c.incarnation.send.max = self5.incarnation.send.una))) = true
    · simp only [hcond_q, ↓reduceIte]
      have huna_bnd : selfMid.incarnation.retrans.una_since.val ≤ now.val →
          (if c.incarnation.send.max = selfMid.incarnation.send.una then
            (if end1 > c.incarnation.send.max then now else selfMid.incarnation.retrans.una_since)
          else selfMid.incarnation.retrans.una_since).val ≤ now.val := by
        intro hprev
        split
        · split <;> [exact le_refl _; exact hprev]
        · exact hprev
      have hre : end1 = pl.seq → False := fun he => by simp [he] at hcond_q
      cases hfh : selfMid.incarnation.retrans.first_handoff with
      | None =>
        simp only [hfh, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) || selfMid.incarnation.ecn.timer_hold) &&
            decide (c.incarnation.send.max = selfMid.incarnation.send.una)) = true <;>
          by_cases hc2 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
            decide (core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit)) = true <;>
          simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] <;>
          refine ⟨True.intro, True.intro, True.intro, ?_, huna_bnd, fun he => (hre he).elim,
            Or.inr True.intro, ?_⟩ <;>
          first
          | exact .inl True.intro
          | exact .inr True.intro
          | exact fun h => ⟨True.intro, h⟩
          | exact fun h => nomatch h
      | Deferred =>
        simp only [hfh, ↓reduceIte]
        have keptOrCleared :
            (if end1 > c.incarnation.send.max then conn.FirstHandoff.None else conn.FirstHandoff.Deferred) = .None ∨
            (if end1 > c.incarnation.send.max then conn.FirstHandoff.None else conn.FirstHandoff.Deferred) = .Deferred := by
          split <;> [exact Or.inl rfl; exact Or.inr rfl]
        by_cases hc2 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) && !selfMid.incarnation.ecn.timer_hold) ||
            decide ((if selfMid.incarnation.ecn.timer_hold then selfMid.incarnation.timers.retransmit else core.num.U64.saturating_add now rto) > selfMid.incarnation.timers.retransmit)) = true <;>
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] <;>
          refine ⟨True.intro, True.intro, True.intro, ?_, huna_bnd, fun he => (hre he).elim,
            keptOrCleared, .inl True.intro⟩ <;>
          first
          | exact fun h => ⟨True.intro, h⟩
          | exact fun h => nomatch h
    · simp only [hcond_q, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond_f : (((end1 != pl.seq) && decide (pl.seq = self5.incarnation.send.una)) && decide (pl.seq < c.incarnation.send.max)) = true
      · simp only [hcond_f, ↓reduceIte]
        have hre : end1 = pl.seq → False := fun he => by simp [he] at hcond_f
        by_cases hc : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit
        · simp only [hc, ↓reduceIte]
          exact ⟨True.intro, True.intro, True.intro, (fun h => nomatch h), id, fun he => (hre he).elim, Or.inr True.intro, .inl True.intro⟩
        · simp only [hc, ↓reduceIte]
          exact ⟨True.intro, True.intro, True.intro, fun h => ⟨True.intro, h⟩, id, fun he => (hre he).elim, Or.inr True.intro, .inl True.intro⟩
      · simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
        exact ⟨True.intro, True.intro, True.intro, fun h => ⟨True.intro, h⟩, id, fun _ => True.intro, Or.inr True.intro, .inl True.intro⟩
  obtain ⟨hr2s, hps, hpat2, htc_arm, huna_le, hret_emp, rearmHandoff, retryClock⟩ := hqf
  rcases hsMid with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp, g12, g13, g14, g15, g16,
    g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, midHandoff, midCwr,
    midTs, midPr, midPat⟩
  refine ⟨TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask c self5 selfMid pl end1 now rto timerMid hcmsMid,
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11_le, g11_kp,
      g12, g13, g14, g15, hr2s.trans g16,
      g17, g18, g19, g20, g21, g22, retryClock.elim (fun kept => g23.imp kept.trans kept.trans) .inr, g24, g25, g26, g27, g28, g29, g30, g31, g32,
      fun hu => huna_le (g33 hu), fun hp => by dsimp only [TcpEffect.sentArmRow]; rw [hps]; exact g34 hp, g35,
      by
        dsimp only [TcpEffect.sentArmRow]
        rcases rearmHandoff with cleared | kept
        · exact Or.inl cleared
        · rw [kept]; exact midHandoff,
      midCwr, midTs, midPr, probeAtSent_right midPat hpat2⟩,
    fun h => ⟨by
      have ⟨hre, htb⟩ := htc_arm h
      have ht0 := (htcMid htb).1
      change { selfMid.incarnation.timers with retransmit := arm.retransAt } = self5.incarnation.timers
      rw [hre]; exact ht0, (htcMid (htc_arm h).2).2⟩,
    hpersMid,
    fun he => (hret_emp he).trans (hretMid he)⟩
theorem sentRetrans_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self5 self6_in : conn.Conn B E) (pl : output.Plan) (end1 now : U64) (tc0 tc_in : Bool)
    (hcms5 : ColdMaskSound self5)
    (hrun : TcpEffect.SentRetransRun iR iM eR eM c self5 pl end1 now tc0 self6_in tc_in) :
    ColdMaskSound self6_in ∧
    SentMidPres pl c.incarnation.send.max end1 now self5 self6_in ∧
    (tc_in = false → self6_in.incarnation.timers = self5.incarnation.timers ∧ tc0 = false) ∧
    (self6_in.incarnation.timers.persist = self5.incarnation.timers.persist ∧ pl.text = 0#u64 ∨
      self6_in.incarnation.timers.persist = seq.FAR) ∧
    (end1 = pl.seq → self6_in.incarnation.timers.retransmit = self5.incarnation.timers.retransmit) := by
  match hrun with
  | .skip hno =>
    have htxt0 : pl.text = 0#u64 := UScalar.eq_of_val_eq (by
      have h1 : ¬ (pl.text > 0#u64) := fun hg => by
        unfold TcpEffect.sentNeedsRetrans at hno
        simp [hg] at hno
      have h0v : (0#u64).val = 0 := rfl
      have : ¬ 0 < pl.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using h1
      rw [h0v]; omega)
    exact ⟨hcms5,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0],
        tsSent_text0 htxt0 rfl rfl, probeSent_text0 htxt0 rfl,
        ⟨Or.inl rfl, fun _ _ _ _ _ htx _ => absurd (htxt0.symm.trans htx) (by decide)⟩⟩,
      fun hb => ⟨rfl, hb⟩, Or.inl ⟨rfl, htxt0⟩, fun _ => rfl⟩
  | .empty _ htxt_ng _ =>
    have h0v : (0#u64).val = 0 := rfl
    have htxt0 : pl.text = 0#u64 := UScalar.eq_of_val_eq (by
      have : ¬ 0 < pl.text.val := by simpa [TcpLayerTopTimersTickRow.uscalar_gt_iff, h0v] using htxt_ng
      rw [h0v]; omega)
    have hmid : SentMidPres pl c.incarnation.send.max end1 now self5 self5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, by simp [sentCwrAfter, htxt0],
        tsSent_text0 htxt0 rfl rfl, probeSent_text0 htxt0 rfl,
        ⟨Or.inl rfl, fun _ _ _ _ _ htx _ => absurd (htxt0.symm.trans htx) (by decide)⟩⟩
    exact sentArm_preserves c self5 self5 pl end1 now _ tc0 tc0 hcms5 hmid
      (fun hb => ⟨rfl, hb⟩) (Or.inl ⟨rfl, htxt0⟩) (fun _ => rfl)
  | .text_hot (largest := lfs) _ _ _ hnc =>
    let self5_lfs := TcpEffect.sentWithLargest self5 lfs
    let selfMid := TcpEffect.sentTextRow self5_lfs now
    let timerMid := TcpEffect.sentTextTimerChanged self5_lfs tc0
    have hnc_false : ((self5.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED)) != 0#u8) = false :=
      bne_eq_false_iff_eq.mpr hnc
    have cwrAfter := sent_text_cwr iR iM eR eM self5 self5_lfs pl c.incarnation.send.max end1 now lfs hcms5
      (by simp only [hnc_false, Bool.false_eq_true, ↓reduceIte]; rfl)
    have hnc' : ¬ ((self5.incarnation.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) != 0#u8) = true) := by
      simp [show (conn.COLD_TX ||| conn.COLD_IW ||| conn.COLD_LIMITED) = TcpEffect.sentColdPayloadMask from rfl, hnc]
    have hs6_ts : TsSent pl now self5 self5_lfs := by
      refine ⟨fun hon _ => ?_, fun _ => ⟨rfl, rfl⟩⟩
      have hct : coldTx self5 = true := by unfold coldTx; simp [hon]
      exact (hnc' (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
    have hs6_pr : ProbeSent pl self5 self5_lfs := by
      refine ⟨fun _ => rfl, fun hw hst _ _ => ?_⟩
      have hct : coldTx self5 = true := by
        unfold coldTx; simp [conn.Conn.send, conn.Conn.state, hw]; exact Or.inl (Or.inl (Or.inr hst))
      exact (hnc' (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
    have hpers : TcpEffect.sentTextPersist self5_lfs = seq.FAR ∧
        (timerMid = false → self5_lfs.incarnation.timers.persist = seq.FAR ∧ tc0 = false) := by
      dsimp only [timerMid]; unfold TcpEffect.sentTextPersist TcpEffect.sentTextTimerChanged
      by_cases hp : self5_lfs.incarnation.timers.persist != seq.FAR
      · simp only [hp, ↓reduceIte]; exact ⟨True.intro, fun h => nomatch h⟩
      · have hfp : self5_lfs.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hp)
        simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfp, fun h => ⟨hfp, h⟩⟩
    have hs6_pat : ProbeAtSent pl c.incarnation.send.max self5 selfMid := by
      refine ⟨Or.inl rfl, fun hw hst _ _ _ _ _ => ?_⟩
      have hct : coldTx self5 = true := by
        unfold coldTx; simp [conn.Conn.send, conn.Conn.state, hw]; exact Or.inl (Or.inl (Or.inr hst))
      exact (hnc' (TcpLayerTopTimersBurstSent.textColdTail_of_tx _ (hcms5.1 hct)).1).elim
    have hmid : SentMidPres pl c.incarnation.send.max end1 now self5 selfMid :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, id, id, id, Or.inr rfl, cwrAfter, hs6_ts, hs6_pr, hs6_pat⟩
    exact sentArm_preserves c self5 selfMid pl end1 now _ tc0 timerMid hcms5 hmid
      (fun hb => ⟨by
        have ⟨hfp, _⟩ := hpers.2 hb
        change { self5_lfs.incarnation.timers with persist := TcpEffect.sentTextPersist self5_lfs } = self5.incarnation.timers
        rw [hpers.1, ← hfp], (hpers.2 hb).2⟩)
      (Or.inr hpers.1) (fun _ => rfl)
  | .text_cold (largest := lfs) (selfCold := self6_t) _ _ _ _ hs6_t =>
    let self5_lfs := TcpEffect.sentWithLargest self5 lfs
    let selfMid := TcpEffect.sentTextRow self6_t now
    let timerMid := TcpEffect.sentTextTimerChanged self6_t tc0
    have hcms5_lfs : ColdMaskSound self5_lfs := hcms5
    have cwrAfter : self6_t.incarnation.ecn.cwr_owed = sentCwrAfter self5 pl c.incarnation.send.max :=
      sent_cold_cwr iR iM eR eM (row := self5_lfs) (sent := self6_t) (plan := pl)
        (prevMax := c.incarnation.send.max) (endSeq := end1) (now := now) hcms5_lfs hs6_t
    have hs6_f := sent_cold_preserves iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t
    have hs6_ts := sent_cold_ts iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t
    have hs6_pr := sent_cold_probe iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t
    have hs6_pat := probeAtSent_of_cold
      (TcpLayerTopTimersEmitSent.sent_cold_probe_at iR iM eR eM self5_lfs self6_t pl c.incarnation.send.max end1 now hs6_t)
      (fun hw hst hs => TcpLayerTopTimersEmitSent.sent_cold_probe_at_exact iR iM eR eM
        self5_lfs self6_t pl c.incarnation.send.max end1 now hcms5_lfs hs6_t hw hst hs)
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18,
      k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, coldHandoff⟩ := hs6_f
    have hpers : TcpEffect.sentTextPersist self6_t = seq.FAR ∧
        (timerMid = false → self6_t.incarnation.timers.persist = seq.FAR ∧ tc0 = false) := by
      dsimp only [timerMid]; unfold TcpEffect.sentTextPersist TcpEffect.sentTextTimerChanged
      by_cases hp : self6_t.incarnation.timers.persist != seq.FAR
      · simp only [hp, ↓reduceIte]; exact ⟨True.intro, fun h => nomatch h⟩
      · have hfp : self6_t.incarnation.timers.persist = seq.FAR := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hp)
        simp only [hp, Bool.false_eq_true, ↓reduceIte]; exact ⟨hfp, fun h => ⟨hfp, h⟩⟩
    have ackKept : selfMid.incarnation.timers.ack = self5.incarnation.timers.ack := by
      change self6_t.incarnation.timers.ack = self5_lfs.incarnation.timers.ack
      exact congrArg conn.Timers.ack k13
    have timeWaitKept : selfMid.incarnation.timers.time_wait = self5.incarnation.timers.time_wait := by
      change self6_t.incarnation.timers.time_wait = self5_lfs.incarnation.timers.time_wait
      exact congrArg conn.Timers.time_wait k13
    have idleKept : selfMid.incarnation.timers.idle = self5.incarnation.timers.idle := by
      change self6_t.incarnation.timers.idle = self5_lfs.incarnation.timers.idle
      exact congrArg conn.Timers.idle k13
    have wakeKept : selfMid.incarnation.timers.wake = self5.incarnation.timers.wake := by
      change self6_t.incarnation.timers.wake = self5_lfs.incarnation.timers.wake
      exact congrArg conn.Timers.wake k13
    have retransmitKept : selfMid.incarnation.timers.retransmit = self5.incarnation.timers.retransmit := by
      change self6_t.incarnation.timers.retransmit = self5_lfs.incarnation.timers.retransmit
      exact congrArg conn.Timers.retransmit k13
    have hmid : SentMidPres pl c.incarnation.send.max end1 now self5 selfMid :=
      ⟨k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, fun ht => (congrArg Prod.fst k12).symm.trans ht, k12,
        ackKept, timeWaitKept, idleKept, wakeKept,
        k14, k16, k17, k18, k19, k20, k21, .inl k22, k23, k24, k25, k26, k27, k28, k29, k30, k31,
        fun hu => by rw [k15]; exact hu, k32, k33, Or.inr coldHandoff, cwrAfter, hs6_ts, hs6_pr, hs6_pat⟩
    exact sentArm_preserves c self5 selfMid pl end1 now _ tc0 timerMid k1 hmid
      (fun hb => ⟨by
        have ⟨hfp, _⟩ := hpers.2 hb
        change { self6_t.incarnation.timers with persist := TcpEffect.sentTextPersist self6_t } = self5.incarnation.timers
        rw [hpers.1, ← hfp]; exact k13, (hpers.2 hb).2⟩)
      (Or.inr hpers.1) (fun _ => retransmitKept)

theorem sentTailExec_of_run {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {self7 out : conn.Conn B E} {now : U64} {idle tc2 : Bool}
    (htail : TcpEffect.SentTailRun bR bM eR eM self7 now idle tc2 out) :
    sentTailExec bR bM eR eM self7 tc2 now idle = ok out := by
  match htail with
  | .mk (unsent := unsent) (persistTimer := persistTimer)
      (timerChanged3 := timerChanged3) (moreText := moreText) (self8 := self8) (self9 := self9)
      (unsent_ok := unsent_ok) (persist_run := persist_run)
      (arm_idle_run := arm_idle_run) (settle_run := settle_run)
      (more_text_run := more_text_run) =>
    unfold sentTailExec
    rw [unsent_ok, bind_ok]
    have hp_step :
        (if (!TcpEffect.waitsWith self7 unsent) || (self7.incarnation.send.max != self7.incarnation.send.una) then
          if self7.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self7.incarnation.timers.persist, tc2)
        else
          if self7.incarnation.timers.persist = seq.FAR then do
            let i28 ← output.Conn.persist_ms bR bM eR eM self7
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self7.incarnation.timers.persist, tc2)) = ok (persistTimer, timerChanged3) := by
      cases persist_run with
      | no_arm hna =>
        unfold TcpEffect.sentNeedsPersistArm TcpEffect.sentPersistNoArm TcpEffect.sentPersistNoArmChanged at *
        cases hc1 : !TcpEffect.waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una) with
        | true =>
          by_cases hpf : self7.incarnation.timers.persist = seq.FAR
          · simp [hc1, hpf]
          · simp [hc1, bne_iff_ne.mpr hpf]
        | false =>
          have hpf : self7.incarnation.timers.persist ≠ seq.FAR := fun he => by simp [hc1, he] at hna
          simp [hc1, hpf]
      | arm hna hpms =>
        unfold TcpEffect.sentNeedsPersistArm at hna
        have hc1 : (!TcpEffect.waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una)) = false := by
          cases hb : !TcpEffect.waitsWith self7 unsent || (self7.incarnation.send.max != self7.incarnation.send.una)
          · rfl
          · simp [hb] at hna
        have hpf : self7.incarnation.timers.persist = seq.FAR := by simpa [hc1] using hna
        simp only [hc1, Bool.false_eq_true, ↓reduceIte, hpf, hpms, bind_ok]
    rw [hp_step, bind_ok]
    simp only [uncurry_apply_pair]
    have ha_step :
        (if idle then
          alive.Conn.arm_idle bR bM eR eM
            { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }
        else
          ok { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }) =
        ok self8 := by
      cases arm_idle_run with
      | on hidle harm => simp only [hidle, ↓reduceIte]; exact harm
      | off hnot => simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [ha_step, bind_ok]
    have hs_step :
        (if timerChanged3 then do
          let t1 ← conn.Timers.settle self8.incarnation.timers
          ok { self8 with incarnation := { self8.incarnation with timers := t1 } }
        else ok self8) = ok self9 := by
      cases settle_run with
      | settle hch hsettle => simp only [hch, ↓reduceIte, hsettle, bind_ok]
      | unchanged hnot => simp only [hnot, Bool.false_eq_true, ↓reduceIte]
    rw [hs_step, bind_ok]
    have hm_step :
        (if unsent > 0#u64 then do
          let (n, b8) ← match self9.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self9.incarnation.timers.persist self9.now
          ok ({ self9 with settings := { self9.settings with nagle := n } },
            (((unsent >= self9.incarnation.agreed.send_mss) || b8) ||
            (self9.incarnation.send.next = self9.incarnation.send.una)) || b9)
        else ok (self9, false)) = ok (self9, moreText) := by
      cases more_text_run with
      | has_unsent hpos hreached =>
        simp only [hpos, ↓reduceIte]
        cases hnag : self9.settings.nagle with
        | On =>
          have hrow : { self9 with settings.nagle := .On } = self9 := by rw [← hnag]
          simp [hnag, hreached, TcpEffect.sentMoreText, bind_ok, hrow]
        | Off =>
          have hrow : { self9 with settings.nagle := .Off } = self9 := by rw [← hnag]
          simp [hnag, hreached, TcpEffect.sentMoreText, bind_ok, hrow]
      | no_unsent hzero =>
        simp only [hzero, ↓reduceIte]
    cases hnag : self9.settings.nagle <;> simp only [hnag] at hm_step ⊢ <;> rw [hm_step, bind_ok] <;> rfl

theorem sent_cold_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (pl : output.Plan) (m0 e0 t0 : U64)
    (hsc : output.Conn.sent_cold bR bM eR eM x pl m0 e0 t0 = ok y) :
    y.next_rtt_config = x.next_rtt_config := by
  have htx : ∀ {x0 y0 : conn.Conn B E},
      TcpEffect.SentColdTxRun bR bM eR eM x0 pl m0 e0 t0 y0 →
      y0.next_rtt_config = x0.next_rtt_config := by
    intro x0 y0 hrun
    cases hrun with
    | @mk self1 self2 _ _ hzwp hecn _ _ =>
      have h1 : self1.next_rtt_config = x0.next_rtt_config := by
        cases hzwp with
        | open_win _ => rfl
        | probe _ hz =>
          rw [TcpEffect.sent_zwp_eq] at hz
          obtain rfl := ok_inj hz
          unfold TcpEffect.sentZwpRow
          split <;> rfl
      have h2 : self2.next_rtt_config = x0.next_rtt_config := by
        cases hecn with
        | keep _ => exact h1
        | clear_cwr _ hrcm =>
          obtain ⟨_, hr, -⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
          rw [hr] at hrcm
          obtain rfl := ok_inj hrcm
          exact h1
      exact h2
  cases (TcpEffect.sent_cold_effect bR bM eR eM x pl m0 e0 t0 y).mp hsc with
  | iw_only _ _ _ => rfl
  | iw_and_tx _ _ _ hrun => exact (htx hrun).trans rfl
  | no_iw _ _ hrun => exact (htx hrun).trans rfl

theorem sent_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (b : output.Built) (now : U64)
    (hrun : output.Conn.sent bR bM eR eM c b now = ok c1) :
    c1.next_rtt_config = c.next_rtt_config := by
  have hres : ∀ {x y : conn.Conn B E} {a d e : U64},
      output.Conn.resent bR bM eR eM x a d e = ok y →
      y.next_rtt_config = x.next_rtt_config := by
    intro x y a d e hr
    cases (TcpEffect.resent_effect bR bM eR eM x a d e y).mp hr <;> rfl
  match (TcpEffect.sent_effect bR bM eR eM c b now c1).mp hrun with
  | .mk (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6) (self7 := self7) _ resend_run idle_run end_run karn_run _ ack_run retrans_run
      syn_fin_cold_run tail_run =>
    have h1 : self1.next_rtt_config = c.next_rtt_config := by
      cases resend_run with
      | no_resend _ => rfl
      | waits _ _ _ => rfl
      | resent_text _ _ hr => exact (hres hr).trans rfl
      | resent_empty _ _ _ hr => exact (hres hr).trans rfl
    have h2 : self2.next_rtt_config = c.next_rtt_config := by
      cases idle_run with
      | on _ hi =>
        rw [TcpEffect.idle_sent_eq] at hi
        obtain rfl := ok_inj hi
        exact h1
      | off _ => exact h1
    have h3 : self3.next_rtt_config = c.next_rtt_config := by
      cases end_run with
      | plain _ _ => exact h2
      | syn_only _ _ _ _ _ => exact h2
      | with_fin _ _ _ _ _ hf _ _ =>
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hf
        obtain rfl := ok_inj hf
        exact h2
    have h4 : self4.next_rtt_config = c.next_rtt_config := by
      cases karn_run with
      | karn _ hk =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hk
        obtain rfl := ok_inj hk
        split
        · exact h3
        · split <;> exact h3
      | skip _ => exact h3
    have h5 : self5.next_rtt_config = c.next_rtt_config := by
      cases ack_run with
      | no_ack _ => exact h4
      | ack_syn _ _ ho =>
        rw [TcpLayerTopTimersBurstSent.offered_syn_fields bR bM eR eM _ _ _ ho]
        exact h4
      | ack _ _ ho =>
        rw [TcpLayerTopTimersBurstSent.offered_fields bR bM eR eM _ _ _ ho]
        exact h4
    have h6 : self6.next_rtt_config = c.next_rtt_config := by
      cases retrans_run with
      | skip _ => exact h5
      | empty _ _ _ => exact h5
      | text_hot _ _ _ _ => exact h5
      | text_cold _ _ _ _ hc =>
        exact (sent_cold_next_rtt_config bR bM eR eM _ _ _ _ _ _ hc).trans h5
    have h7 : self7.next_rtt_config = c.next_rtt_config := by
      cases syn_fin_cold_run with
      | skip _ => exact h6
      | cold _ _ _ hc =>
        exact (sent_cold_next_rtt_config bR bM eR eM _ _ _ _ _ _ hc).trans h6
    match tail_run with
    | .mk (self8 := self8) (self9 := self9) _ _ harm hsettle _ =>
      have h8 : self8.next_rtt_config = c.next_rtt_config := by
        cases harm with
        | off _ => exact h7
        | on _ ha =>
          obtain ⟨_, _, _, _, ha', -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
          rw [ha'] at ha
          obtain rfl := ok_inj ha
          exact h7
      have h9 : self9.next_rtt_config = c.next_rtt_config := by
        cases hsettle with
        | unchanged _ => exact h8
        | settle _ _ => exact h8
      unfold TcpEffect.sentFinalRow
      split <;> exact h9


end SentPostSpecInternal

end SentPostSpec

end TcpLayerTopTimersRowEmitResidual
