import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Max64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor sent_retransmit_timer sent_starts_wire_retry
  sent_keeps_armed_retry)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

section WriteSentEmitTotal

/-- The native send succeeds and preserves its core fields under the text and receive bounds. -/
theorem sent_total_and_core_of_bounds {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hsack : TcpLayerSackInv.SackBoardInv lwE c)
    (hspan_max : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (htxt65 : b.plan.text.val ≤ 65535)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (next_lt : c.incarnation.recv.next.val < seq.LIMIT.val - 1)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c1 : conn.Conn B E,
      output.Conn.sent bR bM eR eM c b now = ok c1 ∧
      SentCorePreserved c c1 := by
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64_max : UScalar.max .U64 = 18446744073709551615 := by rw [UScalar.max_def]; decide
  have hseq_le : b.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val := ready.max_lt
  -- Stage 1: `SentResendRun`
  have hstep1 : ∃ self1 : conn.Conn B E,
      TcpEffect.SentResendRun bR bM eR eM c b.plan self1 ∧
      SentCorePreserved c self1 ∧ ColdMaskSound self1 ∧
      self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self1.incarnation.recv = c.incarnation.recv := by
    have hres_tot : ∃ c0, output.Conn.resent bR bM eR eM c
          b.plan.seq b.plan.text c.incarnation.send.max = ok c0 ∧
        SentCorePreserved c c0 ∧ ColdMaskSound c0 ∧
        c0.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        c0.incarnation.recv = c.incarnation.recv := by
      obtain ⟨c0, hc0, h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM c
        b.plan.seq b.plan.text c.incarnation.send.max
        (fun _ _ => by
          have hm : c.incarnation.send.max.val < seq.LIMIT.val := hmax_lt
          simp [U64.max, U64.numBits] at *
          omega)
      refine ⟨c0, hc0, ?_⟩
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hrf_c : c.incarnation.resend = .First
        · rw [hrf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
        · rw [hrnf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
    by_cases hno : c.incarnation.resend = .No
    · exact ⟨c, .no_resend hno, SentCorePreserved.refl c, hcms, rfl, rfl⟩
    · by_cases htxt : b.plan.text > 0#u64
      · obtain ⟨c0, hc0, hp⟩ := hres_tot
        exact ⟨c0, .resent_text hno htxt hc0, hp⟩
      · obtain ⟨w, hw⟩ := resend_waits_total bR bM eR eM lwE c b.plan hsack hmss ready.una_max hmax_lt hspan_max
        cases w with
        | true => exact ⟨c, .waits hno htxt hw, SentCorePreserved.refl c, hcms, rfl, rfl⟩
        | false =>
          obtain ⟨c0, hc0, hp⟩ := hres_tot
          exact ⟨c0, .resent_empty hno htxt hw hc0, hp⟩
  obtain ⟨self1, hres_run, hp1, hcms1, hmss1, hrecv1⟩ := hstep1
  -- Stage 2: `SentIdleRun`
  have hs2_ex : ∃ (idle : Bool) (self2 : conn.Conn B E),
      TcpEffect.SentIdleRun bR bM eR eM self1 b.plan now idle self2 ∧
      SentCorePreserved c self2 ∧ ColdMaskSound self2 ∧
      self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self2.incarnation.recv = c.incarnation.recv := by
    have hidle_ex : ∃ idle : Bool, alive.Conn.idle_on bR bM eR eM self1 = ok idle :=
      ⟨TcpLayerIdleOn.idleOn self1, TcpLayerIdleOn.idle_on_eq bR bM eR eM self1⟩
    obtain ⟨idle, hidle_on⟩ := hidle_ex
    cases idle with
    | false => exact ⟨false, self1, .off hidle_on, hp1, hcms1, hmss1, hrecv1⟩
    | true =>
      have his := TcpEffect.idle_sent_eq bR bM eR eM self1 b.plan now
      exact ⟨true, _, .on hidle_on his, hp1.trans (by sent_core_rfl),
        ⟨fun h => hcms1.1 h, fun h => hcms1.2 h⟩, hmss1, hrecv1⟩
  obtain ⟨idle, self2, hidle_run, hp2, hcms2, hmss2, hrecv2⟩ := hs2_ex
  -- Stage 3: `SentEndRun`
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := b.plan.seq) (y := b.plan.text) (by omega))
  have hs3_ex : ∃ (self3 : conn.Conn B E) (end1 : U64),
      TcpEffect.SentEndRun bR bM eR eM self2 b.plan self3 end1 ∧
      SentCorePreserved c self3 ∧ ColdMaskSound self3 ∧
      self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self3.incarnation.recv = c.incarnation.recv := by
    by_cases hsf : TcpEffect.sentSynFin b.plan = 0#u8
    · exact ⟨self2, i3, .plain hsf hi3, hp2, hcms2, hmss2, hrecv2⟩
    · have hsyn_le : (TcpEffect.sentHasSyn b.plan).val ≤ 1 := by
        unfold TcpEffect.sentHasSyn
        cases ((TcpEffect.sentSynFin b.plan &&& arrive.SYN) != 0#u8) <;> decide
      have hfin_le : (TcpEffect.sentHasFin b.plan).val ≤ 1 := by
        unfold TcpEffect.sentHasFin
        cases ((TcpEffect.sentSynFin b.plan &&& arrive.FIN) != 0#u8) <;> decide
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
        (UScalar.add_spec (x := i3) (y := TcpEffect.sentHasSyn b.plan) (by omega))
      obtain ⟨end1, hend1, _⟩ := ok_of_spec
        (UScalar.add_spec (x := i4) (y := TcpEffect.sentHasFin b.plan) (by omega))
      by_cases hfin : TcpEffect.sentHasFin b.plan = 0#u64
      · exact ⟨self2, end1, .syn_only hsf hfin hi3 hi4 hend1, hp2, hcms2, hmss2, hrecv2⟩
      · have haf := TcpLayerTopTimersEmitSent.after_fin_sent_spec bR bM eR eM
          { self2 with incarnation := { self2.incarnation with send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        refine ⟨_, end1, .with_fin hsf hfin hi3 haf hi4 hend1, ?_, ?_, hmss2, hrecv2⟩
        · refine hp2.trans { SentCorePreserved.refl self2 with state_step := ?_, reopen_prev_max_eq := ?_, fresh_back := ?_ }
          · cases self2.incarnation.state <;> simp
          · cases self2.incarnation.state <;> rfl
          · intro hs
            revert hs
            cases self2.incarnation.state <;> simp
        · constructor
          · intro hct; apply hcms2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hcms2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
  obtain ⟨self3, end1, hend_run, hp3, hcms3, hmss3, hrecv3⟩ := hs3_ex
  -- Stage 4: `SentKarnRun`
  have hs4_ex : ∃ self4 : conn.Conn B E,
      TcpEffect.SentKarnRun bR bM eR eM self3 b.plan end1 c.incarnation.send.max now self4 ∧
      SentCorePreserved c self4 ∧ ColdMaskSound self4 ∧
      self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self4.incarnation.recv = c.incarnation.recv := by
    by_cases hadv : end1 = b.plan.seq
    · exact ⟨self3, .skip hadv, hp3, hcms3, hmss3, hrecv3⟩
    · have hk_ex : ∃ self4,
          output.Conn.sent_karn bR bM eR eM self3 b.plan.seq end1 c.incarnation.send.max now = ok self4 ∧
          SentCorePreserved c self4 ∧ ColdMaskSound self4 ∧
          self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          self4.incarnation.recv = c.incarnation.recv := by
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec]
        refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
        · split <;> [exact hp3.trans (by sent_core_rfl); (split <;> exact hp3.trans (by sent_core_rfl))]
        · split <;> [exact hcms3; (split <;> exact hcms3)]
        · split <;> [exact hmss3; (split <;> exact hmss3)]
        · split <;> [exact hrecv3; (split <;> exact hrecv3)]
      obtain ⟨self4, hk, hp4, hcms4, hmss4, hrecv4⟩ := hk_ex
      exact ⟨self4, .karn hadv hk, hp4, hcms4, hmss4, hrecv4⟩
  obtain ⟨self4, hkarn_run, hp4, hcms4, _, hrecv4⟩ := hs4_ex
  -- Stage 5: `SentAckRun`
  have hs5_ex : ∃ (self5 : conn.Conn B E) (tc0 : Bool),
      TcpEffect.SentAckRun bR bM eR eM self4 b.plan b.window end1 c.incarnation.send.max idle self5 tc0 ∧
      SentCorePreserved c self5 ∧ ColdMaskSound self5 := by
    by_cases haf : (b.plan.flags &&& arrive.ACK) = 0#u8
    · exact ⟨_, idle, .no_ack haf, hp4.trans (by sent_core_rfl), hcms4⟩
    · by_cases hsf : (TcpEffect.sentSynFin b.plan &&& arrive.SYN) = 0#u8
      · obtain ⟨_, hof, _⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM
          (TcpEffect.sentPreOffered self4 b.plan end1) b.window
          (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hp4.agreed_eq]; exact hrx_sh)
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; exact next_lt)
        exact ⟨_, TcpEffect.sentAckTimerChanged self4 idle, .ack haf hsf hof,
          (hp4.trans (by sent_core_rfl)).trans (by sent_core_rfl), hcms4⟩
      · obtain ⟨_, how, _⟩ := TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM
          (TcpEffect.sentPreOfferedSyn self4 b.plan end1 c.incarnation.send.max) b.window
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; exact next_lt)
        exact ⟨_, TcpEffect.sentAckTimerChanged self4 idle, .ack_syn haf hsf how,
          (hp4.trans (by sent_core_rfl)).trans (by sent_core_rfl), hcms4⟩
  obtain ⟨self5, tc0, hack_run, hp5, hcms5⟩ := hs5_ex
  -- Stage 6: `SentRetransRun`
  have hs6_ex : ∃ (self6 : conn.Conn B E) (tc1 : Bool),
      TcpEffect.SentRetransRun bR bM eR eM c self5 b.plan end1 now tc0 self6 tc1 ∧
      SentCorePreserved c self6 ∧ (b.plan.text = 0#u64 → ColdMaskSound self6) := by
    have arm_preserves : ∀ (selfMid : conn.Conn B E) (rto : U64) (timerMid : Bool),
        SentCorePreserved c selfMid → (b.plan.text = 0#u64 → ColdMaskSound selfMid) →
        SentCorePreserved c (TcpEffect.sentArmRow c self5 selfMid b.plan end1 now rto timerMid) ∧
          (b.plan.text = 0#u64 →
            ColdMaskSound (TcpEffect.sentArmRow c self5 selfMid b.plan end1 now rto timerMid)) := by
      intro selfMid rto timerMid hp_mid hcms_mid
      have hneg : (TcpEffect.sentArmFields c self5 selfMid b.plan end1 now rto timerMid).retrans.negative_advice_owed =
          selfMid.incarnation.retrans.negative_advice_owed := by
        unfold TcpEffect.sentArmFields
        dsimp only
        by_cases start : ((end1 != b.plan.seq) &&
            (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
              decide (c.incarnation.send.max = self5.incarnation.send.una))) = true
        · simp only [start, ↓reduceIte]
        · by_cases again : (((end1 != b.plan.seq) && decide (b.plan.seq = self5.incarnation.send.una)) &&
              decide (b.plan.seq < c.incarnation.send.max)) = true
          · by_cases later : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit <;>
              simp only [start, again, later, Bool.false_eq_true, ↓reduceIte]
          · simp only [start, again, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp_mid.trans { SentCorePreserved.refl selfMid with neg_advice_eq := hneg }, fun ht0 =>
        TcpLayerTopTimersRowUnsent.sent_arm_preserves_cold_mask c self5 selfMid b.plan end1 now rto timerMid
          (hcms_mid ht0)⟩
    by_cases htxt : b.plan.text > 0#u64
    · have hnot_zero : b.plan.text = 0#u64 → False := fun h0 => by
        have : 0 < b.plan.text.val := htxt
        rw [h0] at this; exact Nat.lt_irrefl 0 this
      obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
      obtain ⟨i49, hi49, _⟩ := TcpEffect.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      by_cases hcold : (self5.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) = 0#u8
      · have hp_mid : SentCorePreserved c
            (TcpEffect.sentTextRow (TcpEffect.sentWithLargest self5 i49) now) :=
          hp5.trans (by sent_core_rfl)
        exact ⟨_, _, .text_hot htxt hrto hi49 hcold,
          (arm_preserves _ rto _ hp_mid (fun h0 => (hnot_zero h0).elim)).1,
          fun h0 => (hnot_zero h0).elim⟩
      · obtain ⟨sc0, hsc0, hp_sc0, _⟩ := sent_cold_core bR bM eR eM
          (TcpEffect.sentWithLargest self5 i49) b.plan c.incarnation.send.max end1 now hcms5
        have hp_mid : SentCorePreserved c (TcpEffect.sentTextRow sc0 now) :=
          ((hp5.trans (by sent_core_rfl)).trans hp_sc0).trans (by sent_core_rfl)
        exact ⟨_, _, .text_cold htxt hrto hi49 hcold hsc0,
          (arm_preserves _ rto _ hp_mid (fun h0 => (hnot_zero h0).elim)).1,
          fun h0 => (hnot_zero h0).elim⟩
    · cases hneed : TcpEffect.sentNeedsRetrans c self5 b.plan end1 with
      | false => exact ⟨self5, tc0, .skip hneed, hp5, fun _ => hcms5⟩
      | true =>
        obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
        obtain ⟨hp6, hcms6⟩ := arm_preserves self5 rto tc0 hp5 (fun _ => hcms5)
        exact ⟨_, _, .empty hneed htxt hrto, hp6, hcms6⟩
  obtain ⟨self6, tc1, hretrans_run, hp6, hcms6⟩ := hs6_ex
  -- Stage 7: `SentSynFinColdRun`
  have hs7_ex : ∃ self7 : conn.Conn B E,
      TcpEffect.SentSynFinColdRun bR bM eR eM self6 b.plan c.incarnation.send.max end1 now self7 ∧
      SentCorePreserved c self7 := by
    by_cases hsf : TcpEffect.sentSynFin b.plan = 0#u8
    · exact ⟨self6, .skip (Or.inl hsf), hp6⟩
    · by_cases htxt0 : b.plan.text = 0#u64
      · by_cases hctx : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · exact ⟨self6, .skip (Or.inr (Or.inr hctx)), hp6⟩
        · obtain ⟨sc0, hsc0, hp_sc0, _⟩ := sent_cold_core bR bM eR eM self6 b.plan
            c.incarnation.send.max end1 now (hcms6 htxt0)
          exact ⟨sc0, .cold hsf htxt0 hctx hsc0, hp6.trans hp_sc0⟩
      · exact ⟨self6, .skip (Or.inr (Or.inl htxt0)), hp6⟩
  obtain ⟨self7, hsf_cold_run, hp7⟩ := hs7_ex
  -- Stage 8: `SentTailRun`
  have hs8_ex : ∃ c1 : conn.Conn B E,
      TcpEffect.SentTailRun bR bM eR eM self7 now idle tc1 c1 ∧
      SentCorePreserved c c1 := by
    obtain ⟨u, hu, _⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM self7
    have hpers : ∃ persistTimer tc2,
        TcpEffect.SentPersistRun bR bM eR eM self7 u now tc1 persistTimer tc2 := by
      cases hpa : TcpEffect.sentNeedsPersistArm self7 u with
      | false => exact ⟨_, _, .no_arm hpa⟩
      | true =>
        obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self7
        exact ⟨_, _, .arm hpa hd⟩
    obtain ⟨persistTimer, tc2, hpers_run⟩ := hpers
    let pre7 : conn.Conn B E :=
      { self7 with incarnation := { self7.incarnation with timers := { self7.incarnation.timers with persist := persistTimer } } }
    have hp_pre7 : SentCorePreserved c pre7 := hp7.trans (by sent_core_rfl)
    have harm_ex : ∃ self8 : conn.Conn B E,
        TcpEffect.SentIdleArmRun bR bM eR eM pre7 idle self8 ∧
        SentCorePreserved c self8 := by
      cases idle with
      | false => exact ⟨pre7, .off rfl, hp_pre7⟩
      | true =>
        obtain ⟨_, _, _, _, harm, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM pre7
        exact ⟨_, .on rfl harm, hp_pre7.trans (by sent_core_rfl)⟩
    obtain ⟨self8, harm_run, hp8⟩ := harm_ex
    have hsettle_ex : ∃ self9 : conn.Conn B E,
        TcpEffect.SentSettleRun self8 tc2 self9 ∧ SentCorePreserved c self9 := by
      cases tc2 with
      | false => exact ⟨self8, .unchanged rfl, hp8⟩
      | true =>
        obtain ⟨_, hsettle, _⟩ := TcpEffect.settle_exists self8.incarnation.timers
        exact ⟨_, .settle rfl hsettle, hp8.trans (by sent_core_rfl)⟩
    obtain ⟨self9, hsettle_run, hp9⟩ := hsettle_ex
    have hmore_ex : ∃ moreText : Bool, TcpEffect.SentMoreTextRun self9 u moreText := by
      by_cases hpos : u > 0#u64
      · obtain ⟨b9, hb9⟩ := TcpLayerTier1.reached_ok self9.incarnation.timers.persist self9.now
        exact ⟨_, .has_unsent hpos hb9⟩
      · exact ⟨false, .no_unsent hpos⟩
    obtain ⟨moreText, hmore_run⟩ := hmore_ex
    have hp_fin : SentCorePreserved c (TcpEffect.sentFinalRow self9 moreText) := by
      unfold TcpEffect.sentFinalRow
      split <;> exact hp9.trans (by sent_core_rfl)
    exact ⟨TcpEffect.sentFinalRow self9 moreText,
      .mk hu hpers_run harm_run hsettle_run hmore_run, hp_fin⟩
  obtain ⟨c1, htail_run, hp_fin⟩ := hs8_ex
  exact ⟨c1, (TcpEffect.sent_effect bR bM eR eM c b now c1).mpr
    (.mk hres_run hidle_run hend_run hkarn_run hack_run hretrans_run hsf_cold_run htail_run), hp_fin⟩

/-- Combined totality and `SentCorePreserved` of `output.Conn.sent` on a prepared row. -/
theorem sent_total_and_core {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hsack : TcpLayerSackInv.SackBoardInv lwE c)
    (hspan_max : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hrx_edge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hrx_nxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c1 : conn.Conn B E,
      output.Conn.sent bR bM eR eM c b now = ok c1 ∧
      SentCorePreserved c c1 := by
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have htxt65 : b.plan.text.val ≤ 65535 := by
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan_txt hp).1
        have h2 := (hspan_txt hp).2.1
        have h3 := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  exact sent_total_and_core_of_bounds bR bM eR eM lwE c b len now ready hcms hsack hspan_max
    htxt65 hrx_sh (Nat.lt_of_le_of_lt hrx_nxt_le hrx_edge_lt) hmss

end WriteSentEmitTotal

#print axioms sent_total_and_core
end TcpLayerTopTimersRowEmit
