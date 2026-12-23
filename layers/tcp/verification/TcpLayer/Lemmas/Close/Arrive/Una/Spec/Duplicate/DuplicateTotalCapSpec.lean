import TcpLayer.Effect.Arrive.CapSuccessiveLoss
import TcpLayer.Effect.Arrive.Duplicate
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Cold.Mask
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Recovery.FinishFastRecoveryTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Totals
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Conn.EndLimitedCredit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # TcpLayerTopCloseArriveUnaSpec: duplicate_total_spec -/

theorem duplicate_total_cap_spec (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (window : U16) (ece_block newSack : Bool)
    (hcms : ColdMaskSound c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val)
    (huna_lo : seq.CYCLE.val ≤ c.incarnation.send.una.val)
    (huna_lt_max : c.incarnation.send.una.val < c.incarnation.send.max.val) (hmax_lim : c.incarnation.send.max.val ≤ seq.LIMIT.val)
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (rs : conn.Resend) (cg : congestion.Congestion) (ka : Bool)
      (ecn' : conn.EcnState) (sc : conn.SendCold) (cb : congestion.Cubic),
      arrive.Conn.duplicate iR iM eR eM c window ece_block newSack =
        ok { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.cold_mask := cm, incarnation.resend := rs, incarnation.congestion := cg,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.ecn := ecn', incarnation.send_cold := sc,
          incarnation.cc := { c.incarnation.cc with cubic := cb } } ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      ecn'.timer_hold = c.incarnation.ecn.timer_hold ∧
      sc.urgent = c.incarnation.send_cold.urgent ∧ sc.urgent_active = c.incarnation.send_cold.urgent_active ∧
      sc.path_mss = c.incarnation.send_cold.path_mss ∧
      sc.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      sc.ts_offset = c.incarnation.send_cold.ts_offset ∧
      (DuplicateFirstGuard c window →
        rs = conn.Resend.First ∧ ka = false ∧
        sc.rxt = c.incarnation.send.una ∧ sc.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg.recovery = congestion.Recovery.Fast ∧ cg.recover.val = c.incarnation.send.max.val - 1 ∧
        cg.mss = c.incarnation.congestion.mss ∧
        cg.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cg.cwnd.val ≤ cg.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cg.cwnd.val = dupCwnd c.settings.algorithm cg.ssthresh.val c.incarnation.congestion.mss.val))) ∧
      (¬ DuplicateFirstGuard c window → ka = c.incarnation.karn.active) ∧
      (DuplicateFirstGuard c window → PrevLossCap c = true → PreviousLossCapOutcome c cg) ∧
      cg.repair = c.congestion.repair ∧
      (¬ DuplicateFirstGuard c window →
        cg.recover = c.congestion.recover ∧ cg.recovery = c.congestion.recovery) ∧
      cg.mss = c.congestion.mss ∧
      (¬ DuplicateFirstGuard c window → c.congestion.recovery ≠ .Fast →
        rs = c.incarnation.resend ∧
        sc.timer_resent_end = c.incarnation.send_cold.timer_resent_end) ∧
      (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
        cg.mss.val ≤ cg.ssthresh.val ∧
        (c.congestion.mss.val ≤ c.congestion.cwnd.val → cg.mss.val ≤ cg.cwnd.val)) := by
  obtain ⟨segments, ep⟩ : ∃ segments : U64, TcpEffect.DuplicateEpCheck iR iM eR eM c
      { c with incarnation.send_cold.ep_seg_sent := segments } := by
    by_cases fast : c.incarnation.congestion.recovery = .Fast
    · obtain ⟨segments, ran⟩ := ep_round_check_total iR iM eR eM c false
      exact ⟨segments, .fast fast ran⟩
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, .not_fast fast⟩
  let rounded := { c with incarnation.send_cold.ep_seg_sent := segments }
  have roundedSound : ColdMaskSound rounded :=
    coldMaskSound_of_fields hcms rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl id rfl rfl id
  by_cases hsk : c.incarnation.has_rx_ack_window = true ∧ c.incarnation.last_rx_ack_window = window
  swap
  · have notFirst : ¬ DuplicateFirstGuard c window := fun guard => hsk ⟨guard.1, guard.2.1⟩
    have changed : c.incarnation.has_rx_ack_window = false ∨
        c.incarnation.last_rx_ack_window ≠ window := by
      cases heard : c.incarnation.has_rx_ack_window
      · exact .inl rfl
      · exact .inr fun same => hsk ⟨heard, same⟩
    have route : ∀ {row}, TcpEffect.DuplicateSackTail iR iM eR eM c.incarnation.congestion.recovery
        rounded row → arrive.Conn.duplicate iR iM eR eM c window ece_block newSack = ok row :=
      fun tail => TcpEffect.duplicate_of_run iR iM eR eM (.window_update ep changed tail)
    by_cases sack : c.incarnation.congestion.recovery = .Fast ∧ c.incarnation.congestion.repair = .Sack
    · obtain ⟨resend, cwnd, room, responded, _, _, floor⟩ :=
        sack_recovery_total_spec iR iM eR eM lwE rounded hsacked (Nat.le_of_lt huna_lt_max) hmax_lim hwf
      let final : conn.Conn B E := { rounded with
        incarnation.resend := resend
        incarnation.congestion.cwnd := cwnd
        incarnation.send_cold.room := room
        incarnation.send_cold.sack_resent := 0#u64 }
      have sound : ColdMaskSound final :=
        coldMaskSound_of_fields roundedSound rfl rfl rfl rfl rfl rfl id id rfl rfl rfl rfl rfl rfl id rfl rfl id
      exact ⟨final.incarnation.cold_mask, resend, final.incarnation.congestion,
        final.incarnation.karn.active, final.incarnation.ecn, final.incarnation.send_cold,
        final.incarnation.cc.cubic, route (.sack sack.1 sack.2 responded),
        hwf, rfl, sound, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, rfl, fun _ => ⟨rfl, rfl⟩, rfl,
        fun _ notFast => absurd sack.1 notFast,
        fun ss => ⟨ss, fun cw => (le_min cw ss).trans floor⟩⟩
    · exact ⟨rounded.incarnation.cold_mask, rounded.incarnation.resend, rounded.incarnation.congestion,
        rounded.incarnation.karn.active, rounded.incarnation.ecn, rounded.incarnation.send_cold,
        rounded.incarnation.cc.cubic, route (.keep (not_and_or.mp sack)), hwf, rfl, roundedSound,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun h => (notFirst h).elim, fun _ => rfl, fun h => (notFirst h).elim, rfl, fun _ => ⟨rfl, rfl⟩, rfl,
        (fun _ _ => ⟨rfl, rfl⟩), fun ss => ⟨ss, id⟩⟩
  · obtain ⟨fl, hfl, hflv⟩ := seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    have hflight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl := by rw [TcpEffect.Congestion.flight_eq]; exact hfl
    obtain ⟨limitedFlight, limitedRun, limitedValue⟩ :=
      seq_sub0_spec fl c.incarnation.send_cold.limited_sent
    obtain ⟨lossFlight, lossInput, firstLossValue⟩ : ∃ lossFlight,
        TcpEffect.DuplicateLossFlight rounded fl lossFlight ∧ (DuplicateFirstGuard c window →
          lossFlight.val = c.incarnation.send.max.val - c.incarnation.send.una.val -
            c.incarnation.send_cold.limited_sent.val) := by
      by_cases third : c.incarnation.congestion.recovery ≠ .Fast ∧
          c.incarnation.congestion.duplicate_acks = 2#u64
      · exact ⟨limitedFlight, .third third.1 third.2 limitedRun, fun _ => by rw [limitedValue, hflv]⟩
      · exact ⟨fl, .plain ((not_and_or.mp third).imp Classical.not_not.mp id),
          fun guard => absurd ⟨guard.2.2.1, UScalar.eq_of_val_eq guard.2.2.2.1⟩ third⟩
    have hdup : ∃ (cg1 : congestion.Congestion) (cb1 : congestion.Cubic) (res1 : conn.Resend),
        TcpEffect.DuplicateCc rounded lossFlight cg1 { cubic := cb1 } res1 ∧
        CongestionWf cg1 cb1 ∧
        (cg1.recovery = .Fast →
          res1 = conn.Resend.First ∨ c.incarnation.congestion.recovery = .Fast) ∧
        (cg1.recovery = .Timeout → c.incarnation.congestion.recovery = .Timeout) ∧
        (res1 = conn.Resend.First ↔ DupFirstGuard c.incarnation.congestion c.incarnation.send.una) ∧
        cg1.mss = c.incarnation.congestion.mss ∧ cg1.repair = c.congestion.repair ∧
        (res1 = conn.Resend.First →
          cg1.recovery = .Fast ∧ cg1.recover.val = c.incarnation.send.max.val - 1 ∧
          cg1.mss = c.incarnation.congestion.mss ∧ cg1.repair = c.incarnation.congestion.repair ∧
          cg1.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm) lossFlight.val c.incarnation.congestion.mss.val ∧
          cg1.cwnd.val = dupCwnd c.settings.algorithm cg1.ssthresh.val c.incarnation.congestion.mss.val) ∧
        (res1 ≠ conn.Resend.First →
          cg1.recover = c.congestion.recover ∧ cg1.recovery = c.congestion.recovery) ∧
        (res1 ≠ conn.Resend.First → cg1.ssthresh = c.congestion.ssthresh ∧
          min c.congestion.cwnd.val 1073725440 ≤ cg1.cwnd.val) := by
      have hrec_wf : ∀ r : U64,
          (r = c.incarnation.congestion.recover ∨ r.val = c.incarnation.send.max.val - 1) →
          seq.CYCLE.val ≤ r.val ∧ r.val < seq.LIMIT.val := by
        intro r hr
        rcases hr with rfl | hr
        · exact ⟨hwf.2.1, hwf.2.2⟩
        · omega
      cases halg : c.settings.algorithm with
      | Reno =>
        obtain ⟨cg1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst, recoveryKept, quietFloor⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
            c.incarnation.congestion lossFlight c.incarnation.send.una c.incarnation.send.max hwf.1
        exact ⟨cg1, c.incarnation.cc.cubic, res1, .reno halg hd,
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_raw, htimeout, hiff, hm1, hrep1,
          (fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, lossThreshold, Bool.false_eq_true, ↓reduceIte]),
          recoveryKept, quietFloor⟩
      | Cubic =>
        obtain ⟨cg1, cb1, res1, hd, hm1, hrec1, hrep1, hfast_raw, htimeout, hiff, hfirst, recoveryKept, quietFloor⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
            c.incarnation.congestion c.incarnation.cc.cubic lossFlight c.incarnation.send.una c.incarnation.send.max hwf.1
        exact ⟨cg1, _, res1, .cubic halg hd,
          ⟨by rw [hm1]; exact hwf.1, (hrec_wf _ hrec1).1, (hrec_wf _ hrec1).2⟩, hfast_raw, htimeout, hiff, hm1, hrep1,
          (fun h => by
            obtain ⟨a1, _, a3, a4, a5⟩ := hfirst h
            refine ⟨a1, a3, hm1, hrep1, ?_, a5⟩
            rw [a4]; simp only [isCubic, lossThresholdFor, ↓reduceIte, Nat.mul_comm lossFlight.val 7]),
          recoveryKept, quietFloor⟩
    obtain ⟨cg1, cb1, res1, hdup_ok, hwf1, hfast_imp, htimeout, hiff1, mssFirst, repairFirst, hfirst1,
      recoveryFirst, quietFloor⟩ := hdup
    have firstFloor (ss : c.congestion.mss.val ≤ c.congestion.ssthresh.val) :
        c.congestion.mss.val ≤ cg1.ssthresh.val ∧
        (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg1.cwnd.val) := by
      by_cases enters : res1 = .First
      · obtain ⟨_, _, _, _, threshold, window⟩ := hfirst1 enters
        have minimum : c.congestion.mss.val ≤ cg1.ssthresh.val := by
          rw [threshold]
          change c.incarnation.congestion.mss.val ≤ _
          cases isCubic c.settings.algorithm <;> simp [lossThresholdFor, lossThreshold] <;> omega
        refine ⟨minimum, fun _ => ?_⟩
        rw [window]
        change c.incarnation.congestion.mss.val ≤ _
        have maxMss := hwf.1
        cases c.settings.algorithm <;> simp only [dupCwnd] <;> omega
      · obtain ⟨threshold, window⟩ := quietFloor enters
        have maxMss : c.congestion.mss.val ≤ 65535 := hwf.1
        exact ⟨threshold ▸ ss, fun cw => (le_min cw (by omega)).trans window⟩
    have hcg2 : ∃ cg2 : congestion.Congestion,
        TcpEffect.duplicateCapCongestion rounded ece_block cg1 = cg2 ∧
        cg2.mss = cg1.mss ∧ cg2.recover = cg1.recover ∧ cg2.recovery = cg1.recovery ∧ cg2.repair = cg1.repair ∧
        cg2.ssthresh.val ≤ cg1.ssthresh.val ∧
        (ece_block = true → cg2.cwnd.val ≤ c.incarnation.congestion.cwnd.val) ∧
        (ece_block = false → cg2 = cg1) ∧
        (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
          c.congestion.mss.val ≤ cg2.ssthresh.val ∧
          (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg2.cwnd.val)) := by
      cases ece_block with
      | false => exact ⟨cg1, rfl, rfl, rfl, rfl, rfl, le_refl _, (fun h => by cases h), (fun _ => rfl), firstFloor⟩
      | true =>
        have cwnd := TcpEffect.lesser_val cg1.cwnd c.incarnation.congestion.cwnd
        have threshold := TcpEffect.lesser_val cg1.ssthresh c.incarnation.congestion.ssthresh
        refine ⟨_, rfl, rfl, rfl, rfl, rfl, threshold.trans_le (Nat.min_le_left _ _),
          (fun _ => cwnd.trans_le (Nat.min_le_right _ _)), (fun h => by cases h), ?_⟩
        intro ss
        obtain ⟨least, window⟩ := firstFloor ss
        exact ⟨threshold ▸ le_min least ss, fun cw => cwnd ▸ le_min (window cw) cw⟩
    obtain ⟨cg2, hcg2_ok, hm2, hrec2, hrcy2, hrep2, hss2, hece2, hnece2, secondFloor⟩ := hcg2
    have hwf2 : CongestionWf cg2 cb1 :=
      ⟨by rw [hm2]; exact hwf1.1, by rw [hrec2]; exact hwf1.2.1, by rw [hrec2]; exact hwf1.2.2⟩
    let counted := { rounded with
      incarnation.congestion := cg2, incarnation.cc := { cubic := cb1 } }
    have limitedSend : ∃ (mask : U8) (cold : conn.SendCold),
        TcpEffect.DuplicateLimited iR iM eR eM rounded ece_block newSack cg2 { cubic := cb1 }
          { counted with incarnation.cold_mask := mask, incarnation.send_cold := cold } ∧
        (mask.val &&& conn.COLD_TX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ∧
        (mask.val &&& conn.COLD_RX.val) = (c.incarnation.cold_mask.val &&& conn.COLD_RX.val) ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        cold.urgent = c.incarnation.send_cold.urgent ∧
        cold.urgent_active = c.incarnation.send_cold.urgent_active ∧
        cold.rxt = c.incarnation.send_cold.rxt ∧ cold.path_mss = c.incarnation.send_cold.path_mss ∧
        cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
        cold.prev_loss_start = c.incarnation.send_cold.prev_loss_start ∧
        cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
        cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧ cold.ts_offset = c.incarnation.send_cold.ts_offset ∧
        cold.timer_resent_end = c.incarnation.send_cold.timer_resent_end ∧
        cold.sack_dups = c.incarnation.send_cold.sack_dups := by
      by_cases clear : 3#u64 ≤ cg2.duplicate_acks
      · exact ⟨c.incarnation.cold_mask, { counted.incarnation.send_cold with limited_credit := 0#u8 },
          .end_credit clear (conn.Conn.end_limited_credit_eq iR iM eR eM counted),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have few : cg2.duplicate_acks < 3#u64 := Nat.lt_of_not_le clear
        obtain ⟨bytes, unsentRun, _⟩ :=
          TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec iR iM eR eM counted
        by_cases grant : TcpEffect.DuplicateLimitedGrantCond rounded ece_block newSack cg2 bytes
        · obtain ⟨mask, credit, creditRun, tx, rx, deferred⟩ :=
            limited_credit_total c.incarnation.cold_mask c.incarnation.send_cold.limited_credit true
              (fun _ => grant.2.2.2.2.1)
          simp only [↓reduceIte] at creditRun
          obtain ⟨next, added, creditRun⟩ := TcpLayerScoreboard.bind_ok_inv creditRun
          simp only [lift, bind_ok] at creditRun
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj creditRun)
          exact ⟨_, { counted.incarnation.send_cold with limited_credit := next },
            .grant few unsentRun grant added,
            tx, rx, deferred, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨c.incarnation.cold_mask, { counted.incarnation.send_cold with
              limited_credit := TcpEffect.duplicateKeptCredit rounded newSack },
            .no_grant few unsentRun grant,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨limitMask, limitCold, limitRun, limitTx, limitRx, limitDeferred,
      limitUrgent, limitActive, limitRxt, limitMss, limitLossEnd, limitLossStart,
      limitBytesAt, limitBytes, limitOffset, limitTre, limitSackDups⟩ := limitedSend
    let limited := { counted with
      incarnation.cold_mask := limitMask, incarnation.send_cold := limitCold }
    let loaded := { limited with
      incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64,
      incarnation.send_cold.sack_dups := 0#u8 }
    have maskedSound : ColdMaskSound { c with incarnation.cold_mask := limitMask } := by
      constructor
      · intro tx
        change (limitMask.val &&& conn.COLD_TX.val) ≠ 0
        rw [limitTx]
        exact hcms.1 tx
      · intro rx
        change (limitMask.val &&& conn.COLD_RX.val) ≠ 0
        rw [limitRx]
        exact hcms.2 rx
    have hs1 : ∃ (cm1 : U8) (rs1 : conn.Resend) (cg3 : congestion.Congestion) (ka1 : Bool)
        (ecn1 : conn.EcnState) (sc1 : conn.SendCold),
        TcpEffect.DuplicateResend iR iM eR eM rounded limited fl ece_block res1 { c with
          incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
          incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } } ∧
        CongestionWf cg3 cb1 ∧
        (cm1.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { c with
          incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
          incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } } ∧
        ecn1.enabled = c.incarnation.ecn.enabled ∧ ecn1.ece_owed = c.incarnation.ecn.ece_owed ∧ ecn1.timer_hold = c.incarnation.ecn.timer_hold ∧
        sc1.urgent = c.incarnation.send_cold.urgent ∧ sc1.urgent_active = c.incarnation.send_cold.urgent_active ∧
        sc1.path_mss = c.incarnation.send_cold.path_mss ∧
        sc1.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc1.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
        sc1.ts_offset = c.incarnation.send_cold.ts_offset ∧
        (res1 = conn.Resend.First →
          rs1 = conn.Resend.First ∧ ka1 = false ∧ sc1.rxt = c.incarnation.send.una ∧ sc1.loss_flight = fl ∧
          cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
          cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
          (ece_block = false → (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val)) ∧
          (ece_block = true → cg3.cwnd.val ≤ cg3.ssthresh.val + 3 * cg2.mss.val) ∧
          (ece_block = false → PrevLossCap c = false → cg3 = cg2) ∧
          (PrevLossCap c = true → PreviousLossCapOutcome c cg3)) ∧
        (res1 ≠ conn.Resend.First → ka1 = c.incarnation.karn.active ∧ cg3 = cg2) ∧
        (res1 ≠ conn.Resend.First → rs1 = c.incarnation.resend ∧
          sc1.timer_resent_end = c.incarnation.send_cold.timer_resent_end) ∧
        (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
          c.congestion.mss.val ≤ cg3.ssthresh.val ∧
          (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg3.cwnd.val)) := by
      cases hres1 : res1 with
      | No | Lost =>
        have hfast_was : (match cg2.recovery with | .Fast => true | _ => false) = true →
            (match c.incarnation.congestion.recovery with | .Fast => true | _ => false) = true := by
          intro h
          have fast : cg2.recovery = .Fast := by
            cases r : cg2.recovery <;> simp [r] at h; rfl
          rcases hfast_imp (hrcy2.symm.trans fast) with h1 | h2
          · rw [hres1] at h1; cases h1
          · rw [h2]
        have hsound : ColdMaskSound limited :=
          coldMaskSound_of_fields maskedSound rfl rfl rfl rfl limitActive limitLossEnd
            hfast_was (fun h => htimeout (hrcy2 ▸ h)) rfl rfl rfl rfl rfl rfl id rfl rfl
            (by rw [limitSackDups]; exact id)
        exact ⟨limitMask, c.incarnation.resend, cg2, c.incarnation.karn.active, c.incarnation.ecn, limitCold, .keep nofun,
          hwf2, limitDeferred, hsound, rfl, rfl, rfl, limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset,
          (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), (fun _ => ⟨rfl, limitTre⟩), secondFloor⟩
      | First =>
        have notFast : c.incarnation.congestion.recovery ≠ .Fast := (hiff1.mp hres1).1
        obtain ⟨clearMask, clearCold, clearRun, -, -, clearDeferred, clearFrame⟩ :=
          clear_limited_transmit_total iR iM eR eM limited
        -- Fast retransmit clears Limited Transmit first; the facts read below
        -- are of the cleared row.
        have limitDeferred := clearDeferred.trans limitDeferred
        have limitUrgent : clearCold.urgent = c.incarnation.send_cold.urgent :=
          (congrArg conn.SendCold.urgent clearFrame).trans limitUrgent
        have limitActive : clearCold.urgent_active = c.incarnation.send_cold.urgent_active :=
          (congrArg conn.SendCold.urgent_active clearFrame).trans limitActive
        have limitMss : clearCold.path_mss = c.incarnation.send_cold.path_mss :=
          (congrArg conn.SendCold.path_mss clearFrame).trans limitMss
        have limitBytesAt : clearCold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at :=
          (congrArg conn.SendCold.ts_bytes_at clearFrame).trans limitBytesAt
        have limitBytes : clearCold.ts_bytes = c.incarnation.send_cold.ts_bytes :=
          (congrArg conn.SendCold.ts_bytes clearFrame).trans limitBytes
        have limitOffset : clearCold.ts_offset = c.incarnation.send_cold.ts_offset :=
          (congrArg conn.SendCold.ts_offset clearFrame).trans limitOffset
        have limitLossEnd : clearCold.prev_loss_end = c.incarnation.send_cold.prev_loss_end :=
          (congrArg conn.SendCold.prev_loss_end clearFrame).trans limitLossEnd
        have limitLossStart : clearCold.prev_loss_start = c.incarnation.send_cold.prev_loss_start :=
          (congrArg conn.SendCold.prev_loss_start clearFrame).trans limitLossStart
        clear clearFrame
        let limited := { counted with
          incarnation.cold_mask := clearMask, incarnation.send_cold := clearCold }
        let loaded := { limited with
          incarnation.send_cold.loss_flight := fl, incarnation.send_cold.sack_resent := 0#u64,
          incarnation.send_cold.sack_dups := 0#u8 }
        let base2 := loaded
        have hs2 : ∃ sc2 : conn.SendCold,
            arrive.Conn.init_recovery_budget iR iM eR eM base2 fl c.incarnation.send.una c.incarnation.send.max =
            ok { base2 with incarnation.send_cold := sc2 } ∧
            sc2.urgent = c.incarnation.send_cold.urgent ∧ sc2.urgent_active = c.incarnation.send_cold.urgent_active ∧
            sc2.path_mss = c.incarnation.send_cold.path_mss ∧
            sc2.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧ sc2.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
            sc2.ts_offset = c.incarnation.send_cold.ts_offset ∧
            sc2.loss_flight = fl ∧ sc2.prev_loss_end = c.incarnation.send_cold.prev_loss_end ∧
            sc2.prev_loss_start = c.incarnation.send_cold.prev_loss_start := by
          obtain ⟨bud, hbud⟩ := init_recovery_budget_total_spec iR iM eR eM base2 fl c.incarnation.send.una c.incarnation.send.max
          exact ⟨{ base2.incarnation.send_cold with ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet },
            hbud, limitUrgent, limitActive, limitMss, limitBytesAt, limitBytes, limitOffset, rfl, limitLossEnd, limitLossStart⟩
        obtain ⟨sc2, hs2_ok, hu2, hua2, hpm2, htba2, htb2, hto2, hlfB, hplE2, hplS2⟩ := hs2
        let self2 : conn.Conn B E := { base2 with incarnation.send_cold := sc2 }
        have hc3 : ∃ cg3 : congestion.Congestion,
            arrive.Conn.cap_successive_loss iR iM eR eM self2 c.incarnation.send.una
               c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh =
              ok { self2 with incarnation.congestion := cg3 } ∧ CongestionWf cg3 cb1 ∧
            cg3.recovery = cg2.recovery ∧ cg3.recover = cg2.recover ∧ cg3.mss = cg2.mss ∧
            cg3.repair = cg2.repair ∧ cg3.ssthresh.val ≤ cg2.ssthresh.val ∧
            (cg3 = cg2 ∨ cg3.cwnd.val ≤ cg3.ssthresh.val) ∧
            (PrevLossCap c = false → cg3 = cg2) ∧
            (PrevLossCap c = true → PreviousLossCapOutcome c cg3) ∧
            (c.congestion.mss.val ≤ c.congestion.ssthresh.val →
              c.congestion.mss.val ≤ cg3.ssthresh.val ∧
              (c.congestion.mss.val ≤ c.congestion.cwnd.val → c.congestion.mss.val ≤ cg3.cwnd.val)) := by
          obtain ⟨out, run⟩ := TcpEffect.cap_successive_loss_exists iR iM eR eM self2
            c.incarnation.send.una c.incarnation.congestion.cwnd c.incarnation.congestion.ssthresh
            (by change 2 * cg2.mss.val ≤ _; have := hwf2.1; scalar_tac)
          obtain ⟨off, on⟩ := TcpEffect.cap_successive_loss_values iR iM eR eM run
          have cap : PrevLossCap c = true ↔
              TcpEffect.InLossWindow self2 c.incarnation.send.una := by
            simp [PrevLossCap, TcpEffect.InLossWindow, self2, hplE2, hplS2, and_assoc]
          by_cases within : PrevLossCap c = true
          · obtain ⟨ssVal, cwVal⟩ := on (cap.mp within)
            obtain ⟨cw, ss, rfl⟩ := TcpEffect.cap_successive_loss_writes iR iM eR eM run
            change ss.val = min cg2.ssthresh.val
              (max (c.incarnation.congestion.ssthresh.val - 1) (2 * cg2.mss.val)) at ssVal
            change cw.val = min ss.val (TcpEffect.lossCeiling c.settings.algorithm
              cg2.mss.val c.incarnation.congestion.cwnd.val) at cwVal
            refine ⟨{ cg2 with cwnd := cw, ssthresh := ss }, run, hwf2, rfl, rfl, rfl, rfl,
              by show ss.val ≤ cg2.ssthresh.val; rw [ssVal]; exact Nat.min_le_left _ _,
              Or.inr (by show cw.val ≤ ss.val; rw [cwVal]; exact Nat.min_le_left _ _),
              (fun h => absurd (within.symm.trans h) (by decide)), ?_, ?_⟩
            · intro _
              dsimp only [PreviousLossCapOutcome]
              refine ⟨?_, ?_, ?_⟩
              · rw [cwVal]
                refine (Nat.min_le_right _ _).trans ?_
                cases c.settings.algorithm <;> dsimp only [TcpEffect.lossCeiling]
                · omega
                · split_ifs <;> omega
              · rw [ssVal]; exact Nat.min_le_right _ _
              · rw [cwVal]
                cases c.settings.algorithm with
                | Reno =>
                  simp only [isCubic, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.min_le_right _ _
                | Cubic => simp only [isCubic, ↓reduceIte]; exact Nat.min_le_left _ _
            · intro start
              change c.congestion.mss.val ≤ ss.val ∧ (_ → c.congestion.mss.val ≤ cw.val)
              have mssEq : cg2.mss.val = c.congestion.mss.val := by rw [hm2, mssFirst]
              have floor : c.congestion.mss.val ≤ ss.val := by
                rw [ssVal, mssEq]
                refine le_min (secondFloor start).1 ?_
                exact (by omega : c.congestion.mss.val ≤ 2 * c.congestion.mss.val).trans
                  (Nat.le_max_right _ _)
              refine ⟨floor, fun large => ?_⟩
              rw [cwVal, mssEq]
              refine le_min floor ?_
              change c.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val at large
              cases c.settings.algorithm
              · exact Nat.le_max_right _ _
              · dsimp only [TcpEffect.lossCeiling]
                split_ifs <;> omega
          · have same := off (fun inside => within (cap.mpr inside))
            exact ⟨cg2, run.trans (congrArg ok same), hwf2, rfl, rfl, rfl, rfl, le_refl _,
              Or.inl rfl, (fun _ => rfl), (fun h => absurd h within), secondFloor⟩
        obtain ⟨cg3, hc3_ok, hwf3, hrcy3, hrcv3, hm3, hrep3, hss3, hcw3, hcap3, hcapBounds, capFloor⟩ := hc3
        let self3 : conn.Conn B E := { self2 with incarnation.congestion := cg3 }
        have hc4 : ∃ cg4 : congestion.Congestion,
            TcpEffect.DuplicateEceCwnd self3 ece_block { self3 with incarnation.congestion := cg4 } ∧
            cg4 = { cg3 with cwnd := cg4.cwnd } ∧ cg4.cwnd.val ≤ cg3.cwnd.val ∧
            (ece_block = false → cg4 = cg3) ∧
            (ece_block = true → cg4.cwnd.val ≤ cg3.ssthresh.val + 3 * cg3.mss.val) ∧
            min cg3.cwnd.val cg3.ssthresh.val ≤ cg4.cwnd.val := by
          cases ece_block with
          | false => exact ⟨cg3, .plain rfl, rfl, le_refl _, (fun _ => rfl), (fun h => by cases h), Nat.min_le_left _ _⟩
          | true =>
            have h3v : (3#u64).val = 3 := rfl
            obtain ⟨i, hi, hiv⟩ := ok_of_spec
              (UScalar.mul_spec (x := 3#u64) (y := cg3.mss) (by rw [u64_max_eq, h3v]; have := hwf3.1; omega))
            let i2 := TcpEffect.lesser cg3.cwnd (core.num.U64.saturating_add cg3.ssthresh i)
            have hi2v := TcpEffect.lesser_val cg3.cwnd (core.num.U64.saturating_add cg3.ssthresh i)
            change i2.val = _ at hi2v
            have hsat := core.num.U64.saturating_add_val_eq cg3.ssthresh i
            refine ⟨{ cg3 with cwnd := i2 }, .ece rfl hi, rfl, by show i2.val ≤ cg3.cwnd.val; rw [hi2v]; omega,
              (fun h => by cases h), (fun _ => ?_), ?_⟩
            · show i2.val ≤ cg3.ssthresh.val + 3 * cg3.mss.val
              have hi3 : i.val = 3 * cg3.mss.val := by rw [hiv, h3v]
              rw [hi2v, hsat]
              omega
            · change min cg3.cwnd.val cg3.ssthresh.val ≤ i2.val
              rw [hi2v, hsat]
              have bound : cg3.ssthresh.val ≤ UScalar.max .U64 := by scalar_tac
              omega
        obtain ⟨cg4, hc4_ok, hcg4, hcw4, hnece4, hece4, clampFloor⟩ := hc4
        have hrcy4 : cg4.recovery = cg3.recovery := by rw [hcg4]
        have hrcv4 : cg4.recover = cg3.recover := by rw [hcg4]
        have hm4 : cg4.mss = cg3.mss := by rw [hcg4]
        have hrep4 : cg4.repair = cg3.repair := by rw [hcg4]
        have hss4 : cg4.ssthresh = cg3.ssthresh := by rw [hcg4]
        have hwf4 : CongestionWf cg4 cb1 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [hm4]; exact hwf3.1
          · rw [hrcv4]; exact hwf3.2.1
          · rw [hrcv4]; exact hwf3.2.2
        let ecn1 : conn.EcnState := TcpEffect.duplicateEcnState c
        let c_pre : conn.Conn B E := { limited with
          incarnation.resend := conn.Resend.First, incarnation.congestion := cg4,
          incarnation.karn := { c.incarnation.karn with active := false }, incarnation.ecn := ecn1,
          incarnation.send_cold := { sc2 with rxt := c.incarnation.send.una },
          incarnation.cc := { c.incarnation.cc with cubic := cb1 } }
        obtain ⟨cm1, hcm1, hdef1, hsound1⟩ := refresh_cold_mask_spec iR iM eR eM c_pre
        refine ⟨cm1, conn.Resend.First, cg4, false, ecn1, { sc2 with rxt := c.incarnation.send.una },
          .first rfl clearRun (.enter notFast hs2_ok hc3_ok) hc4_ok hcm1,
          hwf4, hdef1.trans limitDeferred, hsound1,
          by dsimp only [ecn1, TcpEffect.duplicateEcnState]; cases c.incarnation.agreed.ecn <;> rfl,
          by dsimp only [ecn1, TcpEffect.duplicateEcnState]; cases c.incarnation.agreed.ecn <;> rfl,
          by dsimp only [ecn1, TcpEffect.duplicateEcnState]; cases c.incarnation.agreed.ecn <;> rfl,
          hu2, hua2, hpm2, htba2, htb2, hto2,
          fun _ => ⟨rfl, rfl, rfl, hlfB, hrcy4.trans hrcy3, hrcv4.trans hrcv3,
            hm4.trans hm3, hrep4.trans hrep3, by rw [hss4]; exact hss3,
            fun hec => by rw [hnece4 hec]; exact hcw3,
            fun hec => by have := hece4 hec; rw [hss4, ← hm3]; exact this,
            fun hec hcap => by rw [hnece4 hec]; exact hcap3 hcap,
            fun hcap => by
              have outcome := hcapBounds hcap
              dsimp only [PreviousLossCapOutcome] at outcome ⊢
              rw [hm4, hss4]
              exact ⟨hcw4.trans outcome.1, outcome.2.1, hcw4.trans outcome.2.2⟩⟩,
          (fun h => absurd rfl h), (fun h => absurd rfl h), ?floor⟩
        case floor =>
          intro ss
          obtain ⟨threshold, window⟩ := capFloor ss
          exact ⟨hss4 ▸ threshold, fun cw => (le_min (window cw) threshold).trans clampFloor⟩
    obtain ⟨cm1, rs1, cg3, ka1, ecn1, sc1, hs1_ok, hwf3, hdef1, hsound1,
      he1, he2, he3, hu1, hua1, hpm1, htba1, htb1, hto1, hs1F, hs1N, hs1R, duplicateFloor⟩ := hs1
    have repairThird : cg3.repair = cg2.repair := by
      by_cases first : res1 = .First
      · obtain ⟨_, _, _, _, _, _, _, repair, _⟩ := hs1F first
        exact repair
      · rw [(hs1N first).2]
    have mssThird : cg3.mss = cg2.mss := by
      by_cases first : res1 = .First
      · obtain ⟨_, _, _, _, _, _, mss, _⟩ := hs1F first
        exact mss
      · rw [(hs1N first).2]
    let self1 : conn.Conn B E := { c with
      incarnation.cold_mask := cm1, incarnation.resend := rs1, incarnation.congestion := cg3,
      incarnation.karn := { c.incarnation.karn with active := ka1 }, incarnation.ecn := ecn1, incarnation.send_cold := sc1,
      incarnation.cc := { c.incarnation.cc with cubic := cb1 } }
    have hfin : ∃ (rs2 : conn.Resend) (cw2 : U64) (sc2 : conn.SendCold),
        TcpEffect.DuplicateSackTail iR iM eR eM self1.incarnation.congestion.recovery self1
          { self1 with incarnation.resend := rs2, incarnation.congestion := { cg3 with cwnd := cw2 }, incarnation.send_cold := sc2 } ∧
        sc2.urgent = sc1.urgent ∧ sc2.urgent_active = sc1.urgent_active ∧
        sc2.prev_loss_end = sc1.prev_loss_end ∧
        sc2.path_mss = sc1.path_mss ∧
        sc2.ts_bytes_at = sc1.ts_bytes_at ∧ sc2.ts_bytes = sc1.ts_bytes ∧
        sc2.ts_offset = sc1.ts_offset ∧
        sc2.rxt = sc1.rxt ∧ sc2.loss_flight = sc1.loss_flight ∧ sc2.sack_dups = sc1.sack_dups ∧
        cw2.val ≤ cg3.cwnd.val ∧
        (cg3.repair = congestion.Repair.Partial → cw2 = cg3.cwnd) ∧
        (rs1 = conn.Resend.First → rs2 = conn.Resend.First) ∧
        (cg3.recovery ≠ .Fast → rs2 = rs1 ∧ sc2 = sc1) ∧
        min cg3.cwnd.val cg3.ssthresh.val ≤ cw2.val := by
      by_cases sack : cg3.recovery = .Fast ∧ cg3.repair = .Sack
      · obtain ⟨rs2, cw', rm', hsr, hcwle, hrsF, floor⟩ :=
          sack_recovery_total_spec iR iM eR eM lwE self1 hsacked (by dsimp only [self1]; omega) hmax_lim hwf3
        exact ⟨rs2, cw', { sc1 with room := rm', sack_resent := 0#u64 }, .sack sack.1 sack.2 hsr,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcwle,
          (fun h => nomatch sack.2.symm.trans h), hrsF, (fun h => absurd sack.1 h), floor⟩
      · exact ⟨rs1, cg3.cwnd, sc1, .keep (not_and_or.mp sack), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          le_refl _, (fun _ => rfl), id, (fun _ => ⟨rfl, rfl⟩), Nat.min_le_left _ _⟩
    obtain ⟨rs2, cw2, sc2, hfin_ok, hu2, hua2, hple2, hpm2, htba2, htb2, hto2,
      hrxt2, hlf2, hsd2, hcwF, hrepF, hrsF, hrsN, sackFloor⟩ := hfin
    have noFirst (guard : ¬ DuplicateFirstGuard c window) : res1 ≠ conn.Resend.First :=
      fun first => guard ⟨hsk.1, hsk.2, hiff1.mp first⟩
    have hNG (guard : ¬ DuplicateFirstGuard c window) : ka1 = c.incarnation.karn.active :=
      (hs1N (noFirst guard)).1
    have recoveryKept (guard : ¬ DuplicateFirstGuard c window) :
        cg3.recover = c.congestion.recover ∧ cg3.recovery = c.congestion.recovery := by
      rw [(hs1N (noFirst guard)).2, hrec2, hrcy2]
      exact recoveryFirst (noFirst guard)
    have hG : DuplicateFirstGuard c window →
        rs2 = conn.Resend.First ∧ ka1 = false ∧
        sc2.rxt = c.incarnation.send.una ∧ sc2.loss_flight.val = c.incarnation.send.max.val - c.incarnation.send.una.val ∧
        cg3.recovery = congestion.Recovery.Fast ∧ cg3.recover.val = c.incarnation.send.max.val - 1 ∧
        cg3.mss = c.incarnation.congestion.mss ∧
        cg3.ssthresh.val ≤ lossThresholdFor (isCubic c.settings.algorithm)
          (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
        cw2.val ≤ cg3.ssthresh.val + 3 * c.incarnation.congestion.mss.val ∧
        (ece_block = false → PrevLossCap c = false →
          cg3.ssthresh.val = lossThresholdFor (isCubic c.settings.algorithm)
            (c.incarnation.send.max.val - c.incarnation.send.una.val - c.incarnation.send_cold.limited_sent.val)
            c.incarnation.congestion.mss.val ∧
          (c.incarnation.congestion.repair = congestion.Repair.Partial →
            cw2.val = dupCwnd c.settings.algorithm cg3.ssthresh.val c.incarnation.congestion.mss.val)) := by
      intro hg
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      obtain ⟨hr1, hk1, hrxt1, hlf1, hrcy3', hrcv3', hm3', hrep3', hss3', hcw3, hcw3', hcap3', _⟩ := hs1F hres
      obtain ⟨hrc1, hrv1, hmm1, hrp1, hss1, hcw1⟩ := hfirst1 hres
      rw [firstLossValue hg] at hss1
      have hcwle := hcwF
      refine ⟨hrsF hr1, hk1, hrxt2.trans hrxt1, by rw [hlf2, hlf1, hflv],
        by rw [hrcy3', hrcy2, hrc1], by rw [hrcv3', hrec2, hrv1], hm3'.trans (hm2.trans hmm1),
        by rw [← hss1]; omega, ?_, ?_⟩
      · cases hec : ece_block with
        | true =>
          have hle := hcw3' hec
          rw [hm2, hmm1] at hle
          omega
        | false =>
          rcases hcw3 hec with heq | hle
          · have hcweq : cg3.cwnd.val = cg2.cwnd.val := by rw [heq]
            have hsseq : cg3.ssthresh.val = cg2.ssthresh.val := by rw [heq]
            have h21 := hnece2 hec
            have hcw21 : cg2.cwnd.val = cg1.cwnd.val := by rw [h21]
            have hss21 : cg2.ssthresh.val = cg1.ssthresh.val := by rw [h21]
            have := dupCwnd_le c.settings.algorithm cg1.ssthresh.val c.incarnation.congestion.mss.val
            rw [hcw1] at hcw21; omega
          · omega
      · intro hec hcap
        have h32 := hcap3' hec hcap
        have h21 := hnece2 hec
        refine ⟨by rw [h32, h21, hss1], fun hrp => ?_⟩
        have hrep3p : cg3.repair = congestion.Repair.Partial := by rw [hrep3', hrep2, hrp1, hrp]
        rw [hrepF hrep3p, h32, h21]
        exact hcw1
    have hsound2 : ColdMaskSound { c with
        incarnation.cold_mask := cm1, incarnation.resend := rs2,
        incarnation.congestion := { cg3 with cwnd := cw2 }, incarnation.karn := { c.incarnation.karn with active := ka1 },
        incarnation.ecn := ecn1, incarnation.send_cold := sc2, incarnation.cc := { c.incarnation.cc with cubic := cb1 } } :=
      coldMaskSound_of_fields hsound1 rfl rfl rfl rfl hua2 hple2
        id id rfl rfl rfl rfl rfl rfl id rfl rfl (by rw [hsd2]; exact id)
    refine ⟨cm1, rs2, { cg3 with cwnd := cw2 }, ka1, ecn1, sc2, cb1, ?run,
      hwf3, hdef1, hsound2, he1, he2, he3,
      hu2.trans hu1, hua2.trans hua1, hpm2.trans hpm1, htba2.trans htba1, htb2.trans htb1, hto2.trans hto1,
      hG, hNG, ?caps, repairThird.trans (hrep2.trans repairFirst), recoveryKept,
      mssThird.trans (hm2.trans mssFirst), ?frame, ?floor⟩
    case floor =>
      intro ss
      obtain ⟨threshold, window⟩ := duplicateFloor ss
      change cg3.mss.val ≤ cg3.ssthresh.val ∧ (_ → cg3.mss.val ≤ cw2.val)
      rw [mssThird, hm2, mssFirst]
      exact ⟨threshold, fun cw => (le_min (window cw) threshold).trans sackFloor⟩
    case frame =>
      intro guard notFast
      have kept := recoveryKept guard
      obtain ⟨e1, e2⟩ := hrsN (by rw [kept.2]; exact notFast)
      obtain ⟨e3, e4⟩ := hs1R (noFirst guard)
      exact ⟨e1.trans e3, (congrArg conn.SendCold.timer_resent_end e2).trans e4⟩
    case caps =>
      intro hg hcap
      have hres : res1 = conn.Resend.First := hiff1.mpr hg.2.2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, caps⟩ := hs1F hres
      obtain ⟨hcw, hss, hbound⟩ := caps hcap
      have hcwle := hcwF
      dsimp only [PreviousLossCapOutcome] at hcw hss hbound ⊢
      exact ⟨hcwle.trans hcw, hss, hcwle.trans hbound⟩
    case run =>
      exact TcpEffect.duplicate_of_run iR iM eR eM (.duplicate ep hsk.1 hsk.2 hflight lossInput hdup_ok
        (by rw [hcg2_ok]; exact limitRun) hs1_ok hfin_ok)

end ConnUna

#print axioms TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec

end TcpLayerTopCloseArriveUnaSpec
