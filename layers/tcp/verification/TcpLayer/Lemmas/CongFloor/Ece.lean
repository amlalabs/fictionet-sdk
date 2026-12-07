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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Congestion.Flight
import TcpLayer.Effect.Congestion.CubicOnEce
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Arrive.HandleEce

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Lower bounds of the ECN-Echo cut (`TcpLayerTopCongFloorEce`)

`handle_ece` (arrive.rs) keeps cwnd and ssthresh at least SMSS when they were (RFC 3168
section 6.1.2: "the value of the congestion window is bounded below by a value of one MSS"):
`handle_ece_floor_spec` is `handle_ece_total_frame_spec` with that conjunct. -/

namespace TcpLayerTopCongFloor

open TcpLayerArrive (ok_inj bind_ok_inv) in
/-- CUBIC's ECN-Echo cut leaves cwnd and ssthresh at least SMSS (RFC 9438 section 4.6:
`cwnd >= 1 * SMSS`, `ssthresh >= 2 * SMSS`). -/
theorem cubic_on_ece_floor {c d : congestion.Congestion} {cb db : congestion.Cubic} {flight : U64}
    (h : congestion.cubic_on_ece c cb flight = ok (d, db)) :
    c.mss.val ≤ d.cwnd.val ∧ c.mss.val ≤ d.ssthresh.val ∧ d.mss = c.mss := by
  rcases (TcpEffect.Congestion.cubic_on_ece_effect _ _ _ _).mp h with @⟨_, i5, i4, i6, _, double, hi4, hi6⟩
  have e4 := TcpEffect.max64_val hi4
  have e6 := TcpEffect.max64_val hi6
  have h5 : c.mss.val ≤ i5.val := by omega
  exact ⟨by show c.mss.val ≤ i4.val; omega, by show c.mss.val ≤ i6.val; omega, rfl⟩

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Total spec for `arrive.Conn.handle_ece`, exposing the exact struct-update shape
and preserving `CongestionWf`, `COLD_DEFERRED`, `ColdMaskSound`, and timer wake. The
retransmission timer is kept or armed at now + RTO (saturating). An already
finite timer can only be extended. -/
theorem handle_ece_floor_spec (c : conn.Conn B E) (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (tm : conn.Timers) (cg : congestion.Congestion)
      (ecn' : conn.EcnState) (cb : congestion.Cubic),
      let c' : conn.Conn B E :=
        { c with
          incarnation.cold_mask := cm, incarnation.timers := tm, incarnation.congestion := cg,
          incarnation.ecn := ecn', incarnation.cc := { c.incarnation.cc with cubic := cb } }
      arrive.Conn.handle_ece iR iM eR eM c = ok c' ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (ColdMaskSound c → ColdMaskSound c') ∧
      tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      (tm.retransmit = c.incarnation.timers.retransmit ∨
       tm.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)) ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.incarnation.timers) ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
        c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) ∧ EceAckFrame c.incarnation.congestion cg ∧
      (c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val →
        c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.ssthresh.val →
        c.incarnation.congestion.mss.val ≤ cg.cwnd.val ∧
          c.incarnation.congestion.mss.val ≤ cg.ssthresh.val) := by
  have hmss : c.incarnation.congestion.mss.val ≤ 65535 := hwf.1
  have hde := TcpLayerTier1.eceDataEnd_read c.incarnation.send
  by_cases hguard : (((c.incarnation.send.una = c.incarnation.send.iss) || (c.incarnation.send.una < c.incarnation.ecn.reduced_until)) || (TcpLayerTier1.eceDataEnd c.incarnation.send <= c.incarnation.ecn.reduced_until)) = true
  · exact ⟨c.incarnation.cold_mask, c.incarnation.timers, c.incarnation.congestion, c.incarnation.ecn, c.incarnation.cc.cubic,
      (TcpEffect.handle_ece_effect iR iM eR eM c c).mpr
        (.guarded hde (by simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hguard)),
      hwf, rfl, id, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
      fun _ => Nat.le_refl _, TcpLayerTopCloseArriveAckSpec.EceAckFrame.refl _, fun a b => ⟨a, b⟩⟩
  · have hguard_not :
        ¬ (c.incarnation.send.una = c.incarnation.send.iss ∨
          c.incarnation.send.una < c.incarnation.ecn.reduced_until ∨
          TcpLayerTier1.eceDataEnd c.incarnation.send ≤ c.incarnation.ecn.reduced_until) := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hguard
    have hnot_iss : c.incarnation.send.una ≠ c.incarnation.send.iss := fun h => hguard_not (Or.inl h)
    have hpast : c.incarnation.ecn.reduced_until ≤ c.incarnation.send.una :=
      Nat.le_of_not_lt fun h => hguard_not (Or.inr (Or.inl h))
    have hmore : c.incarnation.ecn.reduced_until < TcpLayerTier1.eceDataEnd c.incarnation.send :=
      Nat.lt_of_not_le fun h => hguard_not (Or.inr (Or.inr h))
    obtain ⟨flight, hfl, _⟩ : ∃ fl, congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl ∧
        fl.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
      rw [TcpEffect.Congestion.flight_eq]; exact seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    by_cases hle : c.incarnation.congestion.cwnd ≤ c.incarnation.congestion.mss
    · set c_ecn := TcpEffect.handleEceHold c (TcpLayerTier1.eceDataEnd c.incarnation.send)
      set at_ := core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)
      have hself1 : ∃ tm : conn.Timers,
          TcpEffect.HandleEceHoldTimer iR iM eR eM c (TcpLayerTier1.eceDataEnd c.incarnation.send)
            { c_ecn with incarnation.timers := tm } ∧
          tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
          tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
          (tm.retransmit = c.incarnation.timers.retransmit ∨ tm.retransmit = at_) ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.incarnation.timers) ∧
          (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
            c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) := by
        by_cases hrt : (((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)) = true
        · obtain ⟨w, hw, hwv⟩ := TcpEffect.settle_exists { c.incarnation.timers with retransmit := at_ }
          have hset : conn.Conn.set_retransmit iR iM eR eM c_ecn at_ =
              ok { c_ecn with incarnation.timers := { c.incarnation.timers with retransmit := at_, wake := w } } := by
            rewrite [conn.Conn.set_retransmit_eq]
            dsimp only [c_ecn, TcpEffect.handleEceHold]
            simp only [hw, bind_ok]
          have hcond : (c.incarnation.timers.retransmit = seq.FAR ∧ c.incarnation.ecn.timer_hold = false) ∨
              c.incarnation.timers.retransmit < at_ := by
            rcases (Bool.or_eq_true _ _).mp hrt with hb | hl
            · obtain ⟨hf, hh⟩ := (Bool.and_eq_true _ _).mp hb
              cases hhold : c.incarnation.ecn.timer_hold
              · exact Or.inl ⟨of_decide_eq_true hf, rfl⟩
              · simp [hhold] at hh
            · exact Or.inr (of_decide_eq_true hl)
          refine ⟨{ c.incarnation.timers with retransmit := at_, wake := w },
            .rearm hcond hset, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl hwv, ?_⟩
          intro running
          rcases hcond with ⟨far, notHeld⟩ | later
          · rcases running with finite | held
            · exact (finite far).elim
            · rw [notHeld] at held; cases held
          · exact Nat.le_of_lt later
        · have hno : (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true) ∧
              at_ ≤ c.incarnation.timers.retransmit := by
            refine ⟨?_, Nat.le_of_not_lt fun hlt => hrt ((Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hlt)))⟩
            cases hhold : c.incarnation.ecn.timer_hold
            · exact Or.inl fun hfar => hrt (by simp [hfar, hhold])
            · exact Or.inr rfl
          exact ⟨c.incarnation.timers, .keep hno, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl,
            fun _ => Nat.le_refl _⟩
      obtain ⟨tm, htimer, hta, httw, htp, hti, htrt, htwk, hdeadline⟩ := hself1
      let s1 : conn.Conn B E := { c_ecn with incarnation.timers := tm }
      have halg_ex : ∃ newSs,
          TcpEffect.HandleEceMinCwndCc c s1 flight newSs ∧
          newSs.val ≤ c.incarnation.congestion.ssthresh.val ∧
          (c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val →
            c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.ssthresh.val →
            c.incarnation.congestion.mss.val ≤ newSs.val) := by
        cases halg : c.settings.algorithm
        · obtain ⟨th, hth, hthv⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          refine ⟨_, .reno halg hth, ?_, fun hcw hss => ?_⟩
          · rw [TcpEffect.lesser_val, TcpEffect.lesser_val]; omega
          · dsimp only [s1, c_ecn, TcpEffect.handleEceHold]
            simp only [TcpEffect.lesser_val]
            omega
        · obtain ⟨c1, cb1, hce, _⟩ := cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          have f := TcpLayerTopCongFloor.cubic_on_ece_floor hce
          refine ⟨_, .cubic halg hce, ?_, fun _ hss => ?_⟩
          · rw [TcpEffect.lesser_val]; omega
          · simp only [TcpEffect.lesser_val]; omega
      obtain ⟨i1, hcc, hss_le, hss_floor⟩ := halg_ex
      let cg1 : congestion.Congestion := { c.incarnation.congestion with ssthresh := i1, round_end := c.incarnation.send.max }
      let s2 := TcpEffect.handleEceMinCwndPreRefresh s1 i1
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      have hrun : arrive.Conn.handle_ece iR iM eR eM c = ok { s2 with incarnation.cold_mask := cm } :=
        (TcpEffect.handle_ece_effect iR iM eR eM c _).mpr
          (.minCwnd hde hnot_iss hpast hmore hfl hle htimer hcc hcm)
      refine ⟨cm, tm, cg1, c_ecn.incarnation.ecn, c.incarnation.cc.cubic, ?_, hwf, hdef, fun _ => hsound,
        hta, httw, htp, hti, htrt, htwk, rfl, rfl, hdeadline,
        { mss_kept := rfl, recover_kept := rfl, recovery_kept := rfl, duplicate_acks_kept := rfl,
          cwnd_le := le_rfl, ssthresh_le := hss_le, repair_kept := rfl },
        fun hcw hss => ⟨hcw, hss_floor hcw hss⟩⟩
      simpa [s2, s1, c_ecn, cg1, TcpEffect.handleEceMinCwndPreRefresh, TcpEffect.handleEceHold] using hrun
    · have hgt : c.incarnation.congestion.mss < c.incarnation.congestion.cwnd := Nat.lt_of_not_le hle
      have halg_ex : ∃ cg1 cc1,
          TcpEffect.HandleEceAboveMssCc c flight cg1 cc1 ∧
          cg1.mss = c.incarnation.congestion.mss ∧
          cg1.recover = c.incarnation.congestion.recover ∧
          cg1.recovery = c.incarnation.congestion.recovery ∧
          cg1.duplicate_acks = c.incarnation.congestion.duplicate_acks ∧
          cg1.cwnd.val ≤ c.incarnation.congestion.cwnd.val ∧
          cg1.ssthresh.val ≤ c.incarnation.congestion.ssthresh.val ∧
          cg1.repair = c.incarnation.congestion.repair ∧
          CongestionWf cg1 cc1.cubic ∧
          (c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val →
            c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.ssthresh.val →
            c.incarnation.congestion.mss.val ≤ cg1.cwnd.val ∧
              c.incarnation.congestion.mss.val ≤ cg1.ssthresh.val) := by
        cases halg : c.settings.algorithm
        · obtain ⟨half, hhalf, hhalfv⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
          obtain ⟨th, hth, hthv⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          refine ⟨_, _, .reno halg hhalf hth, rfl, rfl, rfl, rfl, ?_, ?_, rfl, hwf, fun hcw hss => ?_⟩
          · rw [TcpEffect.greater_val, hhalfv]
            exact max_le (Nat.div_le_self _ _) (Nat.le_of_lt hgt)
          · rw [TcpEffect.lesser_val, TcpEffect.lesser_val]; omega
          · simp only [TcpEffect.greater_val, TcpEffect.lesser_val]; omega
        · obtain ⟨c1, cb1, hce, hm_eq, hr_eq, hrec, repair, _, hdup⟩ :=
            cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          have f := TcpLayerTopCongFloor.cubic_on_ece_floor hce
          refine ⟨_, _, .cubic halg hce, hm_eq, hr_eq, hrec, hdup, ?_, ?_, repair,
            by dsimp only; rw [hm_eq, hr_eq]; exact ⟨hwf.1, hwf.2.1, hwf.2.2⟩, fun hcw hss => ?_⟩
          · rw [TcpEffect.lesser_val]; omega
          · rw [TcpEffect.lesser_val]; omega
          · rw [TcpEffect.lesser_val, TcpEffect.lesser_val]; omega
      obtain ⟨cg1, cc1, hcc, hm_eq, hr_eq, hrec_eq, hdup_eq, hcw_le, hss_le, hrep, hwf', hfloor⟩ := halg_ex
      let s2 := TcpEffect.handleEceAboveMssPreRefresh c (TcpLayerTier1.eceDataEnd c.incarnation.send) cg1 cc1
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      have hrun : arrive.Conn.handle_ece iR iM eR eM c = ok { s2 with incarnation.cold_mask := cm } :=
        (TcpEffect.handle_ece_effect iR iM eR eM c _).mpr
          (.aboveMss hde hnot_iss hpast hmore hfl hgt hcc hcm)
      refine ⟨cm, c.incarnation.timers, cg1, s2.incarnation.ecn, cc1.cubic, ?_, hwf',
        hdef, fun _ => hsound, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
        fun _ => Nat.le_refl _, {
          mss_kept := hm_eq, recover_kept := hr_eq, recovery_kept := hrec_eq,
          duplicate_acks_kept := hdup_eq, cwnd_le := hcw_le, ssthresh_le := hss_le, repair_kept := hrep },
        hfloor⟩
      cases cc1
      simpa [s2, TcpEffect.handleEceAboveMssPreRefresh] using hrun

/-- `handle_ece` keeps SMSS and the recovery phase and leaves cwnd and ssthresh at least SMSS
when they were. -/
theorem handle_ece_floor {c c' : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok c')
    (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic)
    (hcw : c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.cwnd.val)
    (hss : c.incarnation.congestion.mss.val ≤ c.incarnation.congestion.ssthresh.val) :
    c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      c'.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      c.incarnation.congestion.mss.val ≤ c'.incarnation.congestion.cwnd.val ∧
      c.incarnation.congestion.mss.val ≤ c'.incarnation.congestion.ssthresh.val := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, frame, floor⟩ :=
    handle_ece_floor_spec iR iM eR eM c hwf
  obtain rfl := TcpLayerArrive.ok_inj (h.symm.trans hrun)
  exact ⟨frame.mss_kept, frame.recovery_kept, floor hcw hss⟩

end

end TcpLayerTopCongFloor

