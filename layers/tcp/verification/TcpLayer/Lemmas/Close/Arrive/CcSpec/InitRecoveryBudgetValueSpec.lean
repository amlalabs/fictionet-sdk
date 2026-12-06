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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Congestion.CubicW
import TcpLayer.Effect.Congestion.CubicTarget
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Congestion.CubicOnLoss
import TcpLayer.Effect.Congestion.Covers
import TcpLayer.Effect.Congestion.DuplicateAck
import TcpLayer.Effect.Congestion.CubicDuplicateAck
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.CubicNewAck

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerAcceptable (ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveCcSpec

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

/-! ## 1. Reno `open_ack`, `recovery_ack`, `new_ack` -/

theorem open_ack_total_spec (c : congestion.Congestion) (bytes una next : U64) :
    ∃ c', congestion.open_ack c bytes una next = ok c' ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.duplicate_acks = 0#u64 ∧
      c'.recovery = congestion.Recovery.None := by
  by_cases hb0 : bytes = 0#u64
  · exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr (.zero hb0),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  · by_cases hlt : c.cwnd.val < c.ssthresh.val
    · obtain ⟨i, hi, _⟩ := TcpEffect.min64_exists bytes c.mss
      obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
      exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr (.slowStart hb0 hlt hi hv),
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases hru : una.val < c.round_end.val
      · exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr (.avoidWait hb0 (by omega) hru),
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨i, hi, _⟩ := TcpEffect.min64_exists bytes c.mss
        obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
        exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr
            (.avoidGrow hb0 (by omega) (by omega) hi hv),
          rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem recovery_ack_total_spec (c : congestion.Congestion) (bytes ack : U64) :
    ∃ c', congestion.recovery_ack c bytes ack = ok c' ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = 0#u64 ∧
      (c.recover.val < ack.val → c'.recovery = congestion.Recovery.None) ∧
      (ack.val ≤ c.recover.val → c'.recovery = c.recovery) := by
  by_cases hgt : c.recover.val < ack.val
  · exact ⟨_, (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.full hgt),
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => by omega⟩
  · have hlev : ack.val ≤ c.recover.val := by omega
    rcases (show c.repair = .Sack ∨ c.repair = .Partial by cases c.repair <;> simp) with hr | hr
    · obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
      exact ⟨_, (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.partialSack hlev hr hv),
        rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl⟩
    · obtain ⟨i, hi, _⟩ := seq_sub0_spec c.cwnd bytes
      exact ⟨_, (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.partialNewReno hlev hr hi),
        rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl⟩

theorem cubic_update_est_total_spec (cb : congestion.Cubic) (cwnd mss acked : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ cb', congestion.cubic_update_est cb cwnd mss acked = ok cb' := by
  by_cases h0 : cwnd = 0#u64
  · exact ⟨cb, (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mpr (.zeroCwnd h0)⟩
  · have halpha : TcpEffect.Congestion.estAlphaNum cb ≤ 17 := by unfold TcpEffect.Congestion.estAlphaNum; split_ifs <;> omega
    have hack_lt := u64_lt_2p64 acked
    have her_lt := u64_lt_2p64 cb.est_rem
    have fits : TcpEffect.Congestion.estNum cb mss acked ≤ U128.max := by
      unfold TcpEffect.Congestion.estNum
      have : TcpEffect.Congestion.estAlphaNum cb * acked.val * mss.val ≤ 17 * 2 ^ 64 * 65535 :=
        Nat.mul_le_mul (Nat.mul_le_mul halpha (by omega)) hmss
      rw [U128.max_eq]
      omega
    obtain ⟨w, hw, _⟩ := TcpEffect.min64_exists
      (core.num.U64.saturating_add cb.w_est (TcpEffect.Congestion.estInc cb cwnd mss acked)) 1073725440#u64
    exact ⟨_, (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mpr (.updated h0 fits hw)⟩

theorem cubic_w_total_spec (w_max k_ms mss t_ms : U64) (hmss : mss.val ≤ 65535) :
    ∃ w : U64, congestion.cubic_w w_max k_ms mss t_ms = ok w := by
  obtain ⟨d, hd, hdv⟩ := TcpEffect.min64_exists (TcpEffect.Congestion.timeDiff t_ms k_ms) 2000000#u64
  have hd_le : d.val ≤ 2000000 := by rw [hdv]; exact Nat.min_le_right _ _
  have hcube : d.val * d.val * d.val ≤ 2000000 * 2000000 * 2000000 :=
    Nat.mul_le_mul (Nat.mul_le_mul hd_le hd_le) hd_le
  have cubeFits : 4 * (d.val * d.val * d.val) ≤ U128.max := by rw [U128.max_eq]; omega
  have prodFits : 4 * (d.val * d.val * d.val) * mss.val ≤ U128.max := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hcube) hmss
    rw [U128.max_eq]
    omega
  by_cases hlt : t_ms.val < k_ms.val
  · obtain ⟨res, hres, _⟩ := seq_sub0_spec w_max (TcpEffect.Congestion.cubicOffsetBytes d.val mss.val)
    exact ⟨res, (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mpr (.beforeK hlt hd cubeFits prodFits hres)⟩
  · obtain ⟨res, hres, _⟩ := TcpEffect.min64_exists
      (core.num.U64.saturating_add w_max (TcpEffect.Congestion.cubicOffsetBytes d.val mss.val)) 1073725440#u64
    exact ⟨res, (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mpr (.atOrAfterK (by omega) hd cubeFits prodFits hres)⟩

theorem cubic_target_total_spec (cwnd w_max k_ms mss t_ms rtt_ms : U64) (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok t := by
  obtain ⟨wn, hwn⟩ := cubic_w_total_spec w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) hmss
  obtain ⟨up, hup, _⟩ := TcpEffect.min64_exists (TcpEffect.Congestion.targetCeilingRaw cwnd) 1073725440#u64
  by_cases h1 : wn.val < cwnd.val
  · exact ⟨_, (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr (.floor hwn hup h1)⟩
  · by_cases h2 : up.val < wn.val
    · exact ⟨_, (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr (.ceiling hwn hup (by omega) h2)⟩
    · exact ⟨_, (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr (.within hwn hup (by omega) (by omega))⟩

theorem cubic_on_loss_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_loss c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.recovery = c.recovery ∧
      c'.repair = c.repair ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = c.duplicate_acks ∧
      c'.ssthresh.val = max (flight.val * 7 / 10) (2 * c.mss.val) ∧ c'.cwnd = c'.ssthresh := by
  obtain ⟨wm, hwm⟩ := cubic_w_max_update_total_spec c.cwnd cb.w_max cb.fast_convergence
  have h2v : (2#u64).val = 2 := rfl
  obtain ⟨i3, _, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [u64_max_eq, h2v]; omega))
  obtain ⟨th, hth, hthv⟩ := TcpEffect.max64_exists (TcpEffect.Congestion.scaledBeta flight) i3
  have hss : congestion.cubic_ssthresh flight c.mss = ok th :=
    (TcpEffect.Congestion.cubic_ssthresh_effect _ _ _).mpr ⟨i3, by rw [hi3v, h2v], hth⟩
  exact ⟨_, _, (TcpEffect.Congestion.cubic_on_loss_effect _ _ _ _).mpr ⟨wm, th, hwm, hss, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, by show th.val = _; rw [hthv, TcpEffect.Congestion.scaledBeta_val, hi3v, h2v], rfl⟩

theorem cubic_new_ack_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb') ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.repair = c.repair ∧
      c'.ssthresh = c.ssthresh ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = 0#u64 := by
  by_cases hrec : c.recovery = .Fast
  · obtain ⟨c', hc', h1, h2, h3, h4, h5, h6, _, _⟩ := recovery_ack_total_spec c acked ack
    exact ⟨c', { cb with epoch_active := false },
      (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr (.fastRecovery hrec hc'),
      h1, h2, h3, h4, h5, h6⟩
  · by_cases ha0 : acked = 0#u64
    · exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr (.zeroAcked hrec ha0),
        rfl, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases happ : app_limited = true
      · exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
            (.appLimited hrec ha0 happ),
          rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have happf : app_limited = false := by cases app_limited <;> simp_all
        by_cases hss : c.cwnd.val ≤ c.ssthresh.val
        · obtain ⟨i, hi, _⟩ := TcpEffect.min64_exists acked c.mss
          obtain ⟨i3, hi3, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
          exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
              (.slowStart hrec ha0 happf hss hi hi3),
            rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hepoch : ∃ cb1, TcpEffect.Congestion.EpochPrepared c cb now cb1 := by
            cases hea : cb.epoch_active
            · by_cases hwm : cb.w_max.val ≤ c.cwnd.val
              · exact ⟨_, .startAtCwnd hea hwm⟩
              · obtain ⟨k, hk⟩ := cubic_k_ms_total_spec cb.w_max c.cwnd c.mss
                exact ⟨_, .startBelowWMax hea (by omega) hk⟩
            · exact ⟨cb, .active hea⟩
          obtain ⟨cb1, hepoch⟩ := hepoch
          obtain ⟨tms, htms, _⟩ := seq_sub0_spec now cb1.t_epoch
          obtain ⟨cb_out, hcb_out⟩ := cubic_update_est_total_spec cb1 c.cwnd c.mss acked hmss
          obtain ⟨wn, hwn⟩ := cubic_w_total_spec cb_out.w_max cb_out.k_ms c.mss tms hmss
          by_cases hlt_est : wn.val < cb_out.w_est.val
          · obtain ⟨i7, hi7, _⟩ := TcpEffect.max64_exists c.cwnd cb_out.w_est
            exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
                (.tcpFriendly hrec ha0 happf (by omega) hepoch htms hcb_out hwn hlt_est hi7),
              rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨target, htarget⟩ := cubic_target_total_spec c.cwnd cb_out.w_max cb_out.k_ms c.mss tms rtt_ms hmss
            obtain ⟨delta, hdelta, _⟩ := seq_sub0_spec target c.cwnd
            by_cases hpos : 0 < delta.val ∧ 0 < c.cwnd.val
            · have hd_lt := u64_lt_2p64 delta
              have hc_lt := u64_lt_2p64 cb_out.cwnd_cnt
              have hfits : TcpEffect.Congestion.caNum cb_out.cwnd_cnt delta c.mss ≤ U128.max := by
                unfold TcpEffect.Congestion.caNum
                rw [U128.max_eq]
                have : delta.val * c.mss.val ≤ 2 ^ 64 * 65535 := Nat.mul_le_mul (by omega) hmss
                omega
              obtain ⟨inc, hinc, _⟩ := TcpEffect.min64_exists
                (TcpEffect.Congestion.caQuot cb_out.cwnd_cnt delta c.mss c.cwnd) c.mss
              obtain ⟨i15, hi15, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd inc) 1073725440#u64
              exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
                  (.cubicGrow hrec ha0 happf (by omega) hepoch htms hcb_out hwn (by omega)
                    htarget hdelta hpos.1 hpos.2 hfits hinc hi15),
                rfl, rfl, rfl, rfl, rfl, rfl⟩
            · have hnoStep : delta = 0#u64 ∨ c.cwnd = 0#u64 := by
                by_cases hd0 : delta.val = 0
                · exact Or.inl (UScalar.eq_of_val_eq hd0)
                · exact Or.inr (UScalar.eq_of_val_eq (by omega))
              exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
                  (.cubicHold hrec ha0 happf (by omega) hepoch htms hcb_out hwn (by omega)
                    htarget hdelta hnoStep),
                rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sat_add_one_eq_three (x : U64) :
    core.num.U64.saturating_add x 1#u64 = 3#u64 ↔ x.val = 2 := by
  have h1 : (1#u64).val = 1 := rfl
  have h3 : (3#u64).val = 3 := rfl
  constructor
  · intro h
    have hv := UScalar.val_eq_of_eq h
    rw [core.num.U64.saturating_add_val_eq, u64_max_eq, h1, h3] at hv
    omega
  · intro h
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq, u64_max_eq, h1, h3]
    omega

theorem duplicate_ack_total_spec (c : congestion.Congestion) (flight una next : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' res, congestion.duplicate_ack c flight una next = ok (c', res) ∧
      c'.mss = c.mss ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      c'.repair = c.repair ∧
      (c'.recovery = congestion.Recovery.Fast → res = conn.Resend.First ∨ c.recovery = congestion.Recovery.Fast) ∧
      (c'.recovery = congestion.Recovery.Timeout → c.recovery = congestion.Recovery.Timeout) ∧
      (res = conn.Resend.First ↔ DupFirstGuard c una) ∧
      (res = conn.Resend.First →
        c'.recovery = congestion.Recovery.Fast ∧ c'.duplicate_acks.val = 3 ∧
        c'.recover.val = next.val - 1 ∧
        c'.ssthresh.val = max (flight.val / 2) (2 * c.mss.val) ∧
        c'.cwnd.val = min (2 ^ 64 - 1) (c'.ssthresh.val + 3 * c.mss.val)) ∧
      (res ≠ conn.Resend.First → c'.recover = c.recover ∧ c'.recovery = c.recovery) ∧
      (res ≠ conn.Resend.First → c'.ssthresh = c.ssthresh ∧
        min c.cwnd.val 1073725440 ≤ c'.cwnd.val) := by
  rcases em (c.recovery = .Fast) with hrec | hnf
  · obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
    exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr (.inFast hrec hv),
      rfl, Or.inl rfl, rfl, fun _ => Or.inr hrec, fun h => h,
      ⟨(fun h => by cases h), fun h => absurd hrec h.1⟩, (fun h => by cases h),
      (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, duplicate_raise_floor hv⟩⟩
  · by_cases h3 : TcpEffect.Congestion.nextDupCount c = 3#u64
    · obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec una 1#u64
      have h1v : (1#u64).val = 1 := rfl
      by_cases hcv : c.recover.val < s1.val
      · obtain ⟨th, hth, hthv⟩ := loss_threshold_total_spec flight c.mss hmss
        have h3v : (3#u64).val = 3 := rfl
        obtain ⟨m3, hm3, hm3v⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [u64_max_eq, h3v]; omega))
        obtain ⟨n1, hn1, hn1v⟩ := seq_sub0_spec next 1#u64
        have hcov := (TcpEffect.Congestion.covers_effect _ _ _).mpr (.yes hs1 hcv)
        exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr
            (.enterFast hnf h3 hcov hth (by rw [hm3v, h3v]) hn1),
          rfl, Or.inr hn1v, rfl, fun _ => Or.inl rfl, (by intro h; cases h),
          ⟨fun _ => ⟨hnf, (sat_add_one_eq_three _).mp h3, by rw [← h1v, ← hs1v]; exact hcv⟩, fun _ => rfl⟩,
          (fun _ => ⟨rfl, rfl, by rw [h1v] at hn1v; exact hn1v, hthv,
            by show (core.num.U64.saturating_add th m3).val = _
               rw [core.num.U64.saturating_add_val_eq, u64_max_eq, hm3v, h3v]⟩),
          (fun h => (h rfl).elim), fun h => (h rfl).elim⟩
      · have hcov := (TcpEffect.Congestion.covers_effect _ _ _).mpr (.no hs1 (Nat.le_of_not_lt hcv))
        exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr (.thirdUncovered hnf h3 hcov),
          rfl, Or.inl rfl, rfl, (fun h => absurd h hnf), fun h => h,
          ⟨(fun h => by cases h), fun h => absurd (show c.recover.val < s1.val by rw [hs1v, h1v]; exact h.2.2) hcv⟩,
          (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩
    · exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr (.countOnly hnf h3),
        rfl, Or.inl rfl, rfl, (fun h => absurd h hnf), fun h => h,
        ⟨(fun h => by cases h), fun h => absurd ((sat_add_one_eq_three _).mpr h.2.1) h3⟩,
        (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩

theorem cubic_duplicate_ack_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb' res, congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', res) ∧
      c'.mss = c.mss ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      c'.repair = c.repair ∧
      (c'.recovery = congestion.Recovery.Fast → res = conn.Resend.First ∨ c.recovery = congestion.Recovery.Fast) ∧
      (c'.recovery = congestion.Recovery.Timeout → c.recovery = congestion.Recovery.Timeout) ∧
      (res = conn.Resend.First ↔ DupFirstGuard c una) ∧
      (res = conn.Resend.First →
        c'.recovery = congestion.Recovery.Fast ∧ c'.duplicate_acks.val = 3 ∧
        c'.recover.val = next.val - 1 ∧
        c'.ssthresh.val = max (flight.val * 7 / 10) (2 * c.mss.val) ∧
        c'.cwnd.val = min (min (2 ^ 64 - 1) (c'.ssthresh.val + 3 * c.mss.val)) 1073725440) ∧
      (res ≠ conn.Resend.First → c'.recover = c.recover ∧ c'.recovery = c.recovery) ∧
      (res ≠ conn.Resend.First → c'.ssthresh = c.ssthresh ∧
        min c.cwnd.val 1073725440 ≤ c'.cwnd.val) := by
  rcases em (c.recovery = .Fast) with hrec | hnf
  · obtain ⟨i3, hi3, _⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
    exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr (.inFast hrec hi3),
      rfl, Or.inl rfl, rfl, fun _ => Or.inr hrec, fun h => h,
      ⟨(fun h => by cases h), fun h => absurd hrec h.1⟩, (fun h => by cases h),
      (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, duplicate_raise_floor hi3⟩⟩
  · by_cases h3 : TcpEffect.Congestion.cubicNextDupCount c = 3#u64
    · obtain ⟨s1, hs1, hs1v⟩ := seq_sub0_spec una 1#u64
      have h1v : (1#u64).val = 1 := rfl
      by_cases hcv : c.recover.val < s1.val
      · obtain ⟨red, cb_out, hloss, hm_eq, hr_eq, _, hrep_eq, _, hdup_eq, hss_eq, _⟩ :=
          cubic_on_loss_total_spec { c with duplicate_acks := 3#u64 } cb flight hmss
        have h3v : (3#u64).val = 3 := rfl
        obtain ⟨m3, hm3, hm3v⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [u64_max_eq, h3v]; omega))
        obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add red.ssthresh m3) 1073725440#u64
        obtain ⟨n1, hn1, hn1v⟩ := seq_sub0_spec next 1#u64
        have hcov := (TcpEffect.Congestion.covers_effect _ _ _).mpr (.yes hs1 hcv)
        exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr
            (.enterFast hnf h3 hcov hloss (by rw [hm3v, h3v]) hi4 hn1),
          hm_eq, Or.inr hn1v, hrep_eq, fun _ => Or.inl rfl, (by intro h; cases h),
          ⟨fun _ => ⟨hnf, (sat_add_one_eq_three _).mp h3, by rw [← h1v, ← hs1v]; exact hcv⟩, fun _ => rfl⟩,
          (fun _ => ⟨rfl, by show red.duplicate_acks.val = 3; rw [hdup_eq]; rfl,
            by rw [h1v] at hn1v; exact hn1v, hss_eq,
            by show i4.val = _
               rw [hi4v, core.num.U64.saturating_add_val_eq, u64_max_eq, hm3v, h3v]; rfl⟩),
          (fun h => (h rfl).elim), fun h => (h rfl).elim⟩
      · have hcov := (TcpEffect.Congestion.covers_effect _ _ _).mpr (.no hs1 (Nat.le_of_not_lt hcv))
        exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr (.thirdUncovered hnf h3 hcov),
          rfl, Or.inl rfl, rfl, (fun h => absurd h hnf), fun h => h,
          ⟨(fun h => by cases h), fun h => absurd (show c.recover.val < s1.val by rw [hs1v, h1v]; exact h.2.2) hcv⟩,
          (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩
    · exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr (.countOnly hnf h3),
        rfl, Or.inl rfl, rfl, (fun h => absurd h hnf), fun h => h,
        ⟨(fun h => by cases h), fun h => absurd ((sat_add_one_eq_three _).mpr h.2.1) h3⟩,
        (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩), fun _ => ⟨rfl, Nat.min_le_left _ _⟩⟩

theorem init_recovery_budget_total_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flight una next : U64) :
    ∃ (bud : U64), arrive.Conn.init_recovery_budget iR iM eR eM c flight una next =
      ok { c with incarnation.send_cold := { c.incarnation.send_cold with ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet } } := by
  unfold arrive.Conn.init_recovery_budget
  let fl : U64 := match c.incarnation.send.fin with
    | conn.Fin.Sent at' => if (at' >= una) && (at' < next) then 1#u64 else 0#u64
    | _ => 0#u64
  have hfl_le : fl.val ≤ 1 := by
    dsimp only [fl]
    cases c.incarnation.send.fin with
    | None | Queued => dsimp; decide
    | Sent at' => by_cases h : (at' >= una) && (at' < next) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hsyn_le : (UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))).val ≤ 1 := by
    cases ((una = c.incarnation.send.iss) && (next > una)) <;> decide
  obtain ⟨i, hi, _⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))) (y := fl) (by
      rw [u64_max_eq]; omega))
  obtain ⟨df, hdf, _⟩ := seq_sub0_spec flight i
  have hest : ∃ est : U64,
      (if c.incarnation.send_cold.largest_flight_segment > 0#u64 then do
         let i1 ← c.incarnation.send_cold.largest_flight_segment - 1#u64
         core.num.U64.saturating_add df i1 / c.incarnation.send_cold.largest_flight_segment
       else ok 0#u64) = ok est := by
    by_cases hpos : c.incarnation.send_cold.largest_flight_segment > 0#u64
    · have hpv : 0 < c.incarnation.send_cold.largest_flight_segment.val := hpos
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨i1, hi1, _⟩ := ok_of_spec (UScalar.sub_spec (x := c.incarnation.send_cold.largest_flight_segment) (y := 1#u64) (by rw [h1v]; omega))
      obtain ⟨q, hq, _⟩ := UScalar.div_spec (x := core.num.U64.saturating_add df i1) (y := c.incarnation.send_cold.largest_flight_segment) (by omega)
      exact ⟨q, by simp only [hpos, ↓reduceIte, hi1, bind_ok, lift, hq]⟩
    · exact ⟨0#u64, by simp [hpos]⟩
  obtain ⟨est, hest⟩ := hest
  obtain ⟨i1, hi1, _⟩ := UScalar.div_spec (x := est) (y := 2#u64) (by decide)
  obtain ⟨bud, hbud, _⟩ := TcpEffect.max64_exists i1 1#u64
  refine ⟨bud, ?_⟩
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.send.fin, fl))).trans ?_
  · dsimp only [fl]
    cases c.incarnation.send.fin with
    | None | Queued => rfl
    | Sent at' =>
      by_cases h : (at' >= una) && (at' < next) <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]
  simp only [bind_ok, uncurry_apply_pair, lift, hi, hdf, hest, hi1, hbud]

/-- The FIN octet `init_recovery_budget` leaves out of the flight (`fin_len`: a sent FIN
inside `[una, next)`). -/
def recoveryFinLen {B E : Type} (c : conn.Conn B E) (una next : U64) : Nat :=
  match c.incarnation.send.fin with
  | .Sent p => if una.val ≤ p.val ∧ p.val < next.val then 1 else 0
  | _ => 0

theorem recoveryFinLen_congr {B E : Type} {c d : conn.Conn B E}
    (h : d.incarnation.send.fin = c.incarnation.send.fin) (una next : U64) :
    recoveryFinLen d una next = recoveryFinLen c una next := by
  unfold recoveryFinLen; rw [h]

/-- **The episode budget's value** (`init_recovery_budget`, RFC 5681 section 4.3): above one
segment it is at most half the data flight (`flight` without the SYN and FIN octets) in
`largest_flight_segment` units, rounded up, and `largest_flight_segment` is positive. -/
theorem init_recovery_budget_value_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flight una next : U64) :
    ∃ (bud : U64), arrive.Conn.init_recovery_budget iR iM eR eM c flight una next =
      ok { c with
        incarnation.send_cold := { c.incarnation.send_cold with
          ep_seg_budget := bud, ep_seg_sent := 0#u64, ep_partial := .NotYet } } ∧
      (1 < bud.val → 0 < c.incarnation.send_cold.largest_flight_segment.val ∧
        bud.val ≤ max (((flight.val - (recoverySynLen c una next + recoveryFinLen c una next) +
          c.incarnation.send_cold.largest_flight_segment.val - 1) /
            c.incarnation.send_cold.largest_flight_segment.val) / 2) 1) := by
  unfold arrive.Conn.init_recovery_budget
  let fl : U64 := match c.incarnation.send.fin with
    | conn.Fin.Sent at' => if (at' >= una) && (at' < next) then 1#u64 else 0#u64
    | _ => 0#u64
  have hfl_le : fl.val ≤ 1 := by
    dsimp only [fl]
    cases c.incarnation.send.fin with
    | None | Queued => dsimp; decide
    | Sent at' => by_cases h : (at' >= una) && (at' < next) <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hfl_val : fl.val = recoveryFinLen c una next := by
    dsimp only [fl, recoveryFinLen]
    cases c.incarnation.send.fin with
    | None => rfl
    | Queued => rfl
    | Sent at' =>
      show (if (at' >= una) && (at' < next) then 1#u64 else 0#u64).val =
        (if una.val ≤ at'.val ∧ at'.val < next.val then 1 else 0)
      by_cases h : ((at' >= una) && (at' < next)) = true
      · have hv : una.val ≤ at'.val ∧ at'.val < next.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact ⟨h.1, h.2⟩
        rw [ite_eq_left h, ite_eq_left hv]
        rfl
      · have hv : ¬ (una.val ≤ at'.val ∧ at'.val < next.val) := by
          intro hv
          apply h
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hv.1, hv.2⟩
        rw [ite_eq_right h, ite_eq_right hv]
        rfl
  have hsyn_le : (UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))).val ≤ 1 := by
    cases ((una = c.incarnation.send.iss) && (next > una)) <;> decide
  have hsyn_val : (UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))).val =
      recoverySynLen c una next := by
    unfold recoverySynLen
    cases hb : ((una = c.incarnation.send.iss) && (next > una))
    · have hv : ¬ (una.val = c.incarnation.send.iss.val ∧ una.val < next.val) := by
        intro hv
        have hb' : ((una = c.incarnation.send.iss) && (next > una)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨UScalar.eq_of_val_eq hv.1, hv.2⟩
        rw [hb] at hb'
        cases hb'
      rw [ite_eq_right hv]
      decide
    · have hv : una.val = c.incarnation.send.iss.val ∧ una.val < next.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨congrArg UScalar.val hb.1, hb.2⟩
      rw [ite_eq_left hv]
      decide
  obtain ⟨i, hi, hiv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))) (y := fl) (by
      rw [u64_max_eq]; omega))
  obtain ⟨df, hdf, hdfv⟩ := seq_sub0_spec flight i
  have hest : ∃ est : U64,
      (if c.incarnation.send_cold.largest_flight_segment > 0#u64 then do
         let i1 ← c.incarnation.send_cold.largest_flight_segment - 1#u64
         core.num.U64.saturating_add df i1 / c.incarnation.send_cold.largest_flight_segment
       else ok 0#u64) = ok est ∧
      (est.val = 0 ∨ (0 < c.incarnation.send_cold.largest_flight_segment.val ∧
        est.val ≤ (df.val + c.incarnation.send_cold.largest_flight_segment.val - 1) /
          c.incarnation.send_cold.largest_flight_segment.val)) := by
    by_cases hpos : c.incarnation.send_cold.largest_flight_segment > 0#u64
    · have hpv : 0 < c.incarnation.send_cold.largest_flight_segment.val := hpos
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec
        (x := c.incarnation.send_cold.largest_flight_segment) (y := 1#u64) (by rw [h1v]; omega))
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := core.num.U64.saturating_add df i1)
        (y := c.incarnation.send_cold.largest_flight_segment) (by omega)
      refine ⟨q, by simp only [hpos, ↓reduceIte, hi1, bind_ok, lift, hq], Or.inr ⟨hpv, ?_⟩⟩
      rw [hqv]
      apply Nat.div_le_div_right
      rw [core.num.U64.saturating_add_val_eq]
      have hsub := hi1v.1
      rw [h1v] at hsub
      omega
    · exact ⟨0#u64, by simp [hpos], Or.inl rfl⟩
  obtain ⟨est, hest, hestv⟩ := hest
  obtain ⟨i1, hi1, hi1v⟩ := UScalar.div_spec (x := est) (y := 2#u64) (by decide)
  obtain ⟨bud, hbud, hbudv⟩ := TcpEffect.max64_exists i1 1#u64
  refine ⟨bud, ?_, ?_⟩
  · refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.send.fin, fl))).trans ?_
    · dsimp only [fl]
      cases c.incarnation.send.fin with
      | None | Queued => rfl
      | Sent at' =>
        by_cases h : (at' >= una) && (at' < next) <;>
          simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]
    simp only [bind_ok, uncurry_apply_pair, lift, hi, hdf, hest, hi1, hbud]
  · intro hgt
    have h2v : (2#u64).val = 2 := rfl
    have h1v : (1#u64).val = 1 := rfl
    have hb : bud.val = max (est.val / 2) 1 := by rw [hbudv, hi1v, h2v, h1v]
    rw [hb] at hgt
    rw [hb]
    rcases hestv with h0 | ⟨hpv, hle⟩
    · rw [h0] at hgt
      simp at hgt
    · refine ⟨hpv, ?_⟩
      have hdfv' : df.val = flight.val - (recoverySynLen c una next + recoveryFinLen c una next) := by
        rw [hdfv, hiv, hsyn_val, hfl_val]
      rw [hdfv'] at hle
      exact max_le_max (Nat.div_le_div_right hle) (Nat.le_refl 1)

#print axioms TcpLayerTopCloseArriveCcSpec.init_recovery_budget_value_spec
#print axioms TcpLayerTopCloseArriveCcSpec.cubic_new_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec
#print axioms TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec

end TcpLayerTopCloseArriveCcSpec
