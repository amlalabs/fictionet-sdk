import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.Fast.ArriveSackRecoverySpec
import TcpLayer.Lemmas.Data.Tick.AliveIdleDueSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.RecoveryAck
import TcpLayer.Effect.Congestion.Covers
import TcpLayer.Effect.Congestion.DuplicateAck
import TcpLayer.Effect.Congestion.CubicOnLoss
import TcpLayer.Effect.Congestion.CubicKMs
import TcpLayer.Effect.Congestion.Icbrt
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Congestion.CubicW
import TcpLayer.Effect.Congestion.CubicTarget
import TcpLayer.Effect.Congestion.CubicDuplicateAck
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.NewAck
import TcpLayer.Effect.Congestion.CubicNewAck

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck
open TcpLayerTopDataTick TcpLayerTopDataFast

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCong

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv SackBoardInv)

private theorem u64_cast_u128_val (x : U128) (hx : x.val ≤ U64.max) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hm : U64.max = 2 ^ 64 - 1 := u64_max_val
  have hsz : UScalarTy.U64.numBits = 64 := rfl
  rw [hsz]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Reno / NewReno congestion functions (`open_ack`, `recovery_ack`, `new_ack`, `duplicate_ack`) -/

theorem congestion_open_ack_spec (c : congestion.Congestion) (bytes una next : U64) :
    ∃ c', congestion.open_ack c bytes una next = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recovery = .None ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c'.round_end = c.round_end ∨ c'.round_end = next) ∧
      min c.cwnd.val 1073725440 ≤ c'.cwnd.val ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  have hsat_ge : ∀ y v : U64, seq.min64 (core.num.U64.saturating_add c.cwnd y) 1073725440#u64 = ok v →
      min c.cwnd.val 1073725440 ≤ v.val := by
    intro y v hv
    rw [TcpEffect.min64_val hv, core.num.U64.saturating_add_val_eq, u64_scalar_max_val]
    have hx : c.cwnd.val < 2 ^ 64 := c.cwnd.bv.isLt
    have hlw : (1073725440#u64).val = 1073725440 := rfl
    rw [hlw]
    omega
  by_cases h0 : bytes = 0#u64
  · exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr (.zero h0),
      rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.min_le_left _ _, fun _ h => h⟩
  · by_cases hss : c.cwnd.val < c.ssthresh.val
    · obtain ⟨i, hi, -⟩ := TcpEffect.min64_exists bytes c.mss
      obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
      exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr (.slowStart h0 hss hi hv),
        rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, hsat_ge i v hv, fun _ h => h⟩
    · by_cases hrd : una.val < c.round_end.val
      · exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr (.avoidWait h0 (by omega) hrd),
          rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.min_le_left _ _, fun _ h => h⟩
      · obtain ⟨i, hi, -⟩ := TcpEffect.min64_exists bytes c.mss
        obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
        exact ⟨_, (TcpEffect.Congestion.open_ack_effect _ _ _ _ _).mpr
            (.avoidGrow h0 (by omega) (by omega) hi hv),
          rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, hsat_ge i v hv, fun _ h => h⟩

theorem congestion_recovery_ack_spec (c : congestion.Congestion) (bytes ack : U64) :
    ∃ c', congestion.recovery_ack c bytes ack = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c.recover.val < ack.val → c'.recovery = .None ∧ c'.cwnd = c.ssthresh) ∧
      (ack.val ≤ c.recover.val → c'.recovery = c.recovery) ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  by_cases hgt : c.recover.val < ack.val
  · exact ⟨_, (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.full hgt),
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun _ h => h⟩
  · have hlev : ack.val ≤ c.recover.val := by omega
    rcases (show c.repair = .Sack ∨ c.repair = .Partial by cases c.repair <;> simp) with hr | hr
    · obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
      exact ⟨_, (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.partialSack hlev hr hv),
        rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl, fun _ h => h⟩
    · obtain ⟨i, hi, -⟩ := ok_of_spec (sub0_spec c.cwnd bytes)
      exact ⟨_, (TcpEffect.Congestion.recovery_ack_effect _ _ _ _).mpr (.partialNewReno hlev hr hi),
        rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl, fun _ h => h⟩

theorem congestion_new_ack_spec (c : congestion.Congestion) (bytes una ack next : U64) :
    ∃ c', congestion.new_ack c bytes una ack next = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c.recovery ≠ .Fast ∨ c.recover.val < ack.val → c'.recovery = .None) ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  by_cases hr : c.recovery = .Fast
  · obtain ⟨c', hc', hm, hs, hd, hrec, hrep, -, hgt, -, hwf⟩ := congestion_recovery_ack_spec c bytes ack
    refine ⟨c', ?_, hm, hs, hd, hrec, hrep, fun hor => ?_, hwf⟩
    · rw [TcpEffect.Congestion.new_ack_fast_eq c bytes una ack next hr]
      exact hc'
    · rcases hor with hne | hlt
      · exact absurd hr hne
      · exact (hgt hlt).1
  · obtain ⟨c', hc', hm, hs, hd, hrc, hrec, hrep, -, -, hwf⟩ := congestion_open_ack_spec c bytes una next
    refine ⟨c', ?_, hm, hs, hd, hrec, hrep, fun _ => hrc, hwf⟩
    rw [TcpEffect.Congestion.new_ack_open_eq c bytes una ack next hr]
    exact hc'

theorem congestion_covers_spec (ack recover : U64) :
    ∃ b : Bool, congestion.covers ack recover = ok b ∧
      b = decide (recover.val < ack.val - 1) := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (sub0_spec ack 1#u64)
  have h1 : (1#u64).val = 1 := rfl
  refine ⟨_, TcpEffect.Congestion.covers_of_sub hi, ?_⟩
  rw [hiv, h1]

theorem congestion_duplicate_ack_spec (c : congestion.Congestion) (flight una next : U64)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' resend, congestion.duplicate_ack c flight una next = ok (c', resend) ∧
      c'.mss = c.mss ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      (seq.CYCLE.val < next.val → next.val ≤ seq.LIMIT.val →
        ∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  rcases em (c.recovery = .Fast) with hrec | hnf
  · obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
    exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr (.inFast hrec hv),
      rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩
  · by_cases h3 : TcpEffect.Congestion.nextDupCount c = 3#u64
    · obtain ⟨cov, hcov, -⟩ := congestion_covers_spec una c.recover
      cases cov with
      | true =>
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec flight c.mss hmss
        have h3v : (3#u64).val = 3 := rfl
        have h1v : (1#u64).val = 1 := rfl
        obtain ⟨i1, -, hi1v⟩ := ok_of_spec
          (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [h3v, u64_scalar_max_val]; omega))
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (sub0_spec next 1#u64)
        refine ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr
            (.enterFast hnf h3 hcov hthr (by rw [hi1v, h3v]) hi3),
          rfl, rfl, rfl, Or.inr (by rw [hi3v, h1v]), fun hlo hhi _ hwf => ?_⟩
        refine ⟨hwf.1, ?_, ?_⟩
        · show seq.CYCLE.val ≤ i3.val; rw [hi3v, h1v]; omega
        · show i3.val < seq.LIMIT.val; rw [hi3v, h1v]; omega
      | false =>
        exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr (.thirdUncovered hnf h3 hcov),
          rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩
    · exact ⟨_, _, (TcpEffect.Congestion.duplicate_ack_effect _ _ _ _ _).mpr (.countOnly hnf h3),
        rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩

theorem congestion_cubic_on_loss_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_loss c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.duplicate_acks = c.duplicate_acks ∧
      c'.recovery = c.recovery ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      cb'.epoch_active = false ∧
      (CongestionWf c cb → CongestionWf c' cb') := by
  obtain ⟨w, hw⟩ := congestion_cubic_w_max_update_spec c.cwnd cb.w_max cb.fast_convergence
  obtain ⟨thr, hthr, -⟩ := congestion_cubic_ssthresh_spec flight c.mss hmss
  exact ⟨_, _, (TcpEffect.Congestion.cubic_on_loss_effect _ _ _ _).mpr ⟨w, thr, hw, hthr, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

theorem congestion_cubic_k_ms_spec (w_max cwnd_epoch mss : U64) :
    ∃ k : U64, congestion.cubic_k_ms w_max cwnd_epoch mss = ok k := by
  by_cases htriv : w_max.val ≤ cwnd_epoch.val ∨ mss = 0#u64
  · exact ⟨_, (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mpr (.zero htriv)⟩
  · exact ⟨_, (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mpr
      (.positive (Nat.lt_of_not_le fun h => htriv (Or.inl h)) (fun h => htriv (Or.inr h))
        (TcpEffect.Congestion.icbrt_eq _))⟩

theorem congestion_cubic_update_est_spec (cb : congestion.Cubic) (cwnd mss acked : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ cb', congestion.cubic_update_est cb cwnd mss acked = ok cb' := by
  by_cases h0 : cwnd = 0#u64
  · exact ⟨cb, (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mpr (.zeroCwnd h0)⟩
  · have halpha : TcpEffect.Congestion.estAlphaNum cb ≤ 17 := by unfold TcpEffect.Congestion.estAlphaNum; split_ifs <;> omega
    have hack_lt : acked.val < 2 ^ 64 := acked.bv.isLt
    have hrem_lt : cb.est_rem.val < 2 ^ 64 := cb.est_rem.bv.isLt
    have fits : TcpEffect.Congestion.estNum cb mss acked ≤ U128.max := by
      unfold TcpEffect.Congestion.estNum
      have : TcpEffect.Congestion.estAlphaNum cb * acked.val * mss.val ≤ 17 * 2 ^ 64 * 65535 :=
        Nat.mul_le_mul (Nat.mul_le_mul halpha (by omega)) hmss
      rw [U128.max_eq]
      omega
    obtain ⟨w, hw, -⟩ := TcpEffect.min64_exists
      (core.num.U64.saturating_add cb.w_est (TcpEffect.Congestion.estInc cb cwnd mss acked)) 1073725440#u64
    exact ⟨_, (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mpr (.updated h0 fits hw)⟩

theorem congestion_cubic_w_spec (w_max k_ms mss t_ms : U64) (hmss : mss.val ≤ 65535) :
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
  · obtain ⟨r, hr, -⟩ := ok_of_spec (sub0_spec w_max (TcpEffect.Congestion.cubicOffsetBytes d.val mss.val))
    exact ⟨r, (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mpr (.beforeK hlt hd cubeFits prodFits hr)⟩
  · obtain ⟨r, hr, -⟩ := TcpEffect.min64_exists
      (core.num.U64.saturating_add w_max (TcpEffect.Congestion.cubicOffsetBytes d.val mss.val)) 1073725440#u64
    exact ⟨r, (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mpr (.atOrAfterK (by omega) hd cubeFits prodFits hr)⟩

theorem congestion_cubic_target_spec (cwnd w_max k_ms mss t_ms rtt_ms : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok t := by
  obtain ⟨wn, hwn⟩ := congestion_cubic_w_spec w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) hmss
  obtain ⟨up, hup, -⟩ := TcpEffect.min64_exists (TcpEffect.Congestion.targetCeilingRaw cwnd) 1073725440#u64
  by_cases h1 : wn.val < cwnd.val
  · exact ⟨_, (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr (.floor hwn hup h1)⟩
  · by_cases h2 : up.val < wn.val
    · exact ⟨_, (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr (.ceiling hwn hup (by omega) h2)⟩
    · exact ⟨_, (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mpr (.within hwn hup (by omega) (by omega))⟩

theorem congestion_cubic_new_ack_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb') ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c.recovery ≠ .Fast ∨ c.recover.val < ack.val → c'.recovery = .None) ∧
      (CongestionWf c cb → CongestionWf c' cb') := by
  by_cases hr : c.recovery = .Fast
  · obtain ⟨c', hc', hm, hs, hd, hrec, hrep, -, hgt, -, hwf⟩ :=
      congestion_recovery_ack_spec c acked ack
    refine ⟨c', { cb with epoch_active := false },
      (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr (.fastRecovery hr hc'),
      hm, hs, hd, hrec, hrep, fun hor => ?_, fun h => hwf _ h⟩
    rcases hor with hne | hlt
    · exact absurd hr hne
    · exact (hgt hlt).1
  · by_cases h0 : acked = 0#u64
    · exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr (.zeroAcked hr h0),
        rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
    · by_cases happ : app_limited = true
      · exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
            (.appLimited hr h0 happ),
          rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
      · have happf : app_limited = false := by cases app_limited <;> simp_all
        by_cases hss : c.cwnd.val ≤ c.ssthresh.val
        · obtain ⟨i, hi, -⟩ := TcpEffect.min64_exists acked c.mss
          obtain ⟨i3, hi3, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) 1073725440#u64
          exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
              (.slowStart hr h0 happf hss hi hi3),
            rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
        · have hepoch : ∃ cb1, TcpEffect.Congestion.EpochPrepared c cb now cb1 := by
            cases ha : cb.epoch_active
            · by_cases hw : cb.w_max.val ≤ c.cwnd.val
              · exact ⟨_, .startAtCwnd ha hw⟩
              · obtain ⟨i9, hi9⟩ := congestion_cubic_k_ms_spec cb.w_max c.cwnd c.mss
                exact ⟨_, .startBelowWMax ha (by omega) hi9⟩
            · exact ⟨cb, .active ha⟩
          obtain ⟨cb1, hepoch⟩ := hepoch
          obtain ⟨t_ms, ht_ms, -⟩ := ok_of_spec (sub0_spec now cb1.t_epoch)
          obtain ⟨cb_out, hcb_out⟩ := congestion_cubic_update_est_spec cb1 c.cwnd c.mss acked hmss
          obtain ⟨w_now, hw_now⟩ := congestion_cubic_w_spec cb_out.w_max cb_out.k_ms c.mss t_ms hmss
          by_cases hrf : w_now.val < cb_out.w_est.val
          · obtain ⟨i7, hi7, -⟩ := TcpEffect.max64_exists c.cwnd cb_out.w_est
            exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
                (.tcpFriendly hr h0 happf (by omega) hepoch ht_ms hcb_out hw_now hrf hi7),
              rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
          · obtain ⟨target, htarget⟩ :=
              congestion_cubic_target_spec c.cwnd cb_out.w_max cb_out.k_ms c.mss t_ms rtt_ms hmss
            obtain ⟨delta, hdelta, -⟩ := ok_of_spec (sub0_spec target c.cwnd)
            by_cases hinc : 0 < delta.val ∧ 0 < c.cwnd.val
            · have hcnt_lt : cb_out.cwnd_cnt.val < 2 ^ 64 := cb_out.cwnd_cnt.bv.isLt
              have hdel_lt : delta.val < 2 ^ 64 := delta.bv.isLt
              have hfits : TcpEffect.Congestion.caNum cb_out.cwnd_cnt delta c.mss ≤ U128.max := by
                unfold TcpEffect.Congestion.caNum
                rw [U128.max_eq]
                have : delta.val * c.mss.val ≤ 2 ^ 64 * 65535 := Nat.mul_le_mul (by omega) hmss
                omega
              obtain ⟨inc, hinc_eq, -⟩ := TcpEffect.min64_exists
                (TcpEffect.Congestion.caQuot cb_out.cwnd_cnt delta c.mss c.cwnd) c.mss
              obtain ⟨i15, hi15, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd inc) 1073725440#u64
              exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
                  (.cubicGrow hr h0 happf (by omega) hepoch ht_ms hcb_out hw_now (by omega)
                    htarget hdelta hinc.1 hinc.2 hfits hinc_eq hi15),
                rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
            · have hnoStep : delta = 0#u64 ∨ c.cwnd = 0#u64 := by
                by_cases hd0 : delta.val = 0
                · exact Or.inl (UScalar.eq_of_val_eq hd0)
                · exact Or.inr (UScalar.eq_of_val_eq (by omega))
              exact ⟨_, _, (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mpr
                  (.cubicHold hr h0 happf (by omega) hepoch ht_ms hcb_out hw_now (by omega)
                    htarget hdelta hnoStep),
                rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩

theorem congestion_cubic_duplicate_ack_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb' resend, congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', resend) ∧
      c'.mss = c.mss ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      (seq.CYCLE.val < next.val → next.val ≤ seq.LIMIT.val →
        CongestionWf c cb → CongestionWf c' cb') := by
  rcases em (c.recovery = .Fast) with hrec | hnf
  · obtain ⟨i3, hi3, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) 1073725440#u64
    exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr (.inFast hrec hi3),
      rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩
  · by_cases h3 : TcpEffect.Congestion.cubicNextDupCount c = 3#u64
    · obtain ⟨cov, hcov, -⟩ := congestion_covers_spec una c.recover
      cases cov with
      | true =>
        obtain ⟨red, cb_out, hloss, hm, -, -, -, hrep, hre, -, -⟩ :=
          congestion_cubic_on_loss_spec { c with duplicate_acks := 3#u64 } cb flight hmss
        have h3v : (3#u64).val = 3 := rfl
        have h1v : (1#u64).val = 1 := rfl
        obtain ⟨i1, -, hi1v⟩ := ok_of_spec
          (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [h3v, u64_scalar_max_val]; omega))
        obtain ⟨i4, hi4, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add red.ssthresh i1) 1073725440#u64
        obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (sub0_spec next 1#u64)
        refine ⟨_, cb_out, .First, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr
            (.enterFast hnf h3 hcov hloss (by rw [hi1v, h3v]) hi4 hi5),
          hm, hrep, hre, Or.inr (by rw [hi5v, h1v]), fun hlo hhi hwf => ?_⟩
        refine ⟨by rw [hm]; exact hwf.1, ?_, ?_⟩
        · show seq.CYCLE.val ≤ i5.val; rw [hi5v, h1v]; omega
        · show i5.val < seq.LIMIT.val; rw [hi5v, h1v]; omega
      | false =>
        exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr (.thirdUncovered hnf h3 hcov),
          rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩
    · exact ⟨_, _, _, (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mpr (.countOnly hnf h3),
        rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩

/-! ## `arrive.Conn.recovery_acked`, `arrive.Conn.recovery_ack`, `arrive.Conn.init_recovery_budget` -/

theorem arrive_recovery_acked_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E)
    (hinv : SackBoardInv lwE c)
    (hle : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hspan : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 2 ^ 31)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c', arrive.Conn.recovery_acked bR bM eR eM c = ok c' ∧
      c' = { c with
        incarnation.resend := c'.incarnation.resend
        incarnation.congestion := c'.incarnation.congestion
        incarnation.karn := c'.incarnation.karn
        incarnation.send_cold := c'.incarnation.send_cold } ∧
      c'.incarnation.congestion = { c.incarnation.congestion with cwnd := c'.incarnation.congestion.cwnd } ∧
      (CongestionWf c.incarnation.congestion c.incarnation.cc.cubic → CongestionWf c'.incarnation.congestion c'.incarnation.cc.cubic) := by
  unfold arrive.Conn.recovery_acked
  cases hr : c.incarnation.congestion.recovery with
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    cases hrep : c.incarnation.congestion.repair with
    | Sack =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      have harg : { c with incarnation.congestion := { c.incarnation.congestion with recovery := .Fast, repair := .Sack } } = c := by
        have hc : { c.incarnation.congestion with recovery := .Fast, repair := .Sack } = c.incarnation.congestion := by
          rw [← hr, ← hrep]
        rw [hc]
      rw [harg]
      obtain ⟨c', hc', hc'eq, hcg_eq, -⟩ :=
        arrive_sack_recovery_spec lwE c hinv hle hspan hmss
      refine ⟨c', hc', ?_, ?_, fun h => ?_⟩
      · rw [hc'eq]
      · rw [hcg_eq]; dsimp only; rw [hrep]
      · rw [hc'eq]; dsimp only; rw [hcg_eq]; exact h
    | Partial =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      have hc : { c.incarnation.congestion with recovery := .Fast, repair := .Partial } = c.incarnation.congestion := by
        rw [← hr, ← hrep]
      rw [hc]
      by_cases hcond : c.incarnation.send.una >= c.incarnation.send_cold.rxt <;>
        (simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl, by rw [← hrep], fun h => h⟩)
  | None =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hc : { c.incarnation.congestion with recovery := .None } = c.incarnation.congestion := by rw [← hr]
    rw [hc]
    exact ⟨_, rfl, rfl, rfl, fun h => h⟩
  | Timeout =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have hc : { c.incarnation.congestion with recovery := .Timeout } = c.incarnation.congestion := by rw [← hr]
    rw [hc]
    exact ⟨_, rfl, rfl, rfl, fun h => h⟩

theorem arrive_init_recovery_budget_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flight una next : U64) :
    ∃ c', arrive.Conn.init_recovery_budget bR bM eR eM c flight una next = ok c' ∧
      c' = { c with
        incarnation.send_cold := { c.incarnation.send_cold with
          ep_seg_budget := c'.incarnation.send_cold.ep_seg_budget,
          ep_seg_sent := 0#u64,
          ep_partial := .NotYet } } := by
  unfold arrive.Conn.init_recovery_budget
  have hbind_cont {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
      (hm : ∃ a, m = ok a ∧ P a) (hf : ∀ a, P a → ∃ b, f a = ok b ∧ Q b) :
      ∃ b, Std.bind m f = ok b ∧ Q b := by
    obtain ⟨a, ha, hpa⟩ := hm; rw [ha, bind_ok]; exact hf a hpa
  refine hbind_cont (P := fun x : conn.Fin × U64 => x.1 = c.incarnation.send.fin ∧ x.2.val ≤ 1) ?_ ?_
  · cases hf : c.incarnation.send.fin with
    | None => exact ⟨(conn.Fin.None, 0#u64), rfl, rfl, show (0#u64).val ≤ 1 by decide⟩
    | Queued => exact ⟨(conn.Fin.Queued, 0#u64), rfl, rfl, show (0#u64).val ≤ 1 by decide⟩
    | Sent at_ =>
      by_cases h : ((at_ >= una) && (at_ < next)) = true
      · simp only [h, ↓reduceIte, bind_ok]; exact ⟨(conn.Fin.Sent at_, 1#u64), rfl, rfl, show (1#u64).val ≤ 1 by decide⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte, bind_ok]; exact ⟨(conn.Fin.Sent at_, 0#u64), rfl, rfl, show (0#u64).val ≤ 1 by decide⟩
  rintro ⟨f_fin, fin_len⟩ ⟨hf_fin, hfin_le⟩
  dsimp only at hf_fin hfin_le
  subst hf_fin
  simp only [uncurry_apply_pair]
  rw [lift, bind_ok]
  set syn_len : U64 := UScalar.cast_fromBool .U64 ((una = c.incarnation.send.iss) && (next > una))
  have hsyn_le : syn_len.val ≤ 1 := by
    dsimp only [syn_len]; cases ((una = c.incarnation.send.iss) && (next > una)) <;> decide
  obtain ⟨sf, hsf, -⟩ := ok_of_spec
    (UScalar.add_spec (x := syn_len) (y := fin_len) (by rw [u64_scalar_max_val]; omega))
  obtain ⟨df, hdf, -⟩ := ok_of_spec (sub0_spec flight sf)
  have hest_step : ∃ est : U64,
      (if c.incarnation.send_cold.largest_flight_segment > 0#u64 then do
         let i1 ← c.incarnation.send_cold.largest_flight_segment - 1#u64
         let i2 ← lift (core.num.U64.saturating_add df i1)
         i2 / c.incarnation.send_cold.largest_flight_segment
       else ok 0#u64) = ok est := by
    by_cases hm : c.incarnation.send_cold.largest_flight_segment > 0#u64
    · have hmv : 0 < c.incarnation.send_cold.largest_flight_segment.val := hm
      have h1v : (1#u64).val = 1 := rfl
      simp only [hm, ↓reduceIte]
      obtain ⟨i1, hi1, -, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := c.incarnation.send_cold.largest_flight_segment) (y := 1#u64) (by omega))
      obtain ⟨est, hest, -⟩ := UScalar.div_spec
        (x := core.num.U64.saturating_add df i1) (y := c.incarnation.send_cold.largest_flight_segment) (by omega)
      rw [hi1, bind_ok, lift, bind_ok, hest]
      exact ⟨est, rfl⟩
    · simp only [hm, ↓reduceIte]; exact ⟨0#u64, rfl⟩
  obtain ⟨est, hest⟩ := hest_step
  have h2v : (2#u64).val = 2 := rfl
  obtain ⟨half, hhalf, -⟩ := UScalar.div_spec (x := est) (y := 2#u64) (by omega)
  obtain ⟨bud, hbud, -⟩ := TcpEffect.max64_exists half 1#u64
  rw [hsf, bind_ok, hdf, bind_ok, hest, bind_ok, hhalf, bind_ok, hbud, bind_ok]
  exact ⟨_, rfl, rfl⟩

/-- The saved window's width with SND.MAX at most 1073741821 past the
recovery endpoint and the saved loss flight within the span bound. -/
theorem fast_span_of_max_past_recover {B E : Type} (row : conn.Conn B E)
    (pastRecover : row.incarnation.send.max.val - (row.incarnation.congestion.recover.val + 1) ≤ 1073741821)
    (savedFlight : row.incarnation.send_cold.loss_flight.val ≤ 1073741826) :
    row.incarnation.send.max.val + max row.incarnation.send_cold.loss_flight.val 1 -
      (row.incarnation.congestion.recover.val + 1) < 2147483648 := by
  omega

/-- The saved window's width is exactly the sequence space from the loss
entry's SND.UNA to the current SND.MAX: at entry `recover + 1` is SND.MAX and
the saved loss flight is SND.MAX - SND.UNA (`duplicate`, arrive.rs 1606). -/
theorem fast_span_from_entry (maxNow maxEntry unaEntry recover lossFlight : Nat)
    (entryOrder : unaEntry < maxEntry) (recoverAt : recover + 1 = maxEntry)
    (flightAt : lossFlight = maxEntry - unaEntry) :
    maxNow + max lossFlight 1 - (recover + 1) = maxNow - unaEntry := by
  omega

#print axioms fast_span_of_max_past_recover
#print axioms fast_span_from_entry
#print axioms congestion_open_ack_spec
#print axioms congestion_recovery_ack_spec
#print axioms congestion_new_ack_spec
#print axioms congestion_covers_spec
#print axioms congestion_duplicate_ack_spec
#print axioms congestion_cubic_on_loss_spec
#print axioms congestion_cubic_k_ms_spec
#print axioms congestion_cubic_update_est_spec
#print axioms congestion_cubic_w_spec
#print axioms congestion_cubic_target_spec
#print axioms congestion_cubic_new_ack_spec
#print axioms congestion_cubic_duplicate_ack_spec
#print axioms arrive_recovery_acked_spec
end TcpLayerTopDataCong
