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
  unfold congestion.open_ack
  obtain ⟨lw, hlw, hlwv⟩ := largest_window_spec
  have hsat_ge : ∀ y v : U64, seq.min64 (core.num.U64.saturating_add c.cwnd y) lw = ok v →
      min c.cwnd.val 1073725440 ≤ v.val := by
    intro y v hv
    obtain ⟨v', hv', hv'v⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd y) lw
    rw [hv] at hv'
    rw [ok_inj hv', hv'v, core.num.U64.saturating_add_val_eq, u64_scalar_max_val, hlwv]
    have hx : c.cwnd.val < 2 ^ 64 := c.cwnd.bv.isLt
    omega
  by_cases h0 : bytes = 0#u64
  · simp only [h0, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.min_le_left _ _, fun _ h => h⟩
  · simp only [h0, ↓reduceIte]
    by_cases hss : c.cwnd < c.ssthresh
    · simp only [hss, ↓reduceIte]
      obtain ⟨i, hi, -⟩ := TcpEffect.min64_exists bytes c.mss
      obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) lw
      simp only [hi, lift, bind_ok, hlw, hv]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, hsat_ge i v hv, fun _ h => h⟩
    · simp only [hss, ↓reduceIte]
      by_cases hrd : una < c.round_end
      · simp only [hrd, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Nat.min_le_left _ _, fun _ h => h⟩
      · simp only [hrd, ↓reduceIte]
        obtain ⟨i, hi, -⟩ := TcpEffect.min64_exists bytes c.mss
        obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) lw
        simp only [hi, lift, bind_ok, hlw, hv]
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, hsat_ge i v hv, fun _ h => h⟩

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
  unfold congestion.recovery_ack
  by_cases hgt : ack > c.recover
  · have hgtv : c.recover.val < ack.val := hgt
    simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun _ h => h⟩
  · have hlev : ack.val ≤ c.recover.val := by have : ¬ c.recover.val < ack.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    cases hrep : c.repair with
    | Sack =>
      obtain ⟨lw, hlw, -⟩ := largest_window_spec
      obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) lw
      simp only [lift, bind_ok, ↓reduceIte, hlw, hv]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl,
        fun _ h => h⟩
    | Partial =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      set back := if bytes >= c.mss then c.mss else 0#u64
      have hback : (if bytes >= c.mss then ok c.mss else ok 0#u64) = ok back := by
        by_cases h : bytes >= c.mss <;> simp only [h, ↓reduceIte, back]
      obtain ⟨i, hi, -⟩ := ok_of_spec (sub0_spec c.cwnd bytes)
      simp only [hback, hi, lift, bind_ok]
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by omega, fun _ => rfl,
        fun _ h => h⟩

theorem congestion_new_ack_spec (c : congestion.Congestion) (bytes una ack next : U64) :
    ∃ c', congestion.new_ack c bytes una ack next = ok c' ∧
      c'.mss = c.mss ∧
      c'.ssthresh = c.ssthresh ∧
      c'.duplicate_acks = 0#u64 ∧
      c'.recover = c.recover ∧
      c'.repair = c.repair ∧
      (c.recovery ≠ .Fast ∨ c.recover.val < ack.val → c'.recovery = .None) ∧
      (∀ cb, CongestionWf c cb → CongestionWf c' cb) := by
  unfold congestion.new_ack
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrec, hrep, -, hgt, -, hwf⟩ :=
      congestion_recovery_ack_spec { c with recovery := .Fast } bytes ack
    refine ⟨c', hc', hm, hs, hd, hrec, hrep, fun hor => ?_, fun cb h => hwf cb h⟩
    rcases hor with hne | hlt
    · exact absurd rfl hne
    · exact (hgt hlt).1
  | None =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrc, hrec, hrep, -, -, hwf⟩ :=
      congestion_open_ack_spec { c with recovery := .None } bytes una next
    exact ⟨c', hc', hm, hs, hd, hrec, hrep, fun _ => hrc, fun cb h => hwf cb h⟩
  | Timeout =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrc, hrec, hrep, -, -, hwf⟩ :=
      congestion_open_ack_spec { c with recovery := .Timeout } bytes una next
    exact ⟨c', hc', hm, hs, hd, hrec, hrep, fun _ => hrc, fun cb h => hwf cb h⟩

theorem congestion_covers_spec (ack recover : U64) :
    ∃ b : Bool, congestion.covers ack recover = ok b ∧
      b = decide (recover.val < ack.val - 1) := by
  unfold congestion.covers
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (sub0_spec ack 1#u64)
  have h1 : (1#u64).val = 1 := rfl
  rw [hi, bind_ok]
  refine ⟨decide (i > recover), rfl, ?_⟩
  rw [decide_eq_decide]
  show recover.val < i.val ↔ recover.val < ack.val - 1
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
  unfold congestion.duplicate_ack
  simp only [lift, bind_ok]
  set i := core.num.U64.saturating_add c.duplicate_acks 1#u64
  cases hr : c.recovery with
  | Fast =>
    obtain ⟨lw, hlw, -⟩ := largest_window_spec
    obtain ⟨v, hv, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) lw
    simp only [bind_ok, ↓reduceIte, lift, hlw, hv]
    exact ⟨_, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩
  | None | Timeout =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : i = 3#u64
    · simp only [h3, ↓reduceIte]
      obtain ⟨cov, hcov, -⟩ := congestion_covers_spec una c.recover
      rw [hcov, bind_ok]
      cases cov with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨thr, hthr, -⟩ := congestion_loss_threshold_spec flight c.mss hmss
        have h3v : (3#u64).val = 3 := rfl
        have h1v : (1#u64).val = 1 := rfl
        obtain ⟨i1, hi1, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [h3v, u64_scalar_max_val]; omega))
        obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (sub0_spec next 1#u64)
        simp only [hthr, hi1, lift, hi3, bind_ok]
        refine ⟨_, _, rfl, rfl, rfl, rfl, Or.inr (by rw [hi3v, h1v]), fun hlo hhi _ hwf => ?_⟩
        refine ⟨hwf.1, ?_, ?_⟩
        · show seq.CYCLE.val ≤ i3.val; rw [hi3v, h1v]; omega
        · show i3.val < seq.LIMIT.val; rw [hi3v, h1v]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, .No, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩
    · simp only [h3, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ _ h => h⟩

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
  unfold congestion.cubic_on_loss
  obtain ⟨w, hw⟩ := congestion_cubic_w_max_update_spec c.cwnd cb.w_max cb.fast_convergence
  obtain ⟨thr, hthr, -⟩ := congestion_cubic_ssthresh_spec flight c.mss hmss
  rw [hw, bind_ok, hthr, bind_ok]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => h⟩

theorem congestion_cubic_k_ms_spec (w_max cwnd_epoch mss : U64) :
    ∃ k : U64, congestion.cubic_k_ms w_max cwnd_epoch mss = ok k := by
  unfold congestion.cubic_k_ms
  by_cases h : (decide (w_max <= cwnd_epoch) || decide (mss = 0#u64)) = true
  · simp only [h, ↓reduceIte]; exact ⟨0#u64, rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    have hlt : cwnd_epoch.val < w_max.val := by have : ¬ w_max.val ≤ cwnd_epoch.val := h.1; omega
    have hm_pos : 0 < mss.val := by
      have h0v : (0#u64).val = 0 := rfl
      by_contra hc; apply h.2; apply UScalar.eq_of_val_eq; omega
    obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (UScalar.sub_spec (x := w_max) (y := cwnd_epoch) (by omega))
    have hi_lt : i.val < 2 ^ 64 := i.bv.isLt
    have hi128 : (UScalar.cast .U128 i).val = i.val := u128_cast_u64_val i
    have hm128 : (UScalar.cast .U128 mss).val = mss.val := u128_cast_u64_val mss
    have h25 : (2500000000#u128).val = 2500000000 := rfl
    obtain ⟨i1, hi1, -⟩ := ok_of_spec
      (UScalar.mul_spec (x := 2500000000#u128) (y := UScalar.cast .U128 i)
        (by rw [h25, hi128, u128_max_eq]; omega))
    obtain ⟨arg, harg, -⟩ := UScalar.div_spec (x := i1) (y := UScalar.cast .U128 mss) (by omega)
    set capped := if arg > UScalar.cast .U128 core.num.U64.MAX then core.num.U64.MAX else UScalar.cast .U64 arg
    have hcap : (if arg > UScalar.cast .U128 core.num.U64.MAX then ok core.num.U64.MAX
                 else ok (UScalar.cast .U64 arg)) = ok capped := by
      by_cases hc : arg > UScalar.cast .U128 core.num.U64.MAX <;> simp only [hc, ↓reduceIte, capped]
    obtain ⟨k, hk, -⟩ := TcpLayerCubic.icbrt_spec capped
    simp only [hi, lift, hi1, harg, hcap, hk, bind_ok]
    exact ⟨k, rfl⟩

theorem congestion_cubic_update_est_spec (cb : congestion.Cubic) (cwnd mss acked : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ cb', congestion.cubic_update_est cb cwnd mss acked = ok cb' := by
  unfold congestion.cubic_update_est
  by_cases h0 : cwnd = 0#u64
  · simp only [h0, ↓reduceIte]; exact ⟨cb, rfl⟩
  · simp only [h0, ↓reduceIte]
    have hcw_pos : 0 < cwnd.val := by
      have h0v : (0#u64).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    set alpha : U128 := if cb.w_est < cb.cwnd_prior then 9#u128 else 17#u128
    have halpha : (if cb.w_est < cb.cwnd_prior then ok 9#u128 else ok 17#u128) = ok alpha := by
      by_cases h : cb.w_est < cb.cwnd_prior <;> simp only [h, ↓reduceIte, alpha]
    have halpha_le : alpha.val ≤ 17 := by
      dsimp only [alpha]; split <;> decide
    have h17 : (17#u128).val = 17 := rfl
    have hcw_lt : cwnd.val < 2 ^ 64 := cwnd.bv.isLt
    have hack_lt : acked.val < 2 ^ 64 := acked.bv.isLt
    have hrem_lt : cb.est_rem.val < 2 ^ 64 := cb.est_rem.bv.isLt
    have hcw128 : (UScalar.cast .U128 cwnd).val = cwnd.val := u128_cast_u64_val cwnd
    have hack128 : (UScalar.cast .U128 acked).val = acked.val := u128_cast_u64_val acked
    have hm128 : (UScalar.cast .U128 mss).val = mss.val := u128_cast_u64_val mss
    have hrem128 : (UScalar.cast .U128 cb.est_rem).val = cb.est_rem.val := u128_cast_u64_val cb.est_rem
    obtain ⟨den, hden, hdenv⟩ := ok_of_spec
      (UScalar.mul_spec (x := 17#u128) (y := UScalar.cast .U128 cwnd)
        (by rw [h17, hcw128, u128_max_eq]; omega))
    have hack_le : acked.val ≤ 2 ^ 64 - 1 := by omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.mul_spec (x := alpha) (y := UScalar.cast .U128 acked)
        (by
          rw [hack128, u128_max_eq]
          exact Nat.le_trans (Nat.mul_le_mul halpha_le hack_le) (by decide)))
    have hi3_le : i3.val ≤ 17 * (2 ^ 64 - 1) := by
      rw [hi3v, hack128]; exact Nat.mul_le_mul halpha_le hack_le
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
      (UScalar.mul_spec (x := i3) (y := UScalar.cast .U128 mss)
        (by
          rw [hm128, u128_max_eq]
          exact Nat.le_trans (Nat.mul_le_mul hi3_le hmss) (by decide)))
    have hi5_le : i5.val ≤ 17 * (2 ^ 64 - 1) * 65535 := by
      rw [hi5v, hm128]; exact Nat.mul_le_mul hi3_le hmss
    obtain ⟨num, hnum, -⟩ := ok_of_spec
      (UScalar.add_spec (x := UScalar.cast .U128 cb.est_rem) (y := i5)
        (by rw [hrem128, u128_max_eq]; omega))
    have hden_pos : den.val ≠ 0 := by rw [hdenv, h17, hcw128]; omega
    obtain ⟨i6, hi6, -⟩ := UScalar.div_spec (x := num) (y := den) hden_pos
    obtain ⟨lw, hlw, -⟩ := largest_window_spec
    obtain ⟨i9, hi9, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add cb.w_est (UScalar.cast .U64 i6)) lw
    obtain ⟨i10, hi10, -⟩ := ok_of_spec (UScalar.rem_spec num hden_pos)
    simp only [halpha, lift, hden, hi3, hi5, hnum, hi6, hlw, hi9, hi10, bind_ok]
    exact ⟨_, rfl⟩

theorem congestion_cubic_w_spec (w_max k_ms mss t_ms : U64) (hmss : mss.val ≤ 65535) :
    ∃ w : U64, congestion.cubic_w w_max k_ms mss t_ms = ok w := by
  unfold congestion.cubic_w
  have hdelta : ∃ d : U64, (if t_ms >= k_ms then t_ms - k_ms else k_ms - t_ms) = ok d := by
    by_cases hge : t_ms >= k_ms
    · have hgev : k_ms.val ≤ t_ms.val := hge
      simp only [hge, ↓reduceIte]
      obtain ⟨d, hd, -, -⟩ := ok_of_spec (UScalar.sub_spec (x := t_ms) (y := k_ms) hgev)
      exact ⟨d, hd⟩
    · have hltv : t_ms.val < k_ms.val := by have : ¬ k_ms.val ≤ t_ms.val := hge; omega
      simp only [hge, ↓reduceIte]
      obtain ⟨d, hd, -, -⟩ := ok_of_spec (UScalar.sub_spec (x := k_ms) (y := t_ms) (by omega))
      exact ⟨d, hd⟩
  obtain ⟨delta, hdelta_eq⟩ := hdelta
  obtain ⟨i, hi, hiv⟩ := TcpEffect.min64_exists delta congestion.CUBIC_DELTA_MAX_MS
  have hdmax : congestion.CUBIC_DELTA_MAX_MS.val = 2000000 := congestion.CUBIC_DELTA_MAX_MS_val
  have hi_le : i.val ≤ 2000000 := by rw [hiv, hdmax]; exact Nat.min_le_right _ _
  have hd128 : (UScalar.cast .U128 i).val = i.val := u128_cast_u64_val i
  have hm128 : (UScalar.cast .U128 mss).val = mss.val := u128_cast_u64_val mss
  have h4 : (4#u128).val = 4 := rfl
  have h10b : (10000000000#u128).val = 10000000000 := rfl
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 i) (y := UScalar.cast .U128 i)
      (by rw [hd128, u128_max_eq]; have := Nat.mul_le_mul hi_le hi_le; omega))
  have hi1_le : i1.val ≤ 4000000000000 := by rw [hi1v, hd128]; have := Nat.mul_le_mul hi_le hi_le; omega
  obtain ⟨d3, hd3, hd3v⟩ := ok_of_spec
    (UScalar.mul_spec (x := i1) (y := UScalar.cast .U128 i)
      (by rw [hd128, u128_max_eq]; have := Nat.mul_le_mul hi1_le hi_le; omega))
  have hd3_le : d3.val ≤ 8000000000000000000 := by rw [hd3v, hd128]; have := Nat.mul_le_mul hi1_le hi_le; omega
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.mul_spec (x := 4#u128) (y := d3) (by rw [h4, u128_max_eq]; omega))
  have hi2_le : i2.val ≤ 32000000000000000000 := by rw [hi2v, h4]; omega
  obtain ⟨i4, hi4, -⟩ := ok_of_spec
    (UScalar.mul_spec (x := i2) (y := UScalar.cast .U128 mss)
      (by rw [hm128, u128_max_eq]; have := Nat.mul_le_mul hi2_le hmss; omega))
  obtain ⟨bu, hbu, -⟩ := UScalar.div_spec (x := i4) (y := 10000000000#u128) (by omega)
  obtain ⟨lw, hlw, -⟩ := largest_window_spec
  set bytes := if bu > UScalar.cast .U128 lw then lw else UScalar.cast .U64 bu
  have hbytes : (if bu > UScalar.cast .U128 lw then ok lw else ok (UScalar.cast .U64 bu)) = ok bytes := by
    by_cases hc : bu > UScalar.cast .U128 lw <;> simp only [hc, ↓reduceIte, bytes]
  simp only [hdelta_eq, hi, lift, hi1, hd3, hi2, hi4, hbu, hlw, hbytes, bind_ok]
  by_cases hlt : t_ms < k_ms
  · simp only [hlt, ↓reduceIte]
    obtain ⟨r, hr, -⟩ := ok_of_spec (sub0_spec w_max bytes)
    exact ⟨r, hr⟩
  · simp only [hlt, ↓reduceIte, lift, bind_ok]
    obtain ⟨r, hr, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add w_max bytes) lw
    exact ⟨r, hr⟩

theorem congestion_cubic_target_spec (cwnd w_max k_ms mss t_ms rtt_ms : U64)
    (hmss : mss.val ≤ 65535) :
    ∃ t : U64, congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok t := by
  unfold congestion.cubic_target
  simp only [lift, bind_ok]
  obtain ⟨wn, hwn⟩ := congestion_cubic_w_spec w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) hmss
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨i1, hi1, -⟩ := UScalar.div_spec (x := cwnd) (y := 2#u64) (by omega)
  obtain ⟨lw, hlw, -⟩ := largest_window_spec
  obtain ⟨up, hup, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add cwnd i1) lw
  simp only [hwn, hi1, lift, hlw, hup, bind_ok]
  split
  · exact ⟨cwnd, rfl⟩
  · split
    · exact ⟨up, rfl⟩
    · exact ⟨wn, rfl⟩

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
  unfold congestion.cubic_new_ack
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    obtain ⟨c', hc', hm, hs, hd, hrec, hrep, -, hgt, -, hwf⟩ :=
      congestion_recovery_ack_spec { c with recovery := .Fast } acked ack
    rw [hc', bind_ok]
    refine ⟨c', _, rfl, hm, hs, hd, hrec, hrep, fun hor => ?_, fun h => hwf _ h⟩
    rcases hor with hne | hlt
    · exact absurd rfl hne
    · exact (hgt hlt).1
  | None | Timeout =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : acked = 0#u64
    · simp only [h0, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
    · simp only [h0, ↓reduceIte]
      by_cases happ : app_limited = true
      · simp only [happ, ↓reduceIte]
        exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
      · simp only [happ, Bool.false_eq_true, ↓reduceIte]
        by_cases hss : c.cwnd <= c.ssthresh
        · simp only [hss, ↓reduceIte]
          obtain ⟨i, hi, -⟩ := TcpEffect.min64_exists acked c.mss
          obtain ⟨lw, hlw, -⟩ := largest_window_spec
          obtain ⟨i3, hi3, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd i) lw
          simp only [hi, lift, hlw, hi3, bind_ok]
          exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
        · simp only [hss, ↓reduceIte]
          have hepoch : ∃ t : U64 × U64 × U64 × U64 × U64 × Bool × U64 × U64,
              (if cb.epoch_active then
                ok (cb.w_max, cb.cwnd_epoch, cb.w_est, cb.k_ms, cb.t_epoch,
                    cb.epoch_active, cb.cwnd_cnt, cb.est_rem)
               else do
                let (i7, i8) ←
                  if cb.w_max <= c.cwnd then ok (c.cwnd, 0#u64)
                  else do let i9 ← congestion.cubic_k_ms cb.w_max c.cwnd c.mss; ok (cb.w_max, i9)
                ok (i7, c.cwnd, c.cwnd, i8, now, true, 0#u64, 0#u64)) = ok t := by
            by_cases ha : cb.epoch_active
            · simp only [ha, ↓reduceIte]; exact ⟨_, rfl⟩
            · simp only [ha, Bool.false_eq_true, ↓reduceIte]
              by_cases hw : cb.w_max <= c.cwnd
              · simp only [hw, ↓reduceIte, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl⟩
              · simp only [hw, ↓reduceIte]
                obtain ⟨i9, hi9⟩ := congestion_cubic_k_ms_spec cb.w_max c.cwnd c.mss
                simp only [hi9, bind_ok, uncurry_apply_pair]; exact ⟨_, rfl⟩
          obtain ⟨⟨i0, i1, i2, i3, i4, b1, i5, i6⟩, hepoch_eq⟩ := hepoch
          simp only [hepoch_eq, bind_ok, uncurry_apply_pair]
          obtain ⟨t_ms, ht_ms, -⟩ := ok_of_spec (sub0_spec now i4)
          let cb0 : congestion.Cubic :=
            { cb with w_max := i0, cwnd_epoch := i1, w_est := i2, k_ms := i3,
                      t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 }
          obtain ⟨cb_out, hcb_out⟩ := congestion_cubic_update_est_spec cb0 c.cwnd c.mss acked hmss
          obtain ⟨w_now, hw_now⟩ := congestion_cubic_w_spec cb_out.w_max cb_out.k_ms c.mss t_ms hmss
          rw [ht_ms, bind_ok, hcb_out, bind_ok, hw_now, bind_ok]
          by_cases hrf : w_now < cb_out.w_est
          · simp only [hrf, ↓reduceIte]
            obtain ⟨i7, hi7, -⟩ := TcpEffect.max64_exists c.cwnd cb_out.w_est
            rw [hi7, bind_ok]
            exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
          · simp only [hrf, ↓reduceIte]
            obtain ⟨target, htarget⟩ :=
              congestion_cubic_target_spec c.cwnd cb_out.w_max cb_out.k_ms c.mss t_ms rtt_ms hmss
            obtain ⟨delta, hdelta, -⟩ := ok_of_spec (sub0_spec target c.cwnd)
            rw [htarget, bind_ok, hdelta, bind_ok]
            by_cases hinc : (decide (delta > 0#u64) && decide (c.cwnd > 0#u64)) = true
            · simp only [hinc, ↓reduceIte, lift, bind_ok]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hinc
              have hcw_pos : 0 < c.cwnd.val := by
                have h0v : (0#u64).val = 0 := rfl
                have hgt0 : (0#u64).val < c.cwnd.val := hinc.2; omega
              have hcnt_lt : cb_out.cwnd_cnt.val < 2 ^ 64 := cb_out.cwnd_cnt.bv.isLt
              have hdel_lt : delta.val < 2 ^ 64 := delta.bv.isLt
              have hcnt128 : (UScalar.cast .U128 cb_out.cwnd_cnt).val = cb_out.cwnd_cnt.val := u128_cast_u64_val _
              have hdel128 : (UScalar.cast .U128 delta).val = delta.val := u128_cast_u64_val _
              have hm128 : (UScalar.cast .U128 c.mss).val = c.mss.val := u128_cast_u64_val _
              have hcw128 : (UScalar.cast .U128 c.cwnd).val = c.cwnd.val := u128_cast_u64_val _
              have hdel_le : delta.val ≤ 2 ^ 64 - 1 := by omega
              obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec
                (UScalar.mul_spec (x := UScalar.cast .U128 delta) (y := UScalar.cast .U128 c.mss)
                  (by rw [hdel128, hm128, u128_max_eq]; exact Nat.le_trans (Nat.mul_le_mul hdel_le hmss) (by decide)))
              have hi10_le : i10.val ≤ (2 ^ 64 - 1) * 65535 := by
                rw [hi10v, hdel128, hm128]; exact Nat.mul_le_mul hdel_le hmss
              obtain ⟨num, hnum, -⟩ := ok_of_spec
                (UScalar.add_spec (x := UScalar.cast .U128 cb_out.cwnd_cnt) (y := i10)
                  (by rw [hcnt128, u128_max_eq]; omega))
              have hden_ne : (UScalar.cast .U128 c.cwnd).val ≠ 0 := by rw [hcw128]; omega
              obtain ⟨i11, hi11, -⟩ := UScalar.div_spec (x := num) (y := UScalar.cast .U128 c.cwnd) hden_ne
              obtain ⟨inc, hinc_eq, -⟩ := TcpEffect.min64_exists (UScalar.cast .U64 i11) c.mss
              obtain ⟨lw, hlw, -⟩ := largest_window_spec
              obtain ⟨i15, hi15, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd inc) lw
              obtain ⟨i16, hi16, -⟩ := ok_of_spec (UScalar.rem_spec num hden_ne)
              simp only [hi10, hnum, hi11, lift, hinc_eq, hlw, hi15, hi16, bind_ok]
              exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩
            · simp only [hinc, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => h⟩

theorem congestion_cubic_duplicate_ack_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight una next : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb' resend, congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', resend) ∧
      c'.mss = c.mss ∧
      c'.repair = c.repair ∧
      c'.round_end = c.round_end ∧
      (c'.recover = c.recover ∨ c'.recover.val = next.val - 1) ∧
      (seq.CYCLE.val < next.val → next.val ≤ seq.LIMIT.val →
        CongestionWf c cb → CongestionWf c' cb') := by
  unfold congestion.cubic_duplicate_ack
  simp only [lift, bind_ok]
  set i := core.num.U64.saturating_add c.duplicate_acks 1#u64
  cases hr : c.recovery with
  | Fast =>
    simp only [bind_ok, ↓reduceIte, lift]
    obtain ⟨lw, hlw, -⟩ := largest_window_spec
    obtain ⟨i3, hi3, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add c.cwnd c.mss) lw
    simp only [hlw, hi3, bind_ok]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩
  | None | Timeout =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : i = 3#u64
    · simp only [h3, ↓reduceIte]
      obtain ⟨cov, hcov, -⟩ := congestion_covers_spec una c.recover
      rw [hcov, bind_ok]
      cases cov with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨red, cb_out, hloss, hm, -, -, -, hrep, hre, -, -⟩ :=
          congestion_cubic_on_loss_spec { c with duplicate_acks := 3#u64, recovery := c.recovery } cb flight hmss
        rw [hr] at hloss
        dsimp only at hloss hm hrep hre
        have h3v : (3#u64).val = 3 := rfl
        have h1v : (1#u64).val = 1 := rfl
        obtain ⟨i1, hi1, -⟩ := ok_of_spec
          (UScalar.mul_spec (x := 3#u64) (y := c.mss) (by rw [h3v, u64_scalar_max_val]; omega))
        obtain ⟨lw, hlw, -⟩ := largest_window_spec
        obtain ⟨i4, hi4, -⟩ := TcpEffect.min64_exists (core.num.U64.saturating_add red.ssthresh i1) lw
        obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (sub0_spec next 1#u64)
        rw [hloss, bind_ok, uncurry_apply_pair, hi1, bind_ok, hlw, bind_ok, hi4, bind_ok, hi5, bind_ok]
        refine ⟨_, cb_out, .First, rfl, hm, hrep, hre, Or.inr (by rw [hi5v, h1v]), fun hlo hhi hwf => ?_⟩
        refine ⟨by rw [hm]; exact hwf.1, ?_, ?_⟩
        · show seq.CYCLE.val ≤ i5.val; rw [hi5v, h1v]; omega
        · show i5.val < seq.LIMIT.val; rw [hi5v, h1v]; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, _, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩
    · simp only [h3, ↓reduceIte]
      exact ⟨_, _, _, rfl, rfl, rfl, rfl, Or.inl rfl, fun _ _ h => h⟩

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
