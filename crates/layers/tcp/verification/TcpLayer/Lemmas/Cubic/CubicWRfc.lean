import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.CubicW
import TcpLayer.Effect.Congestion.CubicUpdateEst

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerCubic

local notation "cb⟦" c ", " cb "⟧" =>
  ({ cwnd := ((congestion.Congestion.cwnd c).val : ℝ),
     ssthresh := ((congestion.Congestion.ssthresh c).val : ℝ),
     smss := ((congestion.Congestion.mss c).val : ℝ),
     wMax := ((congestion.Cubic.w_max cb).val : ℝ),
     cwndPrior := ((congestion.Cubic.cwnd_prior cb).val : ℝ),
     cwndEpoch := ((congestion.Cubic.cwnd_epoch cb).val : ℝ),
     wEst := ((congestion.Cubic.w_est cb).val : ℝ),
     k := ((congestion.Cubic.k_ms cb).val : ℝ) / 1000,
     tEpoch := ((congestion.Cubic.t_epoch cb).val : ℝ) / 1000,
     epochActive := congestion.Cubic.epoch_active cb,
     fastConvergence := congestion.Cubic.fast_convergence cb,
     inTimeout := match congestion.Congestion.recovery c with
       | .Timeout => true
       | _ => false } : TcpProtoSpec.Cubic.State)

private def deltaMaxMs : Nat := 2000000

theorem sub_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a - b = ok c) : b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

theorem u64_max_const_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  decide

private theorem cubic_delta_max_val :
    congestion.CUBIC_DELTA_MAX_MS.val = deltaMaxMs := by
  (unfold deltaMaxMs; rewrite [congestion.CUBIC_DELTA_MAX_MS_eq])
  rfl

private theorem nat_div_add_mod_real (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) + ((a % b : Nat) : ℝ) / (b : ℝ) = (a : ℝ) / (b : ℝ) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm : (a / b) * b + a % b = a := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod a b
  have hdmR : ((a / b : Nat) : ℝ) * (b : ℝ) + ((a % b : Nat) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdm
  field_simp [hb']
  linarith

theorem floor_min_nat_bounds {x : ℝ} {q m : Nat}
    (hlo : x - 1 < (q : ℝ)) (hhi : (q : ℝ) ≤ x) :
    min x (m : ℝ) - 1 < ((min q m : Nat) : ℝ) ∧
    ((min q m : Nat) : ℝ) ≤ min x (m : ℝ) := by
  rw [Nat.cast_min]
  constructor
  · by_cases hqm : (q : ℝ) ≤ (m : ℝ)
    · rw [min_eq_left hqm]
      linarith [min_le_left x (m : ℝ)]
    · rw [min_eq_right (le_of_lt (not_le.mp hqm))]
      linarith [min_le_right x (m : ℝ)]
  · exact le_min (le_trans (min_le_left _ _) hhi) (min_le_right _ _)

private theorem sub0_floor_bounds {D : ℝ} {w q : Nat}
    (hlo : D - 1 < (q : ℝ)) (hhi : (q : ℝ) ≤ D) :
    max 0 ((w : ℝ) - D) ≤ ((w - q : Nat) : ℝ) ∧
    ((w - q : Nat) : ℝ) < max 0 ((w : ℝ) - D) + 1 := by
  by_cases hle : w ≤ q
  · have hsub : w - q = 0 := Nat.sub_eq_zero_of_le hle
    have hwq : (w : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hle
    have hwd : (w : ℝ) - D ≤ 0 := by linarith
    rw [hsub, Nat.cast_zero, max_eq_left hwd]
    constructor <;> linarith
  · have hlt : q < w := Nat.lt_of_not_le hle
    have hq1 : q + 1 ≤ w := hlt
    have hq1R : (q : ℝ) + 1 ≤ (w : ℝ) := by exact_mod_cast hq1
    have hwd : 0 ≤ (w : ℝ) - D := by linarith
    rw [Nat.cast_sub (le_of_lt hlt), max_eq_right hwd]
    constructor <;> linarith

theorem clamp_upper_lt {a u u' x x' : ℝ}
    (hu : u < u' + 1) (hx : x < x' + 1) :
    max a (min u x) < max a (min u' x') + 1 := by
  have h1 : min u x < min u' x' + 1 := by
    rcases le_total u' x' with h | h
    · rw [min_eq_left h]; linarith [min_le_left u x]
    · rw [min_eq_right h]; linarith [min_le_right u x]
  rcases le_total a (min u x) with h | h
  · rw [max_eq_right h]; linarith [le_max_right a (min u' x')]
  · rw [max_eq_left h]; linarith [le_max_left a (min u' x')]

theorem target_ite_eq_max_min {cwnd upper w_next : ℝ} (hcu : cwnd ≤ upper) :
    (if w_next < cwnd then cwnd else if w_next > upper then upper else w_next) =
      max cwnd (min upper w_next) := by
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left (le_of_lt h1)]
  · rw [min_eq_left (le_of_lt h2), max_eq_right hcu]
  · rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]

theorem min_targetWindow_eq {cwnd wMax k smss t rtt L : ℝ}
    (hc0 : 0 ≤ cwnd) (hcL : cwnd ≤ L) :
    min (TcpProtoSpec.Cubic.targetWindow cwnd wMax k smss t rtt) L =
      max cwnd (min (min ((3 / 2 : ℝ) * cwnd) L)
        (max 0 (min (TcpProtoSpec.Cubic.wCubic wMax k smss (t + rtt)) L))) := by
  unfold TcpProtoSpec.Cubic.targetWindow
  dsimp only
  set w := TcpProtoSpec.Cubic.wCubic wMax k smss (t + rtt)
  split_ifs with h1 h2
  · rw [min_eq_left hcL]
    symm
    apply max_eq_left
    calc min (min ((3 / 2 : ℝ) * cwnd) L) (max 0 (min w L))
        ≤ max 0 (min w L) := min_le_right _ _
      _ ≤ cwnd := max_le hc0 (le_trans (min_le_left _ _) (le_of_lt h1))
  · have hge : cwnd ≤ min ((3 / 2 : ℝ) * cwnd) L := le_min (by linarith) hcL
    have hle : min ((3 / 2 : ℝ) * cwnd) L ≤ max 0 (min w L) := by
      have : min ((3 / 2 : ℝ) * cwnd) L ≤ min w L :=
        le_min (le_trans (min_le_left _ _) (le_of_lt h2)) (min_le_right _ _)
      exact le_trans this (le_max_right _ _)
    rw [min_eq_left hle, max_eq_right hge]
  · have hw_ge : cwnd ≤ w := not_lt.mp h1
    have hw_le : w ≤ (3 / 2 : ℝ) * cwnd := not_lt.mp h2
    have h0 : 0 ≤ min w L := le_min (by linarith) (by linarith)
    rw [max_eq_right h0]
    have hmin_le : min w L ≤ min ((3 / 2 : ℝ) * cwnd) L :=
      le_min (le_trans (min_le_left _ _) hw_le) (min_le_right _ _)
    rw [min_eq_right hmin_le]
    have hcw_le : cwnd ≤ min w L := le_min hw_ge hcL
    rw [max_eq_right hcw_le]

/-! ## 3. `cubic_w` (RFC 9438 §4.2 Fig. 1) -/

/-- RFC 9438 §4.2 Figure 1: `congestion.cubic_w` refines exact real
`TcpProtoSpec.Cubic.wCubic` within `1` byte whenever `w_max ≤ 65535 * 2^14` and
`|t_ms - k_ms| ≤ 2_000_000`:
- concave (`t_ms < k_ms`): `max 0 W_real ≤ out < max 0 W_real + 1` (and `out ≤ w_max`);
- convex (`k_ms ≤ t_ms`): `min W_real (65535 * 2^14) - 1 < out ≤ min W_real (65535 * 2^14)`. -/
theorem cubic_w_rfc (w_max k_ms mss t_ms out : U64)
    (h : congestion.cubic_w w_max k_ms mss t_ms = ok out) :
    (t_ms.val < k_ms.val → out.val ≤ w_max.val) ∧
    (k_ms.val ≤ t_ms.val → out.val ≤ 65535 * 2 ^ 14) ∧
    (t_ms.val = k_ms.val → out.val = min w_max.val (65535 * 2 ^ 14)) ∧
    (w_max.val ≤ 65535 * 2 ^ 14 →
      t_ms.val ≤ k_ms.val + 2000000 →
      k_ms.val ≤ t_ms.val + 2000000 →
      let wReal := TcpProtoSpec.Cubic.wCubic w_max.val ((k_ms.val : ℝ) / 1000)
        mss.val ((t_ms.val : ℝ) / 1000)
      (t_ms.val < k_ms.val →
        max 0 wReal ≤ (out.val : ℝ) ∧ (out.val : ℝ) < max 0 wReal + 1) ∧
      (k_ms.val ≤ t_ms.val →
        min wReal (65535 * 2 ^ 14 : ℝ) - 1 < (out.val : ℝ) ∧
        (out.val : ℝ) ≤ min wReal (65535 * 2 ^ 14 : ℝ))) := by
  have hlw : (1073725440#u64 : U64).val = 1073725440 := rfl
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_val : maxWindow = 1073725440 := by unfold maxWindow; decide
  have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
  obtain ⟨i, hi, hout_val⟩ : ∃ i : U64, seq.min64 (TcpEffect.Congestion.timeDiff t_ms k_ms) 2000000#u64 = ok i ∧
      out.val = if t_ms.val < k_ms.val then w_max.val - (TcpEffect.Congestion.cubicOffsetBytes i.val mss.val).val
        else min (w_max.val + (TcpEffect.Congestion.cubicOffsetBytes i.val mss.val).val) maxWindow := by
    rcases (TcpEffect.Congestion.cubic_w_effect _ _ _ _ _).mp h with
      @⟨d, _, before, clamped, _, _, sub⟩ | @⟨d, _, after, clamped, _, _, capped⟩
    · exact ⟨d, clamped, by rw [ite_eq_left before, sub0_val sub]⟩
    · refine ⟨d, clamped, ?_⟩
      rw [ite_eq_right (Nat.not_lt.mpr after), TcpEffect.min64_val capped, sat_add_u64_val, hlw, hmw_val]
      omega
  set delta := TcpEffect.Congestion.timeDiff t_ms k_ms with hdelta_def
  have hdelta_val : delta.val =
      if t_ms.val ≥ k_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val := by
    rw [hdelta_def, TcpEffect.Congestion.timeDiff_val]
  have hi_val : i.val = min delta.val deltaMaxMs := by
    rw [TcpEffect.min64_val hi]; rfl
  obtain ⟨bu, hbu_val⟩ : ∃ bu : Nat, bu = (4 * i.val * i.val * i.val * mss.val) / 10000000000 := ⟨_, rfl⟩
  set bytes := TcpEffect.Congestion.cubicOffsetBytes i.val mss.val with hbytes_def
  have hbytes_val : bytes.val = min bu maxWindow := by
    rw [hbytes_def, TcpEffect.Congestion.cubicOffsetBytes_val, hbu_val, hmw_val]
    have hmul : 4 * (i.val * i.val * i.val) = 4 * i.val * i.val * i.val := by
      simp only [Nat.mul_assoc]
    rw [hmul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt
    rw [hout_val, ite_eq_left hlt]
    omega
  · intro hge
    rw [hout_val, ite_eq_right (Nat.not_lt.mpr hge), hmw_def]
    exact Nat.min_le_right _ _
  · intro heq
    have hnotlt : ¬ (t_ms.val < k_ms.val) := by omega
    have hd0 : delta.val = 0 := by rw [hdelta_val]; split <;> omega
    have hi0 : i.val = 0 := by rw [hi_val, hd0]; simp
    have hbu0 : bu = 0 := by rw [hbu_val, hi0]; simp
    have hb0 : bytes.val = 0 := by rw [hbytes_val, hbu0]; simp
    rw [hout_val, ite_eq_right hnotlt, hb0, Nat.add_zero, hmw_def]
  · intro hwmax ht1 ht2
    dsimp only
    set wReal := TcpProtoSpec.Cubic.wCubic w_max.val ((k_ms.val : ℝ) / 1000)
      mss.val ((t_ms.val : ℝ) / 1000)
    have hdelta_le : delta.val ≤ deltaMaxMs := by
      unfold deltaMaxMs
      rw [hdelta_val]
      split <;> omega
    have hi_eq : i.val = delta.val := by rw [hi_val]; omega
    have hD_pos : (0 : Nat) < 10000000000 := by decide
    set D : ℝ := ((4 * delta.val * delta.val * delta.val * mss.val : Nat) : ℝ) / 10000000000
    have hbu_le : (bu : ℝ) ≤ D := by
      rw [hbu_val, hi_eq]
      exact nat_div_real_le _ _ hD_pos
    have hbu_lt : D < (bu : ℝ) + 1 := by
      rw [hbu_val, hi_eq]
      exact nat_div_real_lt _ _ hD_pos
    have hL_cast : ((maxWindow : Nat) : ℝ) = (65535 * 2 ^ 14 : ℝ) := by
      unfold maxWindow; norm_num
    constructor
    · intro hlt
      have hnotge : ¬ (t_ms.val ≥ k_ms.val) := by omega
      have hd_sub : delta.val = k_ms.val - t_ms.val := by rw [hdelta_val, ite_eq_right hnotge]
      have hwReal_eq : wReal = (w_max.val : ℝ) - D := by
        unfold wReal TcpProtoSpec.Cubic.wCubic TcpProtoSpec.Cubic.C
        have hsubR : (t_ms.val : ℝ) - (k_ms.val : ℝ) = - (delta.val : ℝ) := by
          rw [hd_sub, Nat.cast_sub (le_of_lt hlt)]
          ring
        have htk : (t_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000 = - (delta.val : ℝ) / 1000 := by
          linarith
        rw [htk]
        dsimp only [D]
        push_cast
        ring
      rw [hout_val, ite_eq_left hlt, hwReal_eq]
      by_cases hsat : bu ≤ maxWindow
      · have hb_eq : bytes.val = bu := by rw [hbytes_val]; omega
        rw [hb_eq]
        exact sub0_floor_bounds (by linarith) hbu_le
      · have hb_eq : bytes.val = maxWindow := by rw [hbytes_val]; omega
        have hsub0 : w_max.val - bytes.val = 0 := by rw [hb_eq, hmw_def]; omega
        have hgt : maxWindow < bu := Nat.lt_of_not_le hsat
        have hgtR : ((maxWindow : Nat) : ℝ) < (bu : ℝ) := Nat.cast_lt.mpr hgt
        have hwR : (w_max.val : ℝ) ≤ ((maxWindow : Nat) : ℝ) := by
          rw [hmw_def] at *; exact_mod_cast hwmax
        have hneg : (w_max.val : ℝ) - D ≤ 0 := by linarith
        rw [hsub0, Nat.cast_zero, max_eq_left hneg]
        constructor <;> linarith
    · intro hge
      have hnotlt : ¬ (t_ms.val < k_ms.val) := Nat.not_lt.mpr hge
      have hd_sub : delta.val = t_ms.val - k_ms.val := by rw [hdelta_val, ite_eq_left hge]
      have hwReal_eq : wReal = (w_max.val : ℝ) + D := by
        unfold wReal TcpProtoSpec.Cubic.wCubic TcpProtoSpec.Cubic.C
        have hsubR : (t_ms.val : ℝ) - (k_ms.val : ℝ) = (delta.val : ℝ) := by
          rw [hd_sub, Nat.cast_sub hge]
        have htk : (t_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000 = (delta.val : ℝ) / 1000 := by
          linarith
        rw [htk]
        dsimp only [D]
        push_cast
        ring
      rw [hout_val, ite_eq_right hnotlt, hwReal_eq]
      by_cases hsat : bu ≤ maxWindow
      · have hb_eq : bytes.val = bu := by rw [hbytes_val]; omega
        rw [hb_eq]
        have hsum_lo : (w_max.val : ℝ) + D - 1 < ((w_max.val + bu : Nat) : ℝ) := by
          push_cast; linarith
        have hsum_hi : ((w_max.val + bu : Nat) : ℝ) ≤ (w_max.val : ℝ) + D := by
          push_cast; linarith
        have hbounds := floor_min_nat_bounds (m := maxWindow) hsum_lo hsum_hi
        rwa [hL_cast] at hbounds
      · have hb_eq : bytes.val = maxWindow := by rw [hbytes_val]; omega
        have hmin_eq : min (w_max.val + bytes.val) maxWindow = maxWindow := by
          rw [hb_eq]; exact Nat.min_eq_right (Nat.le_add_left maxWindow w_max.val)
        have hgt : maxWindow < bu := Nat.lt_of_not_le hsat
        have hgtR : ((maxWindow : Nat) : ℝ) < (bu : ℝ) := Nat.cast_lt.mpr hgt
        have hwR_nn : 0 ≤ (w_max.val : ℝ) := Nat.cast_nonneg _
        have hW_gt : (65535 * 2 ^ 14 : ℝ) ≤ (w_max.val : ℝ) + D := by linarith
        rw [hmin_eq, hL_cast, min_eq_right hW_gt]
        constructor <;> linarith

/-! ## 12. `cubic_update_est` (RFC 9438 §4.3 Fig. 4) -/

/-- RFC 9438 §4.3 Figure 4: `congestion.cubic_update_est` refines exact real
`TcpProtoSpec.Cubic.wEstStep` / `WEstStepOk`:
- maintains the remainder invariant `est_rem < 17 * cwnd`;
- satisfies the strict `< 1` byte rounding bound on integer `w_est` relative to
  `min (wEstStep + est_rem / (17 * cwnd)) (65535 * 2^14)`;
- over the non-saturating operating range, satisfies exact zero-drift rational
  conservation `(w_est' + est_rem' / (17 * cwnd)) = wEstStep + est_rem / (17 * cwnd)`
  (and hence exact `WEstStepOk` whenever `est_rem = 0`). -/
theorem cubic_update_est_rfc (cb cb' : congestion.Cubic) (cwnd mss acked : U64)
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb')
    (hcwnd : cwnd.val ≤ 65535 * 2 ^ 14)
    (hmss : mss.val ≤ 65535 * 2 ^ 14)
    (hacked : acked.val ≤ 65535 * 2 ^ 14) :
    (cwnd.val = 0 → cb' = cb) ∧
    (0 < cwnd.val →
      let exactNext :=
        TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val +
          (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ))
      cb'.est_rem.val < 17 * cwnd.val ∧
      min exactNext (65535 * 2 ^ 14 : ℝ) - 1 < (cb'.w_est.val : ℝ) ∧
      (cb'.w_est.val : ℝ) ≤ min exactNext (65535 * 2 ^ 14 : ℝ) ∧
      (exactNext ≤ (65535 * 2 ^ 14 : ℝ) →
        (cb'.w_est.val : ℝ) + (cb'.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) = exactNext) ∧
      (cb.est_rem.val = 0 →
        TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val ≤
          (65535 * 2 ^ 14 : ℝ) →
        TcpProtoSpec.Cubic.WEstStepOk cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val
          ((cb'.w_est.val : ℝ) + (cb'.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ))))) := by
  by_cases hcz : cwnd.val = 0
  · have hcz' : cwnd = 0#u64 := UScalar.eq_of_val_eq (by simpa using hcz)
    rcases (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mp h with _ | ⟨pos, _, _⟩
    · exact ⟨fun _ => rfl, fun hpos => by omega⟩
    · exact absurd hcz' pos
  · have hcnz' : cwnd ≠ 0#u64 := fun hz => hcz (by rw [hz]; rfl)
    rcases (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mp h with isZero | @⟨w_est', _, _, hi9⟩
    · exact absurd isZero hcnz'
    have halpha_val : TcpEffect.Congestion.estAlphaNum cb =
        if cb.w_est.val ≥ cb.cwnd_prior.val then 17 else 9 := by
      unfold TcpEffect.Congestion.estAlphaNum
      split_ifs <;> omega
    have hden_val : TcpEffect.Congestion.estDen cwnd = 17 * cwnd.val := rfl
    have hnum_val : TcpEffect.Congestion.estNum cb mss acked =
        TcpEffect.Congestion.estAlphaNum cb * acked.val * mss.val + cb.est_rem.val := by
      unfold TcpEffect.Congestion.estNum
      omega
    have hmw_val : maxWindow = 1073725440 := by unfold maxWindow; decide
    have halpha_le : TcpEffect.Congestion.estAlphaNum cb ≤ 17 := by rw [halpha_val]; split <;> omega
    have hprod_le : acked.val * mss.val ≤ 1073725440 * 1073725440 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnum_le : TcpEffect.Congestion.estNum cb mss acked ≤ 17 * (1073725440 * 1073725440) + 18446744073709551615 := by
      have hrem_le : cb.est_rem.val < 2 ^ 64 := u64_val_lt cb.est_rem
      have h1 : TcpEffect.Congestion.estAlphaNum cb * acked.val * mss.val = TcpEffect.Congestion.estAlphaNum cb * (acked.val * mss.val) :=
        Nat.mul_assoc _ _ _
      have h2 : TcpEffect.Congestion.estAlphaNum cb * (acked.val * mss.val) ≤ 17 * (1073725440 * 1073725440) :=
        Nat.mul_le_mul halpha_le hprod_le
      omega
    have hden_ge : 17 ≤ TcpEffect.Congestion.estDen cwnd := by omega
    have hi6_lt : TcpEffect.Congestion.estNum cb mss acked / TcpEffect.Congestion.estDen cwnd < 2 ^ 64 := by
      have h1 : TcpEffect.Congestion.estNum cb mss acked / TcpEffect.Congestion.estDen cwnd ≤ TcpEffect.Congestion.estNum cb mss acked / 17 :=
        Nat.div_le_div_left hden_ge (by decide)
      have h2 : TcpEffect.Congestion.estNum cb mss acked / 17 ≤ (17 * (1073725440 * 1073725440) + 18446744073709551615) / 17 :=
        Nat.div_le_div_right hnum_le
      omega
    have hi10_lt : TcpEffect.Congestion.estNum cb mss acked % TcpEffect.Congestion.estDen cwnd < 2 ^ 64 := by
      have h1 : TcpEffect.Congestion.estNum cb mss acked % TcpEffect.Congestion.estDen cwnd < TcpEffect.Congestion.estDen cwnd := Nat.mod_lt _ (by omega)
      omega
    have hinc_val : (TcpEffect.Congestion.estInc cb cwnd mss acked).val = TcpEffect.Congestion.estNum cb mss acked / TcpEffect.Congestion.estDen cwnd := by
      rw [TcpEffect.Congestion.estInc_val]; exact Nat.mod_eq_of_lt hi6_lt
    have hrem_val : (TcpEffect.Congestion.estRem cb cwnd mss acked).val = TcpEffect.Congestion.estNum cb mss acked % TcpEffect.Congestion.estDen cwnd := by
      rw [TcpEffect.Congestion.estRem_val]; exact Nat.mod_eq_of_lt hi10_lt
    have hmw_le : maxWindow ≤ 18446744073709551615 := by rw [hmw_val]; decide
    have hlw : (1073725440#u64 : U64).val = maxWindow := by rw [hmw_val]; rfl
    have hi9_val : w_est'.val = min (cb.w_est.val + TcpEffect.Congestion.estNum cb mss acked / TcpEffect.Congestion.estDen cwnd) maxWindow := by
      rw [TcpEffect.min64_val hi9, sat_add_u64_val, hinc_val, hlw]
      omega
    refine ⟨fun hz => absurd hz hcz, fun hpos => ?_⟩
    dsimp only
    have hden_pos : 0 < (TcpEffect.Congestion.estDen cwnd) := by omega
    have hcwndR_pos : (0 : ℝ) < (cwnd.val : ℝ) := Nat.cast_pos.mpr hpos
    have hcwndR_ne : (cwnd.val : ℝ) ≠ 0 := ne_of_gt hcwndR_pos
    have halphaR : ((TcpEffect.Congestion.estAlphaNum cb : ℝ) / 17) =
        TcpProtoSpec.Cubic.effectiveAlpha cb.w_est.val cb.cwnd_prior.val := by
      unfold TcpProtoSpec.Cubic.effectiveAlpha
      rw [TcpProtoSpec.Cubic.alphaCubic_eq, halpha_val]
      by_cases hge : cb.w_est.val ≥ cb.cwnd_prior.val
      · have hgeR : (cb.w_est.val : ℝ) ≥ (cb.cwnd_prior.val : ℝ) := Nat.cast_le.mpr hge
        rw [ite_eq_left hge, ite_eq_left hgeR]
        norm_num
      · have hnotR : ¬ ((cb.w_est.val : ℝ) ≥ (cb.cwnd_prior.val : ℝ)) :=
          fun hr => hge (Nat.cast_le.mp hr)
        rw [ite_eq_right hge, ite_eq_right hnotR]
        norm_num
    have hexact_eq :
        TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val +
          (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) =
        (cb.w_est.val : ℝ) + ((TcpEffect.Congestion.estNum cb mss acked) : ℝ) / ((TcpEffect.Congestion.estDen cwnd) : ℝ) := by
      unfold TcpProtoSpec.Cubic.wEstStep
      rw [← halphaR, hnum_val, hden_val]
      push_cast
      field_simp [hcwndR_ne]
      ring
    have hL_cast : ((maxWindow : Nat) : ℝ) = (65535 * 2 ^ 14 : ℝ) := by
      unfold maxWindow; norm_num
    have hsum_lo :
        (cb.w_est.val : ℝ) + ((TcpEffect.Congestion.estNum cb mss acked) : ℝ) / ((TcpEffect.Congestion.estDen cwnd) : ℝ) - 1 <
          ((cb.w_est.val + (TcpEffect.Congestion.estNum cb mss acked) / (TcpEffect.Congestion.estDen cwnd) : Nat) : ℝ) := by
      push_cast
      linarith [nat_div_real_lt (TcpEffect.Congestion.estNum cb mss acked) (TcpEffect.Congestion.estDen cwnd) hden_pos]
    have hsum_hi :
        ((cb.w_est.val + (TcpEffect.Congestion.estNum cb mss acked) / (TcpEffect.Congestion.estDen cwnd) : Nat) : ℝ) ≤
          (cb.w_est.val : ℝ) + ((TcpEffect.Congestion.estNum cb mss acked) : ℝ) / ((TcpEffect.Congestion.estDen cwnd) : ℝ) := by
      push_cast
      linarith [nat_div_real_le (TcpEffect.Congestion.estNum cb mss acked) (TcpEffect.Congestion.estDen cwnd) hden_pos]
    have hmin_bounds := floor_min_nat_bounds (m := maxWindow) hsum_lo hsum_hi
    rw [hL_cast] at hmin_bounds
    have hrem_lt : (TcpEffect.Congestion.estRem cb cwnd mss acked).val < 17 * cwnd.val := by
      rw [hrem_val, ← hden_val]
      exact Nat.mod_lt _ hden_pos
    have hcons :
        TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val +
            (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) ≤ (65535 * 2 ^ 14 : ℝ) →
        (w_est'.val : ℝ) + ((TcpEffect.Congestion.estRem cb cwnd mss acked).val : ℝ) / (17 * (cwnd.val : ℝ)) =
          TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val +
            (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) := by
      intro hnosat
      rw [hexact_eq] at hnosat ⊢
      have hle_mwR : ((cb.w_est.val + (TcpEffect.Congestion.estNum cb mss acked) / (TcpEffect.Congestion.estDen cwnd) : Nat) : ℝ) ≤ ((maxWindow : Nat) : ℝ) := by
        rw [hL_cast]; exact le_trans hsum_hi hnosat
      have hle_mw : cb.w_est.val + (TcpEffect.Congestion.estNum cb mss acked) / (TcpEffect.Congestion.estDen cwnd) ≤ maxWindow := Nat.cast_le.mp hle_mwR
      have hi9_eq : w_est'.val = cb.w_est.val + (TcpEffect.Congestion.estNum cb mss acked) / (TcpEffect.Congestion.estDen cwnd) := by rw [hi9_val]; omega
      rw [hi9_eq, hrem_val]
      have h17c : (17 : ℝ) * (cwnd.val : ℝ) = ((TcpEffect.Congestion.estDen cwnd) : ℝ) := by rw [hden_val]; push_cast; ring
      rw [h17c]
      push_cast
      linarith [nat_div_add_mod_real (TcpEffect.Congestion.estNum cb mss acked) (TcpEffect.Congestion.estDen cwnd) hden_pos]
    refine ⟨hrem_lt, ?_, ?_, hcons, ?_⟩
    · rw [hi9_val, hexact_eq]; exact hmin_bounds.1
    · rw [hi9_val, hexact_eq]; exact hmin_bounds.2
    · intro hrem0 hle
      have h0 : (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) = 0 := by rw [hrem0]; simp
      have hcons0 := hcons (by linarith)
      rw [h0, add_zero] at hcons0
      exact ⟨hcwndR_pos, hcons0⟩

theorem cubic_ca_delta_pos_step (c c' : congestion.Congestion) (cb_out cb' : congestion.Cubic)
    (target delta : U64)
    (h : (do
      let i10 ← UScalar.cast .U128 delta * UScalar.cast .U128 c.mss
      let num ← UScalar.cast .U128 cb_out.cwnd_cnt + i10
      let i11 ← num / UScalar.cast .U128 c.cwnd
      let inc ← seq.min64 (UScalar.cast .U64 i11) c.mss
      let i14 ← congestion.LARGEST_WINDOW
      let i15 ← seq.min64 (core.num.U64.saturating_add c.cwnd inc) i14
      let i16 ← num % UScalar.cast .U128 c.cwnd
      ok ({ c with cwnd := i15, duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
        { cb_out with cwnd_cnt := UScalar.cast .U64 i16 })) = ok (c', cb'))
    (hcwnd : c.cwnd.val ≤ 65535 * 2 ^ 14)
    (hmss : c.mss.val ≤ 65535 * 2 ^ 14)
    (hcwnd_pos : 0 < c.cwnd.val)
    (hlo : c.cwnd.val ≤ target.val)
    (hhi32 : (target.val : ℝ) ≤ (3 / 2 : ℝ) * (c.cwnd.val : ℝ))
    (hdelta_val : delta.val = target.val - c.cwnd.val)
    (hdpos : delta.val > 0) :
    c'.recovery = congestion.Recovery.None ∧
    c'.duplicate_acks.val = 0 ∧
    cb'.w_max = cb_out.w_max ∧ cb'.cwnd_epoch = cb_out.cwnd_epoch ∧
    cb'.w_est = cb_out.w_est ∧ cb'.k_ms = cb_out.k_ms ∧
    cb'.t_epoch = cb_out.t_epoch ∧ cb'.epoch_active = cb_out.epoch_active ∧
    cb'.est_rem = cb_out.est_rem ∧
    (cb_out.cwnd_cnt.val < c.cwnd.val →
      (c.cwnd.val : ℝ) +
          TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
          (cb_out.cwnd_cnt.val : ℝ) / (c.cwnd.val : ℝ) ≤ (65535 * 2 ^ 14 : ℝ) →
      (c'.cwnd.val : ℝ) + (cb'.cwnd_cnt.val : ℝ) / (c.cwnd.val : ℝ) =
        (c.cwnd.val : ℝ) +
          TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
          (cb_out.cwnd_cnt.val : ℝ) / (c.cwnd.val : ℝ) ∧
      cb'.cwnd_cnt.val < c.cwnd.val) ∧
    c.cwnd.val ≤ c'.cwnd.val ∧
    c'.cwnd.val ≤ min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14) := by
  obtain ⟨i10, hi10, h⟩ := bind_ok_inv h
  obtain ⟨num, hnum, h⟩ := bind_ok_inv h
  obtain ⟨i11, hi11, h⟩ := bind_ok_inv h
  obtain ⟨inc, hinc, h⟩ := bind_ok_inv h
  obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
  obtain ⟨i15, hi15, h⟩ := bind_ok_inv h
  obtain ⟨i16, hi16, h⟩ := bind_ok_inv h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  have hi10v : i10.val = delta.val * c.mss.val := by
    rw [mul_ok_val hi10, cast_u64_to_u128_val, cast_u64_to_u128_val]
  have hnumv : num.val = cb_out.cwnd_cnt.val + delta.val * c.mss.val := by
    rw [add_ok_val hnum, cast_u64_to_u128_val, hi10v]
  have hi11v : i11.val = num.val / c.cwnd.val := by
    rw [(div_ok_val hi11).2, cast_u64_to_u128_val]
  have hi16v : i16.val = num.val % c.cwnd.val := by
    rw [(rem_ok_val hi16).2, cast_u64_to_u128_val]
  have h2target : 2 * target.val ≤ 3 * c.cwnd.val := by
    have : 2 * (target.val : ℝ) ≤ 3 * (c.cwnd.val : ℝ) := by linarith
    exact_mod_cast this
  have hdelta_le_cwnd : delta.val ≤ c.cwnd.val := by omega
  have hcwnd_ge2 : 2 ≤ c.cwnd.val := by omega
  have hcnt_le : cb_out.cwnd_cnt.val ≤ 18446744073709551615 := by
    have := u64_val_lt cb_out.cwnd_cnt; omega
  have hmw_val : maxWindow = 1073725440 := by unfold maxWindow; decide
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_le : maxWindow ≤ 18446744073709551615 := by rw [hmw_val]; decide
  have hL_cast : ((maxWindow : Nat) : ℝ) = (65535 * 2 ^ 14 : ℝ) := by
    unfold maxWindow; norm_num
  have hdm_div : (delta.val * c.mss.val) / c.cwnd.val ≤ 1073725440 := by
    have h1 : delta.val * c.mss.val ≤ c.cwnd.val * 1073725440 :=
      Nat.mul_le_mul hdelta_le_cwnd (by omega)
    calc (delta.val * c.mss.val) / c.cwnd.val
        ≤ (c.cwnd.val * 1073725440) / c.cwnd.val := Nat.div_le_div_right h1
      _ = 1073725440 := Nat.mul_div_cancel_left _ hcwnd_pos
  have hi11_lt : i11.val < 2 ^ 64 := by
    have hsplit : (cb_out.cwnd_cnt.val + delta.val * c.mss.val) / c.cwnd.val ≤
        cb_out.cwnd_cnt.val / c.cwnd.val + (delta.val * c.mss.val) / c.cwnd.val + 1 := by
      have hdiv1 := Nat.div_add_mod cb_out.cwnd_cnt.val c.cwnd.val
      have hdiv2 := Nat.div_add_mod (delta.val * c.mss.val) c.cwnd.val
      have hm1 := Nat.mod_lt cb_out.cwnd_cnt.val hcwnd_pos
      have hm2 := Nat.mod_lt (delta.val * c.mss.val) hcwnd_pos
      have hsum : cb_out.cwnd_cnt.val + delta.val * c.mss.val <
          c.cwnd.val * (cb_out.cwnd_cnt.val / c.cwnd.val +
            (delta.val * c.mss.val) / c.cwnd.val + 2) := by
        have hmul_dist : c.cwnd.val * (cb_out.cwnd_cnt.val / c.cwnd.val +
            (delta.val * c.mss.val) / c.cwnd.val + 2) =
            c.cwnd.val * (cb_out.cwnd_cnt.val / c.cwnd.val) +
            c.cwnd.val * ((delta.val * c.mss.val) / c.cwnd.val) +
            c.cwnd.val + c.cwnd.val := by
          simp only [Nat.mul_add, Nat.mul_two, Nat.add_assoc]
        omega
      have hlt := (Nat.div_lt_iff_lt_mul hcwnd_pos).mpr
        (by rw [Nat.mul_comm]; exact hsum)
      omega
    have hcnt_div : cb_out.cwnd_cnt.val / c.cwnd.val ≤ 18446744073709551615 / 2 := by
      calc cb_out.cwnd_cnt.val / c.cwnd.val
          ≤ cb_out.cwnd_cnt.val / 2 := Nat.div_le_div_left hcwnd_ge2 (by decide)
        _ ≤ 18446744073709551615 / 2 := Nat.div_le_div_right hcnt_le
    rw [hi11v, hnumv]
    omega
  have hi16_lt : i16.val < 2 ^ 64 := by
    have := Nat.mod_lt num.val hcwnd_pos
    rw [hi16v]
    omega
  have hincv : inc.val = min (num.val / c.cwnd.val) c.mss.val := by
    rw [TcpEffect.min64_val hinc, cast_u128_to_u64_val i11 hi11_lt, hi11v]
  have hi15v : i15.val = min (c.cwnd.val + inc.val) maxWindow := by
    rw [TcpEffect.min64_val hi15, sat_add_u64_val, largest_window_val hi14]
    omega
  have hi17v : (UScalar.cast .U64 i16).val = num.val % c.cwnd.val := by
    rw [cast_u128_to_u64_val i16 hi16_lt, hi16v]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro hcnt_lt hnosat
    have hnum_lt : num.val < c.cwnd.val * (c.mss.val + 1) := by
      have hmul : delta.val * c.mss.val ≤ c.cwnd.val * c.mss.val :=
        Nat.mul_le_mul_right _ hdelta_le_cwnd
      have hdist : c.cwnd.val * (c.mss.val + 1) = c.cwnd.val * c.mss.val + c.cwnd.val := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hdiv_le_mss : num.val / c.cwnd.val ≤ c.mss.val := by
      have hlt := (Nat.div_lt_iff_lt_mul hcwnd_pos).mpr (by rw [Nat.mul_comm]; exact hnum_lt)
      omega
    have hinc_eq : inc.val = num.val / c.cwnd.val := by rw [hincv]; omega
    have hcwndR_ne : (c.cwnd.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum_real :
        (c.cwnd.val : ℝ) + (num.val : ℝ) / (c.cwnd.val : ℝ) =
          (c.cwnd.val : ℝ) +
            TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
            (cb_out.cwnd_cnt.val : ℝ) / (c.cwnd.val : ℝ) := by
      unfold TcpProtoSpec.Cubic.caIncrement
      rw [hnumv, hdelta_val, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlo]
      field_simp [hcwndR_ne]
      ring
    have hle_mwR :
        ((c.cwnd.val + num.val / c.cwnd.val : Nat) : ℝ) ≤ ((maxWindow : Nat) : ℝ) := by
      rw [hL_cast]
      have hle1 : ((num.val / c.cwnd.val : Nat) : ℝ) ≤ (num.val : ℝ) / (c.cwnd.val : ℝ) :=
        nat_div_real_le _ _ hcwnd_pos
      push_cast
      linarith
    have hle_mw : c.cwnd.val + inc.val ≤ maxWindow := by
      rw [hinc_eq]; exact Nat.cast_le.mp hle_mwR
    have hi15_eq : i15.val = c.cwnd.val + num.val / c.cwnd.val := by
      rw [hi15v, ← hinc_eq]; omega
    refine ⟨?_, by rw [hi17v]; exact Nat.mod_lt _ hcwnd_pos⟩
    rw [hi15_eq, hi17v, ← hnum_real]
    push_cast
    linarith [nat_div_add_mod_real num.val c.cwnd.val hcwnd_pos]
  · rw [hi15v, hmw_def]; omega
  · have hinc_le : inc.val ≤ c.mss.val := by rw [hincv]; exact Nat.min_le_right _ _
    rw [hi15v, hmw_def]; omega

#print axioms cubic_w_rfc
#print axioms cubic_update_est_rfc
end TcpLayerCubic
