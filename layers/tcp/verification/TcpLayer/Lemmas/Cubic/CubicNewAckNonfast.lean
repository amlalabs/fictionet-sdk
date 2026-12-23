import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Lemmas.Cubic.CubicDuplicateAckRfc
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Lemmas.Cubic.CubicWRfc
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Congestion.CubicKMs
import TcpLayer.Effect.Congestion.CubicTarget
import TcpLayer.Effect.Congestion.CubicW
import TcpLayer.Effect.Congestion.SlowStartStep
import TcpLayer.Effect.Congestion.CubicNewAck
import TcpProtoSpec.HyStart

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

/-! ## 2. `cubic_k_ms` (RFC 9438 §4.2 Fig. 2) -/

/-- RFC 9438 §4.2 Figure 2: `congestion.cubic_k_ms` refines exact real
`TcpProtoSpec.Cubic.cubicK` / `IsCubicK`:
- returns `0` whenever `w_max ≤ cwnd_epoch` or `mss = 0` (exact `IsCubicK` when `mss > 0`);
- satisfies `k_ms / 1000 ≤ cubicK` for every `cwnd_epoch < w_max`, `mss > 0`;
- over the non-saturating operating range
  `(2_500_000_000 * (w_max - cwnd_epoch)) / mss ≤ 2^64 - 1`, satisfies the
  tight 1 ms error bound `0 ≤ cubicK - k_ms / 1000 < 1 / 1000`. -/
theorem cubic_k_ms_rfc (w_max cwnd_epoch mss k : U64)
    (h : congestion.cubic_k_ms w_max cwnd_epoch mss = ok k) :
    (w_max.val ≤ cwnd_epoch.val ∨ mss.val = 0 → k.val = 0) ∧
    (w_max.val ≤ cwnd_epoch.val → 0 < mss.val →
      TcpProtoSpec.Cubic.IsCubicK w_max.val cwnd_epoch.val mss.val ((k.val : ℝ) / 1000)) ∧
    (cwnd_epoch.val < w_max.val → 0 < mss.val →
      (k.val : ℝ) / 1000 ≤ TcpProtoSpec.Cubic.cubicK w_max.val cwnd_epoch.val mss.val ∧
      ((2500000000 * (w_max.val - cwnd_epoch.val)) / mss.val ≤ 2 ^ 64 - 1 →
        TcpProtoSpec.Cubic.cubicK w_max.val cwnd_epoch.val mss.val <
          (k.val : ℝ) / 1000 + 1 / 1000)) := by
  have hrun := (TcpEffect.Congestion.cubic_k_ms_effect _ _ _ _).mp h
  by_cases hcond : w_max.val ≤ cwnd_epoch.val ∨ mss.val = 0
  · have hk0 : k.val = 0 := by
      cases hrun with
      | zero _ => rfl
      | positive below posMss _ =>
        exfalso
        rcases hcond with hle | hz
        · omega
        · exact posMss (UScalar.eq_of_val_eq (by simpa using hz))
    refine ⟨fun _ => hk0, fun hle hm => ?_, fun hlt hm => by omega⟩
    rw [hk0]
    unfold TcpProtoSpec.Cubic.IsCubicK
    refine ⟨Nat.cast_pos.mpr hm, by norm_num, ?_⟩
    have hsub : (w_max.val : ℝ) - (cwnd_epoch.val : ℝ) ≤ 0 := by
      have : (w_max.val : ℝ) ≤ (cwnd_epoch.val : ℝ) := Nat.cast_le.mpr hle
      linarith
    rw [max_eq_left hsub]
    norm_num
  · have hmss : mss.val ≠ 0 := by omega
    have hlt_w : cwnd_epoch.val < w_max.val := by omega
    have hnotle : ¬ (w_max ≤ cwnd_epoch) := by
      intro hle; exact hcond (Or.inl hle)
    have hnotz : mss ≠ 0#u64 := by
      intro hz; exact hmss (by rw [hz]; rfl)
    have root : congestion.icbrt (TcpEffect.Congestion.cubicKArg w_max cwnd_epoch mss) = ok k := by
      cases hrun with
      | zero triv =>
        exfalso
        rcases triv with hle | hz
        · omega
        · exact hnotz hz
      | positive _ _ root => exact root
    obtain ⟨argN, harg_val⟩ : ∃ a : Nat, a = (2500000000 * (w_max.val - cwnd_epoch.val)) / mss.val :=
      ⟨_, rfl⟩
    have hcap_val : (TcpEffect.Congestion.cubicKArg w_max cwnd_epoch mss).val = min argN (2 ^ 64 - 1) := by
      rw [TcpEffect.Congestion.cubicKArg_val, harg_val, U64.max_eq]
      rfl
    obtain ⟨r, hr, hfloor, -, -⟩ := icbrt_spec (TcpEffect.Congestion.cubicKArg w_max cwnd_epoch mss)
    have hkr : k = r := ok_inj (root.symm.trans hr)
    subst hkr
    refine ⟨fun hc => absurd hc hcond, fun hle _ => by omega, fun _ hmp => ?_⟩
    have hmpR : (0 : ℝ) < (mss.val : ℝ) := Nat.cast_pos.mpr hmp
    have hK_sat := TcpProtoSpec.Cubic.cubicK_satisfies
      (wMax := w_max.val) (cwndEpoch := cwnd_epoch.val) hmpR
    set K := TcpProtoSpec.Cubic.cubicK w_max.val cwnd_epoch.val mss.val
    have hK3_eq : (1000 * K) ^ 3 =
        ((2500000000 * (w_max.val - cwnd_epoch.val) : Nat) : ℝ) / (mss.val : ℝ) := by
      have hC : TcpProtoSpec.Cubic.C = 4 / 10 := rfl
      have hdiff_nn : 0 ≤ (w_max.val : ℝ) - (cwnd_epoch.val : ℝ) := by
        have : (cwnd_epoch.val : ℝ) ≤ (w_max.val : ℝ) := Nat.cast_le.mpr (le_of_lt hlt_w)
        linarith
      have hcs := hK_sat.2.2
      rw [max_eq_right hdiff_nn, ← Nat.cast_sub (le_of_lt hlt_w), hC] at hcs
      have hmss_ne : (mss.val : ℝ) ≠ 0 := ne_of_gt hmpR
      rw [eq_div_iff hmss_ne]
      have hscale : (1000 * K) ^ 3 * (mss.val : ℝ) =
          2500000000 * ((4 / 10 : ℝ) * (mss.val : ℝ) * K ^ 3) := by ring
      rw [hscale, hcs]
      push_cast
      ring
    constructor
    · have hk3_le_arg : k.val * k.val * k.val ≤ argN := by
        have := hfloor.1
        omega
      have hk3R : ((k.val : ℝ)) ^ 3 ≤ (argN : ℝ) := by
        have : ((k.val * k.val * k.val : Nat) : ℝ) ≤ (argN : ℝ) := by
          exact_mod_cast hk3_le_arg
        have hpow : ((k.val * k.val * k.val : Nat) : ℝ) = ((k.val : ℝ)) ^ 3 := by
          push_cast; ring
        linarith
      have harg_le : (argN : ℝ) ≤ (1000 * K) ^ 3 := by
        rw [hK3_eq, harg_val]
        exact nat_div_real_le _ _ hmp
      have hle1000 : (k.val : ℝ) ≤ 1000 * K := le_of_cube_le (le_trans hk3R harg_le)
      linarith
    · intro hnosat
      have hcap_eq : (TcpEffect.Congestion.cubicKArg w_max cwnd_epoch mss).val = argN := by omega
      have harg_lt : argN < (k.val + 1) * (k.val + 1) * (k.val + 1) := by
        rw [← hcap_eq]; exact hfloor.2
      have harg1_le : argN + 1 ≤ (k.val + 1) * (k.val + 1) * (k.val + 1) := harg_lt
      have harg1R : (argN : ℝ) + 1 ≤ ((k.val : ℝ) + 1) ^ 3 := by
        have : ((argN + 1 : Nat) : ℝ) ≤
            (((k.val + 1) * (k.val + 1) * (k.val + 1) : Nat) : ℝ) := by
          exact_mod_cast harg1_le
        have hpow : (((k.val + 1) * (k.val + 1) * (k.val + 1) : Nat) : ℝ) =
            ((k.val : ℝ) + 1) ^ 3 := by
          push_cast; ring
        have hadd : ((argN + 1 : Nat) : ℝ) = (argN : ℝ) + 1 := by push_cast; ring
        linarith
      have hK3_lt : (1000 * K) ^ 3 < (argN : ℝ) + 1 := by
        rw [hK3_eq, harg_val]
        exact nat_div_real_lt _ _ hmp
      have hlt1000 : 1000 * K < (k.val : ℝ) + 1 := lt_of_cube_lt (lt_of_lt_of_le hK3_lt harg1R)
      linarith

/-! ## 4. `cubic_target` (RFC 9438 §4.2) -/

/-- RFC 9438 §4.2: `congestion.cubic_target` unconditionally stays in
`[cwnd, min(3/2 * cwnd, 65535 * 2^14)]`, and over the non-clamped time-delta
range (`w_max ≤ 65535 * 2^14`, `|(t_ms + rtt_ms) - k_ms| ≤ 2_000_000`) refines
`min (TcpProtoSpec.Cubic.targetWindow ...) (65535 * 2^14)` strictly within `1` byte. -/
theorem cubic_target_rfc (cwnd w_max k_ms mss t_ms rtt_ms target : U64)
    (h : congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok target)
    (hcwnd : cwnd.val ≤ 65535 * 2 ^ 14)
    (ht : t_ms.val + rtt_ms.val ≤ 2 ^ 64 - 1) :
    (cwnd.val : ℝ) ≤ (target.val : ℝ) ∧
    (target.val : ℝ) ≤ (3 / 2 : ℝ) * (cwnd.val : ℝ) ∧
    target.val ≤ 65535 * 2 ^ 14 ∧
    (w_max.val ≤ 65535 * 2 ^ 14 →
      t_ms.val + rtt_ms.val ≤ k_ms.val + 2000000 →
      k_ms.val ≤ t_ms.val + rtt_ms.val + 2000000 →
      let tReal := TcpProtoSpec.Cubic.targetWindow cwnd.val w_max.val
        ((k_ms.val : ℝ) / 1000) mss.val ((t_ms.val : ℝ) / 1000) ((rtt_ms.val : ℝ) / 1000)
      min tReal (65535 * 2 ^ 14 : ℝ) - 1 < (target.val : ℝ) ∧
      (target.val : ℝ) < min tReal (65535 * 2 ^ 14 : ℝ) + 1) := by
  obtain ⟨w_next, upper, hw, hupper, htarget_val⟩ : ∃ w_next upper : U64,
      congestion.cubic_w w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) = ok w_next ∧
      seq.min64 (TcpEffect.Congestion.targetCeilingRaw cwnd) 1073725440#u64 = ok upper ∧
      target.val = if w_next.val < cwnd.val then cwnd.val
        else if w_next.val > upper.val then upper.val else w_next.val := by
    rcases (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mp h with
      @⟨w_next, upper, next, cap, below⟩ | @⟨w_next, _, next, cap, aboveFloor, aboveCap⟩ |
      @⟨_, upper, next, cap, aboveFloor, belowCap⟩
    · exact ⟨w_next, upper, next, cap, by rw [ite_eq_left below]⟩
    · exact ⟨w_next, target, next, cap, by
        rw [ite_eq_right (Nat.not_lt.mpr aboveFloor), ite_eq_left aboveCap]⟩
    · exact ⟨target, upper, next, cap, by
        rw [ite_eq_right (Nat.not_lt.mpr aboveFloor), ite_eq_right (Nat.not_lt.mpr belowCap)]⟩
  have ht_val : (core.num.U64.saturating_add t_ms rtt_ms).val = t_ms.val + rtt_ms.val := by
    rw [sat_add_u64_val]; omega
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
  have hupper_val : upper.val = min (cwnd.val + cwnd.val / 2) maxWindow := by
    rw [TcpEffect.min64_val hupper, TcpEffect.Congestion.targetCeilingRaw_val]
    have hlw : (1073725440#u64 : U64).val = maxWindow := by unfold maxWindow; rfl
    rw [hlw, U64.max_eq]
    omega
  have hcwnd_le_upper : cwnd.val ≤ upper.val := by rw [hupper_val, hmw_def]; omega
  have hlo_nat : cwnd.val ≤ target.val := by
    rw [htarget_val]; split <;> [omega; (split <;> omega)]
  have hhi_nat : target.val ≤ upper.val := by
    rw [htarget_val]; split <;> [omega; (split <;> omega)]
  have hhi_cap : target.val ≤ 65535 * 2 ^ 14 := by
    have : upper.val ≤ 65535 * 2 ^ 14 := by rw [hupper_val, hmw_def]; exact Nat.min_le_right _ _
    omega
  have hhi_32 : (target.val : ℝ) ≤ (3 / 2 : ℝ) * (cwnd.val : ℝ) := by
    have h2 : 2 * target.val ≤ 3 * cwnd.val := by
      have : upper.val ≤ cwnd.val + cwnd.val / 2 := by rw [hupper_val]; exact Nat.min_le_left _ _
      omega
    have h2R : 2 * (target.val : ℝ) ≤ 3 * (cwnd.val : ℝ) := by exact_mod_cast h2
    linarith
  refine ⟨Nat.cast_le.mpr hlo_nat, hhi_32, hhi_cap, ?_⟩
  intro hwmax hd1 hd2
  dsimp only
  set tReal := TcpProtoSpec.Cubic.targetWindow cwnd.val w_max.val
    ((k_ms.val : ℝ) / 1000) mss.val ((t_ms.val : ℝ) / 1000) ((rtt_ms.val : ℝ) / 1000)
  have hw_spec := (cubic_w_rfc w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms)
    w_next hw).2.2.2 hwmax (by rw [ht_val]; omega) (by rw [ht_val]; omega)
  dsimp only at hw_spec
  have htr_add : (((core.num.U64.saturating_add t_ms rtt_ms).val : ℝ) / 1000) =
      (t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 := by
    rw [ht_val]; push_cast; ring
  rw [htr_add, ht_val] at hw_spec
  set W := TcpProtoSpec.Cubic.wCubic w_max.val ((k_ms.val : ℝ) / 1000) mss.val
    ((t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000)
  set L : ℝ := 65535 * 2 ^ 14
  have hL_cast : ((maxWindow : Nat) : ℝ) = L := by unfold maxWindow L; norm_num
  have hupper_bounds : min ((3 / 2 : ℝ) * cwnd.val) L - 1 < (upper.val : ℝ) ∧
      (upper.val : ℝ) ≤ min ((3 / 2 : ℝ) * cwnd.val) L := by
    have hdiv_le : ((cwnd.val / 2 : Nat) : ℝ) ≤ (cwnd.val : ℝ) / 2 :=
      nat_div_real_le cwnd.val 2 (by decide)
    have hdiv_lt : (cwnd.val : ℝ) / 2 < ((cwnd.val / 2 : Nat) : ℝ) + 1 :=
      nat_div_real_lt cwnd.val 2 (by decide)
    have hlo : (3 / 2 : ℝ) * cwnd.val - 1 < ((cwnd.val + cwnd.val / 2 : Nat) : ℝ) := by
      push_cast; linarith
    have hhi : ((cwnd.val + cwnd.val / 2 : Nat) : ℝ) ≤ (3 / 2 : ℝ) * cwnd.val := by
      push_cast; linarith
    have hb := floor_min_nat_bounds (m := maxWindow) hlo hhi
    rw [hupper_val]
    rwa [hL_cast] at hb
  have hwnext_bounds : max 0 (min W L) - 1 < (w_next.val : ℝ) ∧
      (w_next.val : ℝ) < max 0 (min W L) + 1 := by
    by_cases hlt : t_ms.val + rtt_ms.val < k_ms.val
    · obtain ⟨hlo, hhi⟩ := hw_spec.1 hlt
      have hW_le : W ≤ L := by
        unfold W TcpProtoSpec.Cubic.wCubic TcpProtoSpec.Cubic.C
        have htk : (t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000 ≤ 0 := by
          have : (t_ms.val : ℝ) + (rtt_ms.val : ℝ) ≤ (k_ms.val : ℝ) := by
            exact_mod_cast (le_of_lt hlt)
          linarith
        have hcube_nonpos :
            ((t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000) ^ 3 ≤ 0 := by
          nlinarith [sq_nonneg ((t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000)]
        have hmss_nn : 0 ≤ (mss.val : ℝ) := Nat.cast_nonneg _
        have hw_leL : (w_max.val : ℝ) ≤ L := by dsimp only [L]; exact_mod_cast hwmax
        nlinarith
      rw [min_eq_left hW_le]
      exact ⟨by linarith, hhi⟩
    · have hge : k_ms.val ≤ t_ms.val + rtt_ms.val := Nat.le_of_not_lt hlt
      obtain ⟨hlo, hhi⟩ := hw_spec.2 hge
      have hW_nn : 0 ≤ W := by
        unfold W TcpProtoSpec.Cubic.wCubic TcpProtoSpec.Cubic.C
        have htk : 0 ≤ (t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000 := by
          have : (k_ms.val : ℝ) ≤ (t_ms.val : ℝ) + (rtt_ms.val : ℝ) := by exact_mod_cast hge
          linarith
        have hcube_nn :
            0 ≤ ((t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000) ^ 3 := by
          nlinarith [sq_nonneg ((t_ms.val : ℝ) / 1000 + (rtt_ms.val : ℝ) / 1000 - (k_ms.val : ℝ) / 1000)]
        have hmss_nn : 0 ≤ (mss.val : ℝ) := Nat.cast_nonneg _
        have hwm_nn : 0 ≤ (w_max.val : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hmin_nn : 0 ≤ min W L := le_min hW_nn (by dsimp only [L]; norm_num)
      rw [max_eq_right hmin_nn]
      exact ⟨hlo, by linarith⟩
  have ht_eq_mm : (target.val : ℝ) = max (cwnd.val : ℝ) (min (upper.val : ℝ) (w_next.val : ℝ)) := by
    rw [htarget_val]
    have hite : ((if w_next.val < cwnd.val then cwnd.val
        else if w_next.val > upper.val then upper.val
        else w_next.val : Nat) : ℝ) =
        if (w_next.val : ℝ) < (cwnd.val : ℝ) then (cwnd.val : ℝ)
        else if (w_next.val : ℝ) > (upper.val : ℝ) then (upper.val : ℝ)
        else (w_next.val : ℝ) := by
      by_cases h1 : w_next.val < cwnd.val
      · rw [ite_eq_left h1, ite_eq_left (Nat.cast_lt.mpr h1)]
      · have h1R : ¬ ((w_next.val : ℝ) < (cwnd.val : ℝ)) := fun hr => h1 (Nat.cast_lt.mp hr)
        rw [ite_eq_right h1, ite_eq_right h1R]
        by_cases h2 : w_next.val > upper.val
        · rw [ite_eq_left h2, ite_eq_left (Nat.cast_lt.mpr h2)]
        · have h2R : ¬ ((w_next.val : ℝ) > (upper.val : ℝ)) := fun hr => h2 (Nat.cast_lt.mp hr)
          rw [ite_eq_right h2, ite_eq_right h2R]
    rw [hite]
    exact target_ite_eq_max_min (Nat.cast_le.mpr hcwnd_le_upper)
  have hmin_tReal : min tReal L =
      max (cwnd.val : ℝ) (min (min ((3 / 2 : ℝ) * cwnd.val) L) (max 0 (min W L))) :=
    min_targetWindow_eq (Nat.cast_nonneg _) (by dsimp only [L]; exact_mod_cast hcwnd)
  rw [ht_eq_mm, hmin_tReal]
  constructor
  · have hlt := clamp_upper_lt (a := (cwnd.val : ℝ))
      (u := min ((3 / 2 : ℝ) * cwnd.val) L) (u' := (upper.val : ℝ))
      (x := max 0 (min W L)) (x' := (w_next.val : ℝ))
      (by linarith [hupper_bounds.1]) (by linarith [hwnext_bounds.1])
    linarith
  · exact clamp_upper_lt (a := (cwnd.val : ℝ))
      (u := (upper.val : ℝ)) (u' := min ((3 / 2 : ℝ) * cwnd.val) L)
      (x := (w_next.val : ℝ)) (x' := max 0 (min W L))
      (by linarith [hupper_bounds.2]) hwnext_bounds.2

/-- What the avoidance epoch an ACK above ssthresh runs in holds: it is active,
`W_est`, the cwnd remainder and the estimate remainder carry over from a running
epoch or start at cwnd and `0`, the application-limited time leaves a running
epoch and no such period stays open, and a new epoch starts at `now` from cwnd, with
`W_max` and `K` set by RFC 9438 section 4.2. -/
theorem cubic_epoch_props (c : congestion.Congestion) (cb e : congestion.Cubic) (now : U64)
    (epoch : TcpEffect.Congestion.CubicEpoch c cb now e) :
    e.epoch_active = true ∧
    e.w_est.val = (if cb.epoch_active then cb.w_est.val else c.cwnd.val) ∧
    e.cwnd_cnt.val = (if cb.epoch_active then cb.cwnd_cnt.val else 0) ∧
    e.est_rem.val = (if cb.epoch_active then cb.est_rem.val else 0) ∧
    e.cwnd_prior = cb.cwnd_prior ∧
    (cb.epoch_active = true →
      e.t_epoch.val = min (cb.t_epoch.val + (now.val - cb.limited_since.val)) (2 ^ 64 - 1)) ∧
    e.limited_since.val = 2 ^ 64 - 1 ∧
    (cb.epoch_active = false →
      e.t_epoch = now ∧ e.cwnd_epoch = c.cwnd ∧
      (cb.w_max.val ≤ c.cwnd.val → e.w_max = c.cwnd ∧ e.k_ms.val = 0) ∧
      (c.cwnd.val < cb.w_max.val →
        e.w_max = cb.w_max ∧
        (0 < c.mss.val →
          (e.k_ms.val : ℝ) / 1000 ≤ TcpProtoSpec.Cubic.cubicK e.w_max.val e.cwnd_epoch.val c.mss.val ∧
          ((2500000000 * (e.w_max.val - e.cwnd_epoch.val)) / c.mss.val ≤ 2 ^ 64 - 1 →
            TcpProtoSpec.Cubic.cubicK e.w_max.val e.cwnd_epoch.val c.mss.val <
              (e.k_ms.val : ℝ) / 1000 + 1 / 1000)))) := by
  cases epoch with
  | running active =>
    refine ⟨active, ?_, ?_, ?_, rfl, fun _ => TcpEffect.Congestion.resumed_t_epoch cb now,
      fictionet_layer_tcp.seq.FAR_val, fun hf => absurd (active.symm.trans hf) (by decide)⟩ <;>
      rw [ite_eq_left active] <;> rfl
  | fresh inactive below =>
    have n : ¬ (cb.epoch_active = true) := by rw [inactive]; decide
    refine ⟨rfl, ?_, ?_, ?_, rfl, fun ht => absurd ht n, fictionet_layer_tcp.seq.FAR_val,
      fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun hlt => ?_⟩⟩
    · rw [ite_eq_right n]
    · rw [ite_eq_right n]; rfl
    · rw [ite_eq_right n]; rfl
    · have : cb.w_max.val ≤ c.cwnd.val := below
      omega
  | freshK inactive above kOf =>
    have n : ¬ (cb.epoch_active = true) := by rw [inactive]; decide
    refine ⟨rfl, ?_, ?_, ?_, rfl, fun ht => absurd ht n, fictionet_layer_tcp.seq.FAR_val,
      fun _ => ⟨rfl, rfl, fun hle => ?_, fun hlt => ⟨rfl, ?_⟩⟩⟩
    · rw [ite_eq_right n]
    · rw [ite_eq_right n]; rfl
    · rw [ite_eq_right n]; rfl
    · have : c.cwnd.val < cb.w_max.val := above
      omega
    · exact (cubic_k_ms_rfc cb.w_max c.cwnd c.mss _ kOf).2.2 hlt

theorem cubic_new_ack_nonfast (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb'))
    (hnf : c.recovery ≠ congestion.Recovery.Fast)
    (hcwnd : c.cwnd.val ≤ 65535 * 2 ^ 14)
    (hmss : c.mss.val ≤ 65535 * 2 ^ 14)
    (hacked : acked.val ≤ 65535 * 2 ^ 14)
    (ht : now.val + rtt_ms.val ≤ 2 ^ 64 - 1) :
    c'.recovery = congestion.Recovery.None ∧
    c'.duplicate_acks.val = 0 ∧
    (c.recovery = congestion.Recovery.Fast →
      c'.cwnd = c.ssthresh ∧ cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = true →
      TcpProtoSpec.Cubic.AppLimitedCwndOk c.cwnd.val c'.cwnd.val ∧
      TcpProtoSpec.Cubic.AppLimitedOk c.cwnd.val ((cb.t_epoch.val : ℝ) / 1000) 0
        cb.epoch_active c'.cwnd.val ((cb'.t_epoch.val : ℝ) / 1000) cb'.epoch_active ∧
      cb'.epoch_active = cb.epoch_active ∧
      cb'.w_est = cb.w_est ∧ cb'.est_rem = cb.est_rem ∧ cb'.cwnd_cnt = cb.cwnd_cnt ∧
      cb'.cwnd_prior = cb.cwnd_prior ∧ cb'.w_max = cb.w_max ∧ cb'.k_ms = cb.k_ms ∧
      cb'.cwnd_epoch = cb.cwnd_epoch ∧
      cb'.limited_since.val = min cb.limited_since.val now.val) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val ≤ c.ssthresh.val →
      c'.cwnd.val = min (c.cwnd.val +
        (if c.ssthresh.val = 1073725440 ∧
            c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615
          then TcpProtoSpec.HyStart.cssIncrease acked.val c.mss.val
          else min acked.val c.mss.val)) (65535 * 2 ^ 14) ∧
      (c.cwnd.val + min acked.val c.mss.val ≤ 65535 * 2 ^ 14 →
        (¬ (c.ssthresh.val = 1073725440 ∧
            c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615) →
          TcpProtoSpec.Cubic.SlowStartOk false c.cwnd.val c.ssthresh.val c.mss.val acked.val
            c'.cwnd.val) ∧
        (c.ssthresh.val = 1073725440 ∧
            c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615 →
          (c'.cwnd.val : ℝ) ≤ c.cwnd.val + min (acked.val : ℝ) (c.mss.val : ℝ) / 4 ∧
          (c.cwnd.val : ℝ) + min (acked.val : ℝ) (c.mss.val : ℝ) / 4 < c'.cwnd.val + 1)) ∧
      cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val > c.ssthresh.val →
      let wEst0 : Nat := if cb.epoch_active then cb.w_est.val else c.cwnd.val
      let rem0 : Nat := if cb.epoch_active then cb.est_rem.val else 0
      let cnt0 : Nat := if cb.epoch_active then cb.cwnd_cnt.val else 0
      let tMs : Nat := now.val - cb'.t_epoch.val
      let tR : ℝ := (tMs : ℝ) / 1000
      let kR : ℝ := (cb'.k_ms.val : ℝ) / 1000
      let rttR : ℝ := (rtt_ms.val : ℝ) / 1000
      let exactEst : ℝ :=
        TcpProtoSpec.Cubic.wEstStep wEst0 cb.cwnd_prior.val c.cwnd.val c.mss.val acked.val +
          (rem0 : ℝ) / (17 * (c.cwnd.val : ℝ))
      cb'.epoch_active = true ∧
      (cb.epoch_active = true →
        cb'.t_epoch.val =
          min (cb.t_epoch.val + (now.val - cb.limited_since.val)) (2 ^ 64 - 1)) ∧
      cb'.limited_since.val = 2 ^ 64 - 1 ∧
      (cb.epoch_active = false →
        cb'.t_epoch = now ∧
        cb'.cwnd_epoch = c.cwnd ∧
        (cb.w_max.val ≤ c.cwnd.val → cb'.w_max = c.cwnd ∧ cb'.k_ms.val = 0) ∧
        (c.cwnd.val < cb.w_max.val →
          cb'.w_max = cb.w_max ∧
          (0 < c.mss.val →
            kR ≤ TcpProtoSpec.Cubic.cubicK cb'.w_max.val cb'.cwnd_epoch.val c.mss.val ∧
            ((2500000000 * (cb'.w_max.val - cb'.cwnd_epoch.val)) / c.mss.val ≤ 2 ^ 64 - 1 →
              TcpProtoSpec.Cubic.cubicK cb'.w_max.val cb'.cwnd_epoch.val c.mss.val <
                kR + 1 / 1000)))) ∧
      cb'.est_rem.val < 17 * c.cwnd.val ∧
      min exactEst (65535 * 2 ^ 14 : ℝ) - 1 < (cb'.w_est.val : ℝ) ∧
      (cb'.w_est.val : ℝ) ≤ min exactEst (65535 * 2 ^ 14 : ℝ) ∧
      (exactEst ≤ (65535 * 2 ^ 14 : ℝ) →
        (cb'.w_est.val : ℝ) + (cb'.est_rem.val : ℝ) / (17 * (c.cwnd.val : ℝ)) = exactEst) ∧
      ∃ w_now,
        congestion.cubic_w cb'.w_max cb'.k_ms c.mss
          (core.num.U64.saturating_sub now cb'.t_epoch) = ok w_now ∧
        (w_now.val < cb'.w_est.val →
          (c'.cwnd.val : ℝ) = max (c.cwnd.val : ℝ) (cb'.w_est.val : ℝ) ∧
          cb'.cwnd_cnt.val = cnt0 ∧
          (TcpProtoSpec.Cubic.wCubic cb'.w_max.val kR c.mss.val tR < cb'.w_est.val →
            TcpProtoSpec.Cubic.RenoFriendlyOk c.cwnd.val cb'.w_max.val kR c.mss.val tR
              cb'.w_est.val c'.cwnd.val)) ∧
        (¬ (w_now.val < cb'.w_est.val) →
          ∃ target,
            congestion.cubic_target c.cwnd cb'.w_max cb'.k_ms c.mss
              (core.num.U64.saturating_sub now cb'.t_epoch) rtt_ms = ok target ∧
            (c.cwnd.val : ℝ) ≤ (target.val : ℝ) ∧
            (target.val : ℝ) ≤ (3 / 2 : ℝ) * (c.cwnd.val : ℝ) ∧
            (cb'.w_max.val ≤ 65535 * 2 ^ 14 →
              tMs + rtt_ms.val ≤ cb'.k_ms.val + 2000000 →
              cb'.k_ms.val ≤ tMs + rtt_ms.val + 2000000 →
              min (TcpProtoSpec.Cubic.targetWindow c.cwnd.val cb'.w_max.val kR c.mss.val tR rttR)
                  (65535 * 2 ^ 14 : ℝ) - 1 < (target.val : ℝ) ∧
              (target.val : ℝ) <
                min (TcpProtoSpec.Cubic.targetWindow c.cwnd.val cb'.w_max.val kR c.mss.val tR rttR)
                  (65535 * 2 ^ 14 : ℝ) + 1) ∧
            (cnt0 < c.cwnd.val →
              (c.cwnd.val : ℝ) +
                  TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
                  (cnt0 : ℝ) / (c.cwnd.val : ℝ) ≤ (65535 * 2 ^ 14 : ℝ) →
              (c'.cwnd.val : ℝ) + (cb'.cwnd_cnt.val : ℝ) / (c.cwnd.val : ℝ) =
                (c.cwnd.val : ℝ) +
                  TcpProtoSpec.Cubic.caIncrement c.cwnd.val target.val c.mss.val +
                  (cnt0 : ℝ) / (c.cwnd.val : ℝ) ∧
              cb'.cwnd_cnt.val < c.cwnd.val) ∧
            c.cwnd.val ≤ c'.cwnd.val ∧
            c'.cwnd.val ≤ min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14))) := by
  have nz : acked ≠ 0#u64 → acked.val ≠ 0 := fun nonzero h0 =>
    nonzero (UScalar.eq_of_val_eq (by rw [h0]; rfl))
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt_ms now app_limited
      (c', cb')).mp h with
  | fast inFast => exact absurd inFast hnf
  | nothing _ zero =>
    have haz : acked.val = 0 := by rw [zero]; rfl
    exact ⟨rfl, rfl, fun hf => absurd hf hnf,
      fun _ hpos => by omega, fun _ hpos => by omega, fun _ hpos => by omega⟩
  | appLimited _ _ happ =>
    exact ⟨rfl, rfl, fun hf => absurd hf hnf,
      fun _ _ _ => ⟨rfl, ⟨rfl, fun active => Or.inr ⟨active, (add_zero _).symm⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        TcpEffect.lesser_val _ _⟩,
      fun _ _ hfa => by rw [happ] at hfa; exact absurd hfa (by decide),
      fun _ _ hfa => by rw [happ] at hfa; exact absurd hfa (by decide)⟩
  | slow _ _ happf hss =>
    have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
    have stepVal := TcpEffect.Congestion.slowStartStep_val c acked
    have cssIff := TcpEffect.Congestion.inCss_true c
    simp only [congestion.NO_RTT_val] at cssIff
    have hi3_val : (TcpEffect.Congestion.grown c (TcpEffect.Congestion.slowStartStep c acked)).val =
        min (c.cwnd.val +
          (if c.ssthresh.val = 1073725440 ∧
              c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615
            then TcpProtoSpec.HyStart.cssIncrease acked.val c.mss.val
            else min acked.val c.mss.val)) (65535 * 2 ^ 14) := by
      rw [TcpEffect.Congestion.grown_val, stepVal]
      unfold TcpProtoSpec.HyStart.cssIncrease TcpProtoSpec.HyStart.cssGrowthDivisor
      by_cases css : c.ssthresh.val = 1073725440 ∧
          c.hystart.css_baseline_min_rtt.val ≠ 18446744073709551615
      · have e : TcpEffect.Congestion.inCss c = true := cssIff.mpr css
        rw [ite_eq_left css, e]
        simp only [↓reduceIte]
        omega
      · have e : TcpEffect.Congestion.inCss c = false := by
          cases ec : TcpEffect.Congestion.inCss c
          · rfl
          · exact absurd (cssIff.mp ec) css
        rw [ite_eq_right css, e]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
    have hle : c.cwnd.val ≤ c.ssthresh.val := hss
    refine ⟨rfl, rfl, fun hf => absurd hf hnf,
      fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
      fun _ _ _ _ => ⟨hi3_val, fun hnosat => ⟨fun notCss => ?_, fun css => ?_⟩, rfl⟩,
      fun _ _ _ hgt => by omega⟩
    · unfold TcpProtoSpec.Cubic.SlowStartOk
      intro _
      rw [ite_eq_right notCss] at hi3_val
      have heq : (TcpEffect.Congestion.grown c (TcpEffect.Congestion.slowStartStep c acked)).val =
          c.cwnd.val + min acked.val c.mss.val := by rw [hi3_val]; omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      show (((TcpEffect.Congestion.grown c (TcpEffect.Congestion.slowStartStep c acked)).val : ℕ) : ℝ) = _
      rw [heq, Nat.cast_add, Nat.cast_min]
    · rw [ite_eq_left css] at hi3_val
      unfold TcpProtoSpec.HyStart.cssIncrease TcpProtoSpec.HyStart.cssGrowthDivisor at hi3_val
      have heq : (TcpEffect.Congestion.grown c (TcpEffect.Congestion.slowStartStep c acked)).val =
          c.cwnd.val + min acked.val c.mss.val / 4 := by
        rw [hi3_val]; omega
      have hq := Nat.div_add_mod (min acked.val c.mss.val) 4
      have hr := Nat.mod_lt (min acked.val c.mss.val) (by norm_num : 0 < 4)
      have hm : ((min acked.val c.mss.val : ℕ) : ℝ) = min (acked.val : ℝ) (c.mss.val : ℝ) :=
        Nat.cast_min _ _
      show (((TcpEffect.Congestion.grown c (TcpEffect.Congestion.slowStartStep c acked)).val : ℕ) : ℝ) ≤ _ ∧
        _ < (((TcpEffect.Congestion.grown c (TcpEffect.Congestion.slowStartStep c acked)).val : ℕ) : ℝ) + 1
      rw [heq, ← hm]
      constructor
      · have : ((min acked.val c.mss.val / 4 : ℕ) : ℝ) ≤ ((min acked.val c.mss.val : ℕ) : ℝ) / 4 :=
          Nat.cast_div_le
        push_cast
        linarith
      · have h4 : ((min acked.val c.mss.val : ℕ) : ℝ) =
            4 * ((min acked.val c.mss.val / 4 : ℕ) : ℝ) + ((min acked.val c.mss.val % 4 : ℕ) : ℝ) := by
          exact_mod_cast hq.symm
        have h3 : ((min acked.val c.mss.val % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hr
        push_cast
        linarith
  | @friendly e _ t_ms w_now _ _ happf hss epoch ht_ms hcb' hw_now hreno =>
    have hgt_ss : c.cwnd.val > c.ssthresh.val := hss
    have hcwnd_pos : 0 < c.cwnd.val := by omega
    obtain ⟨hb1, hi2_eq, hi5_eq, hi6_eq, hprior, hresumed, hfar, hinit_false⟩ :=
      cubic_epoch_props c cb e now epoch
    obtain ⟨hcb_wm, hcb_ce, hcb_k, hcb_te, hcb_act, hcb_cnt, hcb_ls⟩ :=
      cubic_update_est_fields e cb' c.cwnd c.mss acked hcb'
    have hwest := (cubic_update_est_rfc e cb' c.cwnd c.mss acked hcb' hcwnd hmss hacked).2
      hcwnd_pos
    dsimp only at hwest
    rw [hi2_eq, hi6_eq, hprior] at hwest
    obtain ⟨hrem_lt, hwest_lo, hwest_hi, hwest_cons, -⟩ := hwest
    have ht_ms_eq : t_ms = core.num.U64.saturating_sub now cb'.t_epoch := by
      rw [hcb_te]; exact sub0_eq ht_ms
    have hw_now' : congestion.cubic_w cb'.w_max cb'.k_ms c.mss
        (core.num.U64.saturating_sub now cb'.t_epoch) = ok w_now := by
      rwa [← ht_ms_eq]
    have hreno' : w_now.val < cb'.w_est.val := hreno
    have hi7R : ((TcpEffect.greater c.cwnd cb'.w_est).val : ℝ) =
        max (c.cwnd.val : ℝ) (cb'.w_est.val : ℝ) := by
      rw [TcpEffect.greater_val, Nat.cast_max]
    refine ⟨rfl, rfl, fun hf => absurd hf hnf,
      fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
      fun _ _ _ hle => by omega,
      fun _ _ _ _ => ?_⟩
    dsimp only
    refine ⟨by rw [hcb_act, hb1], fun active => (congrArg (·.val) hcb_te).trans (hresumed active),
      (congrArg (·.val) hcb_ls).trans hfar, ?_, hrem_lt, hwest_lo, hwest_hi, hwest_cons,
      w_now, hw_now', ?_, fun hnot => absurd hreno' hnot⟩
    · intro hactf
      obtain ⟨ht1, hce1, hle_case, hlt_case⟩ := hinit_false hactf
      rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
      exact ⟨ht1, hce1, hle_case, hlt_case⟩
    · intro _
      refine ⟨hi7R, by rw [hcb_cnt, hi5_eq], fun hltR => ?_⟩
      exact ⟨Nat.cast_pos.mpr hcwnd_pos, hltR, hi7R⟩
  | @concave e cb_out t_ms w_now target delta p num q r _ _ happf hss epoch ht_ms hcb_out hw_now
      hreno htarget hdelta grows mul add div rem =>
    have hgt_ss : c.cwnd.val > c.ssthresh.val := hss
    have hcwnd_pos : 0 < c.cwnd.val := by omega
    obtain ⟨hb1, hi2_eq, hi5_eq, hi6_eq, hprior, hresumed, hfar, hinit_false⟩ :=
      cubic_epoch_props c cb e now epoch
    obtain ⟨hcb_wm, hcb_ce, hcb_k, hcb_te, hcb_act, hcb_cnt, hcb_ls⟩ :=
      cubic_update_est_fields e cb_out c.cwnd c.mss acked hcb_out
    have hwest := (cubic_update_est_rfc e cb_out c.cwnd c.mss acked hcb_out hcwnd hmss hacked).2
      hcwnd_pos
    dsimp only at hwest
    rw [hi2_eq, hi6_eq, hprior] at hwest
    obtain ⟨hrem_lt, hwest_lo, hwest_hi, hwest_cons, -⟩ := hwest
    have ht_ms_eq : t_ms = core.num.U64.saturating_sub now cb_out.t_epoch := by
      rw [hcb_te]; exact sub0_eq ht_ms
    have ht_ms_val : t_ms.val = now.val - cb_out.t_epoch.val := by
      rw [hcb_te]; exact sub0_val ht_ms
    have hw_now' : congestion.cubic_w cb_out.w_max cb_out.k_ms c.mss
        (core.num.U64.saturating_sub now cb_out.t_epoch) = ok w_now := by
      rwa [← ht_ms_eq]
    have hnot_reno : ¬ (w_now.val < cb_out.w_est.val) := hreno
    have ht_add : t_ms.val + rtt_ms.val ≤ 2 ^ 64 - 1 := by omega
    obtain ⟨ht_loR, ht_hi32, -, ht_err⟩ :=
      cubic_target_rfc c.cwnd cb_out.w_max cb_out.k_ms c.mss t_ms rtt_ms target htarget hcwnd ht_add
    have htarget' : congestion.cubic_target c.cwnd cb_out.w_max cb_out.k_ms c.mss
        (core.num.U64.saturating_sub now cb_out.t_epoch) rtt_ms = ok target := by
      rwa [← ht_ms_eq]
    have hdelta_val : delta.val = target.val - c.cwnd.val := sub0_val hdelta
    have hcwnd_le_target : c.cwnd.val ≤ target.val := Nat.cast_le.mp ht_loR
    have hblock : (do
        let i10 ← UScalar.cast .U128 delta * UScalar.cast .U128 c.mss
        let num ← UScalar.cast .U128 cb_out.cwnd_cnt + i10
        let i11 ← num / UScalar.cast .U128 c.cwnd
        let inc ← seq.min64 (UScalar.cast .U64 i11) c.mss
        let i14 ← congestion.LARGEST_WINDOW
        let i15 ← seq.min64 (core.num.U64.saturating_add c.cwnd inc) i14
        let i16 ← num % UScalar.cast .U128 c.cwnd
        ok ({ c with cwnd := i15, duplicate_acks := 0#u64, recovery := congestion.Recovery.None },
          { cb_out with cwnd_cnt := UScalar.cast .U64 i16 })) =
        ok (TcpEffect.Congestion.acked c
            (TcpEffect.Congestion.grown c (TcpEffect.lesser (UScalar.cast .U64 q) c.mss)),
          { cb_out with cwnd_cnt := UScalar.cast .U64 r }) := by
      simp only [mul, add, div, rem, bind_ok, TcpEffect.min64_eq, congestion.LARGEST_WINDOW_eq]
      rfl
    obtain ⟨hrec, hdup, hfwm, hfce, hfwe, hfk, hfte, hfact, hfrem, hcons, hge_c, hle_m⟩ :=
      cubic_ca_delta_pos_step c _ cb_out _ target delta hblock
        hcwnd hmss hcwnd_pos hcwnd_le_target ht_hi32 hdelta_val grows.1
    refine ⟨hrec, hdup, fun hf => absurd hf hnf,
      fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
      fun _ _ _ hle => by omega,
      fun _ _ _ _ => ?_⟩
    dsimp only
    rw [hfwm, hfce, hfwe, hfk, hfte, hfact, hfrem]
    refine ⟨by rw [hcb_act, hb1], fun active => (congrArg (·.val) hcb_te).trans (hresumed active),
      (congrArg (·.val) hcb_ls).trans hfar, ?_, hrem_lt, hwest_lo, hwest_hi, hwest_cons,
      w_now, hw_now', fun hlt => absurd hlt hnot_reno, fun _ => ?_⟩
    · intro hactf
      obtain ⟨ht1, hce1, hle_case, hlt_case⟩ := hinit_false hactf
      rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
      exact ⟨ht1, hce1, hle_case, hlt_case⟩
    · refine ⟨target, htarget', ht_loR, ht_hi32, ?_, ?_, hge_c, hle_m⟩
      · intro hwm hd1 hd2
        have hte := ht_err hwm (by omega) (by omega)
        dsimp only at hte
        rwa [ht_ms_val] at hte
      · intro hcnt_lt hnosat
        have hcnt_eq : cb_out.cwnd_cnt.val =
            if cb.epoch_active = true then cb.cwnd_cnt.val else 0 := by
          rw [hcb_cnt, hi5_eq]
        rw [← hcnt_eq] at hcnt_lt hnosat ⊢
        exact hcons hcnt_lt hnosat
  | @flat e _ t_ms w_now target delta _ _ happf hss epoch ht_ms hcb' hw_now
      hreno htarget hdelta stays =>
    have hgt_ss : c.cwnd.val > c.ssthresh.val := hss
    have hcwnd_pos : 0 < c.cwnd.val := by omega
    obtain ⟨hb1, hi2_eq, hi5_eq, hi6_eq, hprior, hresumed, hfar, hinit_false⟩ :=
      cubic_epoch_props c cb e now epoch
    obtain ⟨hcb_wm, hcb_ce, hcb_k, hcb_te, hcb_act, hcb_cnt, hcb_ls⟩ :=
      cubic_update_est_fields e cb' c.cwnd c.mss acked hcb'
    have hwest := (cubic_update_est_rfc e cb' c.cwnd c.mss acked hcb' hcwnd hmss hacked).2
      hcwnd_pos
    dsimp only at hwest
    rw [hi2_eq, hi6_eq, hprior] at hwest
    obtain ⟨hrem_lt, hwest_lo, hwest_hi, hwest_cons, -⟩ := hwest
    have ht_ms_eq : t_ms = core.num.U64.saturating_sub now cb'.t_epoch := by
      rw [hcb_te]; exact sub0_eq ht_ms
    have ht_ms_val : t_ms.val = now.val - cb'.t_epoch.val := by
      rw [hcb_te]; exact sub0_val ht_ms
    have hw_now' : congestion.cubic_w cb'.w_max cb'.k_ms c.mss
        (core.num.U64.saturating_sub now cb'.t_epoch) = ok w_now := by
      rwa [← ht_ms_eq]
    have hnot_reno : ¬ (w_now.val < cb'.w_est.val) := hreno
    have ht_add : t_ms.val + rtt_ms.val ≤ 2 ^ 64 - 1 := by omega
    obtain ⟨ht_loR, ht_hi32, -, ht_err⟩ :=
      cubic_target_rfc c.cwnd cb'.w_max cb'.k_ms c.mss t_ms rtt_ms target htarget hcwnd ht_add
    have htarget' : congestion.cubic_target c.cwnd cb'.w_max cb'.k_ms c.mss
        (core.num.U64.saturating_sub now cb'.t_epoch) rtt_ms = ok target := by
      rwa [← ht_ms_eq]
    have hdelta_val : delta.val = target.val - c.cwnd.val := sub0_val hdelta
    have hcwnd_le_target : c.cwnd.val ≤ target.val := Nat.cast_le.mp ht_loR
    have hd0 : delta.val = 0 := by
      have hc0 : (0#u64 : U64) < c.cwnd := hcwnd_pos
      have : ¬ (0 < delta.val) := fun hp => stays ⟨hp, hc0⟩
      omega
    have ht_eq_c : target.val = c.cwnd.val := by omega
    refine ⟨rfl, rfl, fun hf => absurd hf hnf,
      fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
      fun _ _ _ hle => by omega,
      fun _ _ _ _ => ?_⟩
    dsimp only
    refine ⟨by rw [hcb_act, hb1], fun active => (congrArg (·.val) hcb_te).trans (hresumed active),
      (congrArg (·.val) hcb_ls).trans hfar, ?_, hrem_lt, hwest_lo, hwest_hi, hwest_cons,
      w_now, hw_now', fun hlt => absurd hlt hnot_reno, fun _ => ?_⟩
    · intro hactf
      obtain ⟨ht1, hce1, hle_case, hlt_case⟩ := hinit_false hactf
      rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
      exact ⟨ht1, hce1, hle_case, hlt_case⟩
    · refine ⟨target, htarget', ht_loR, ht_hi32, ?_, ?_, le_refl _, by
        show c.cwnd.val ≤ min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14)
        omega⟩
      · intro hwm hd1 hd2
        have hte := ht_err hwm (by omega) (by omega)
        dsimp only at hte
        rwa [ht_ms_val] at hte
      · intro hcnt_lt _
        refine ⟨?_, by rw [hcb_cnt, hi5_eq]; exact hcnt_lt⟩
        unfold TcpProtoSpec.Cubic.caIncrement
        rw [ht_eq_c, hcb_cnt, hi5_eq]
        dsimp only [TcpEffect.Congestion.acked]
        ring

end TcpLayerCubic
