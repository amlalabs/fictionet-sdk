import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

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

/-- Exact integer floor cube root: `congestion.icbrt n` always returns `ok r`
with `r^3 ≤ n < (r + 1)^3`, and hence strictly within `1` of the real cube root
`TcpProtoSpec.Cubic.cubicKSegs (C * n) 0 = n^(1/3)`. -/
theorem icbrt_spec (n : U64) :
    ∃ r, congestion.icbrt n = ok r ∧
      (r.val * r.val * r.val ≤ n.val ∧ n.val < (r.val + 1) * (r.val + 1) * (r.val + 1)) ∧
      (r.val : ℝ) ≤ TcpProtoSpec.Cubic.cubicKSegs (TcpProtoSpec.Cubic.C * (n.val : ℝ)) 0 ∧
      TcpProtoSpec.Cubic.cubicKSegs (TcpProtoSpec.Cubic.C * (n.val : ℝ)) 0 < (r.val : ℝ) + 1 := by
  unfold congestion.icbrt
  have hn : n.val < 2 ^ 64 := u64_val_lt n
  obtain ⟨r, hr, hlo, hhi⟩ := icbrt_loop_spec n 2642246 0#u64 2642246#u64
    (by decide) (by decide) (by decide)
    (by change 0 * 0 * 0 ≤ n.val; omega)
    (by
      have h2642246 : (2642246#u64 : U64).val = 2642246 := rfl
      rw [h2642246]
      omega)
  have hk3 : (TcpProtoSpec.Cubic.cubicKSegs (TcpProtoSpec.Cubic.C * (n.val : ℝ)) 0) ^ 3 =
      (n.val : ℝ) := by
    have hk := TcpProtoSpec.Cubic.cubicKSegs_satisfies (TcpProtoSpec.Cubic.C * (n.val : ℝ)) 0
    have hnn : 0 ≤ TcpProtoSpec.Cubic.C * (n.val : ℝ) - 0 := by
      have hC : TcpProtoSpec.Cubic.C = 4 / 10 := rfl
      rw [hC]; linarith [Nat.cast_nonneg (α := ℝ) n.val]
    have h2 := hk.2
    rw [max_eq_right hnn, sub_zero] at h2
    exact mul_left_cancel₀ (by unfold TcpProtoSpec.Cubic.C; norm_num) h2
  refine ⟨r, hr, ⟨hlo, hhi⟩, ?_, ?_⟩
  · have hloR : ((r.val : ℝ)) ^ 3 ≤ (n.val : ℝ) := by
      have : ((r.val * r.val * r.val : Nat) : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast hlo
      have hpow : ((r.val * r.val * r.val : Nat) : ℝ) = ((r.val : ℝ)) ^ 3 := by
        push_cast; ring
      linarith
    exact le_of_cube_le (by linarith)
  · have hhiR : (n.val : ℝ) < ((r.val : ℝ) + 1) ^ 3 := by
      have : (n.val : ℝ) < (((r.val + 1) * (r.val + 1) * (r.val + 1) : Nat) : ℝ) := by
        exact_mod_cast hhi
      have hpow : (((r.val + 1) * (r.val + 1) * (r.val + 1) : Nat) : ℝ) =
          ((r.val : ℝ) + 1) ^ 3 := by
        push_cast; ring
      linarith
    exact lt_of_cube_lt (by linarith)

/-! ## 7. `cubic_on_loss` (RFC 9438 §§4.6, 4.7) -/

/-- RFC 9438 §§4.6 and 4.7: `congestion.cubic_on_loss` refines an exact real
`TcpProtoSpec.Cubic.LossDecreaseOk` transition within `< 1` byte on truncated
fields (`w_max`, `ssthresh`, `cwnd`) and exact equality on `cwnd_prior` and
`epoch_active`. -/
theorem cubic_on_loss_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight : U64)
    (h : congestion.cubic_on_loss c cb flight = ok (c', cb')) :
    ∃ s_rfc : TcpProtoSpec.Cubic.State,
      TcpProtoSpec.Cubic.LossDecreaseOk cb⟦c, cb⟧ flight.val s_rfc ∧
      s_rfc.wMax - 1 < (cb'.w_max.val : ℝ) ∧ (cb'.w_max.val : ℝ) ≤ s_rfc.wMax ∧
      (cb'.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
      s_rfc.ssthresh - 1 < (c'.ssthresh.val : ℝ) ∧ (c'.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
      s_rfc.cwnd - 1 < (c'.cwnd.val : ℝ) ∧ (c'.cwnd.val : ℝ) ≤ s_rfc.cwnd ∧
      c'.cwnd = c'.ssthresh ∧
      2 * c.mss.val ≤ c'.cwnd.val ∧
      2 * c.mss.val ≤ c'.ssthresh.val ∧
      cb'.epoch_active = false := by
  unfold congestion.cubic_on_loss at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨th, hth, h⟩ := bind_ok_inv h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  obtain ⟨hfc_lo, hfc_hi, -⟩ := cubic_w_max_update_rfc c.cwnd cb.w_max cb.fast_convergence i hi
  obtain ⟨hth_lo, hth_hi, hth_ge⟩ := cubic_ssthresh_rfc flight c.mss th hth
  refine ⟨{ cb⟦c, cb⟧ with
    wMax := TcpProtoSpec.Cubic.fastConvergenceWMax c.cwnd.val cb.w_max.val cb.fast_convergence,
    cwndPrior := c.cwnd.val,
    ssthresh := TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val,
    cwnd := TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val,
    epochActive := false }, ?_, hfc_lo, hfc_hi, rfl, hth_lo, hth_hi, hth_lo, hth_hi,
    rfl, hth_ge, hth_ge, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, le_max_right _ _, le_max_right _ _, rfl⟩

/-! ## 8. `cubic_on_ece` (RFC 9438 §4.6 Fig. 5) -/

/-- RFC 9438 §4.6 Figure 5: `congestion.cubic_on_ece` refines an exact real
`TcpProtoSpec.Cubic.EceDecreaseOk` transition within `< 1` byte on truncated
fields (`w_max`, `cwnd`, `ssthresh`), allowing `cwnd = 1 * SMSS` while keeping
`ssthresh ≥ 2 * SMSS`. -/
theorem cubic_on_ece_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight : U64)
    (h : congestion.cubic_on_ece c cb flight = ok (c', cb')) :
    ∃ s_rfc : TcpProtoSpec.Cubic.State,
      TcpProtoSpec.Cubic.EceDecreaseOk cb⟦c, cb⟧ flight.val s_rfc ∧
      s_rfc.wMax - 1 < (cb'.w_max.val : ℝ) ∧ (cb'.w_max.val : ℝ) ≤ s_rfc.wMax ∧
      (cb'.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
      s_rfc.cwnd - 1 < (c'.cwnd.val : ℝ) ∧ (c'.cwnd.val : ℝ) ≤ s_rfc.cwnd ∧
      s_rfc.ssthresh - 1 < (c'.ssthresh.val : ℝ) ∧ (c'.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
      c.mss.val ≤ c'.cwnd.val ∧
      2 * c.mss.val ≤ c'.ssthresh.val ∧
      cb'.epoch_active = false := by
  unfold congestion.cubic_on_ece at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  obtain ⟨hfc_lo, hfc_hi, -⟩ := cubic_w_max_update_rfc c.cwnd cb.w_max cb.fast_convergence i hi
  have hi2v : i2.val = flight.val * 7 := by
    rw [mul_ok_val hi2, cast_u64_to_u128_val]; rfl
  have hi3v : i3.val = (flight.val * 7) / 10 := by
    rw [(div_ok_val hi3).2, hi2v]; rfl
  have hfl_lt : flight.val < 2 ^ 64 := u64_val_lt flight
  have hraw : (UScalar.cast .U64 i3).val = (flight.val * 7) / 10 := by
    rw [cast_u128_to_u64_val i3 (by omega), hi3v]
  have hi4v : i4.val = max ((flight.val * 7) / 10) c.mss.val := by
    rw [TcpEffect.max64_val hi4, hraw]
  have hi5v : i5.val = 2 * c.mss.val := by rw [mul_ok_val hi5]; rfl
  have hi6v : i6.val = max ((flight.val * 7) / 10) (2 * c.mss.val) := by
    rw [TcpEffect.max64_val hi6, hraw, hi5v]
  have hmul : (flight.val : ℝ) * ((7 : ℝ) / 10) = ((flight.val * 7 : Nat) : ℝ) / 10 := by
    push_cast; ring
  have h2m : (2 : ℝ) * (c.mss.val : ℝ) = ((2 * c.mss.val : Nat) : ℝ) := by push_cast; ring
  have hcw_bounds : TcpProtoSpec.Cubic.cubicEceCwnd flight.val c.mss.val - 1 < (i4.val : ℝ) ∧
      (i4.val : ℝ) ≤ TcpProtoSpec.Cubic.cubicEceCwnd flight.val c.mss.val := by
    unfold TcpProtoSpec.Cubic.cubicEceCwnd TcpProtoSpec.Cubic.betaCubic
    rw [hi4v, hmul]
    exact floor_max_nat_bounds (m := c.mss.val)
      (by linarith [nat_div_real_lt (flight.val * 7) 10 (by decide)])
      (nat_div_real_le (flight.val * 7) 10 (by decide))
  have hss_bounds : TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val - 1 < (i6.val : ℝ) ∧
      (i6.val : ℝ) ≤ TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val := by
    unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic
    rw [hi6v, hmul, h2m]
    exact floor_max_nat_bounds (m := 2 * c.mss.val)
      (by linarith [nat_div_real_lt (flight.val * 7) 10 (by decide)])
      (nat_div_real_le (flight.val * 7) 10 (by decide))
  refine ⟨{ cb⟦c, cb⟧ with
    wMax := TcpProtoSpec.Cubic.fastConvergenceWMax c.cwnd.val cb.w_max.val cb.fast_convergence,
    cwndPrior := c.cwnd.val,
    cwnd := TcpProtoSpec.Cubic.cubicEceCwnd flight.val c.mss.val,
    ssthresh := TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val,
    epochActive := false }, ?_, hfc_lo, hfc_hi, rfl, hcw_bounds.1, hcw_bounds.2,
    hss_bounds.1, hss_bounds.2,
    by rw [hi4v]; exact Nat.le_max_right _ _,
    by rw [hi6v]; exact Nat.le_max_right _ _, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, le_max_right _ _, le_max_right _ _, rfl⟩

/-! ## 9. `cubic_timeout` (RFC 9438 §4.8) -/

/-- RFC 9438 §4.8: `congestion.cubic_timeout` refines an exact real
`TcpProtoSpec.Cubic.TimeoutOk` transition, with exact `cwnd = 1 SMSS`,
`K = 0`, `W_max = 0`, `epoch_active = false`, `cwnd_prior`, and `ssthresh`
within `< 1` byte. -/
theorem cubic_timeout_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight next : U64) (resentByTimer : Bool)
    (h : congestion.cubic_timeout c cb flight next resentByTimer = ok (c', cb')) :
    ∃ s_rfc : TcpProtoSpec.Cubic.State,
      TcpProtoSpec.Cubic.TimeoutOk cb⟦c, cb⟧ flight.val resentByTimer s_rfc ∧
      (c'.cwnd.val : ℝ) = s_rfc.cwnd ∧
      ((cb'.k_ms.val : ℝ) / 1000) = s_rfc.k ∧
      (cb'.w_max.val : ℝ) = s_rfc.wMax ∧
      cb'.epoch_active = s_rfc.epochActive ∧
      (cb'.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
      s_rfc.ssthresh - 1 < (c'.ssthresh.val : ℝ) ∧ (c'.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
      c'.recovery = congestion.Recovery.Timeout := by
  let inTimeout := match c.recovery with | .Timeout => true | _ => false
  let prior := if inTimeout then cb.cwnd_prior else c.cwnd
  let threshold : ℝ := if resentByTimer then c.ssthresh.val
    else TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val
  have selectPrior :
      (if inTimeout then ok cb else ok { cb with cwnd_prior := c.cwnd }) =
        ok { cb with cwnd_prior := prior } := by
    unfold prior
    split <;> rfl
  unfold congestion.cubic_timeout at h
  obtain ⟨bit, bitRun, h⟩ := bind_ok_inv h
  have bitEq : bit = inTimeout := by
    unfold inTimeout
    cases recovery : c.recovery <;> rw [recovery] at bitRun <;> exact (ok_inj bitRun).symm
  subst bit
  obtain ⟨chosen, priorRun, h⟩ := bind_ok_inv h
  rw [selectPrior] at priorRun
  obtain rfl := ok_inj priorRun
  obtain ⟨out, outRun, h⟩ := bind_ok_inv h
  have thresholdBounds : threshold - 1 < (out.ssthresh.val : ℝ) ∧
      (out.ssthresh.val : ℝ) ≤ threshold := by
    cases resentByTimer
    · simp only [Bool.false_eq_true, ↓reduceIte] at outRun
      obtain ⟨value, run, hout⟩ := bind_ok_inv outRun
      rw [← ok_inj hout]
      obtain ⟨low, high, _⟩ := cubic_ssthresh_rfc flight c.mss value run
      exact ⟨low, high⟩
    · simp only [↓reduceIte] at outRun
      rw [← ok_inj outRun]
      exact ⟨by change (c.ssthresh.val : ℝ) - 1 < c.ssthresh.val; linarith, le_refl _⟩
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  refine ⟨{ cb⟦c, cb⟧ with
    cwnd := c.mss.val, ssthresh := threshold, cwndPrior := prior.val,
    k := 0, wMax := 0, epochActive := false, inTimeout := true },
    ?_, rfl, by norm_num, by norm_num, rfl, rfl, thresholdBounds.1, thresholdBounds.2, rfl⟩
  cases recovery : c.recovery <;> simp [TcpProtoSpec.Cubic.TimeoutOk, prior, inTimeout, threshold, recovery]

/-! ## 10. `cubic_hystart_exit` (RFC 9438 §4.10) -/

/-- RFC 9438 §4.10: `congestion.cubic_hystart_exit` satisfies exact real
`TcpProtoSpec.Cubic.HyStartExitOk` with zero truncation error. -/
theorem cubic_hystart_exit_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (now : U64)
    (h : congestion.cubic_hystart_exit c cb now = ok (c', cb')) :
    TcpProtoSpec.Cubic.HyStartExitOk cb⟦c, cb⟧ ((now.val : ℝ) / 1000) cb⟦c', cb'⟧ := by
  unfold congestion.cubic_hystart_exit at h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  exact ⟨rfl, rfl, rfl, rfl, rfl, by norm_num, rfl, rfl⟩

/-- A CUBIC congestion-avoidance ACK does not lower the congestion
window, including when the incoming window exceeds the target cap. -/
theorem cubic_new_ack_ca_window_mono
    (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (appLimited : Bool)
    (run : congestion.cubic_new_ack c cb acked ack rtt_ms now appLimited = ok (c', cb'))
    (nonFast : c.recovery ≠ .Fast) (avoidance : c.ssthresh < c.cwnd) :
    c.cwnd.val ≤ c'.cwnd.val := by
  unfold congestion.cubic_new_ack at run
  obtain ⟨⟨mode, fast⟩, hmode, run⟩ := bind_ok_inv run
  have notFast : fast = false := by
    cases he : c.recovery with
    | None => rw [he] at hmode; exact (Prod.mk.inj (ok_inj hmode)).2.symm
    | Fast => exact absurd he nonFast
    | Timeout => rw [he] at hmode; exact (Prod.mk.inj (ok_inj hmode)).2.symm
  subst fast
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
  by_cases empty : acked = 0#u64
  · simp only [empty, ↓reduceIte] at run
    rw [← (Prod.mk.inj (ok_inj run)).1]
  simp only [empty, ↓reduceIte] at run
  cases appLimited
  · simp only [Bool.false_eq_true, ↓reduceIte, not_le_of_gt avoidance] at run
    obtain ⟨⟨_, _, _, _, _, _, _, _⟩, -, run⟩ := bind_ok_inv run
    obtain ⟨elapsed, -, run⟩ := bind_ok_inv run
    obtain ⟨updated, -, run⟩ := bind_ok_inv run
    obtain ⟨wNow, -, run⟩ := bind_ok_inv run
    by_cases reno : wNow < updated.w_est
    · simp only [reno, ↓reduceIte] at run
      obtain ⟨w, hw, run⟩ := bind_ok_inv run
      rw [← (Prod.mk.inj (ok_inj run)).1]
      change c.cwnd.val ≤ w.val
      rw [TcpEffect.max64_val hw]
      exact Nat.le_max_left _ _
    · simp only [reno, ↓reduceIte] at run
      obtain ⟨target, targetRun, run⟩ := bind_ok_inv run
      obtain ⟨delta, deltaRun, run⟩ := bind_ok_inv run
      have positive : c.cwnd > 0#u64 := by
        have h : c.ssthresh.val < c.cwnd.val := avoidance
        change 0 < c.cwnd.val
        omega
      by_cases grow : delta > 0#u64
      · simp only [grow, positive, decide_true, Bool.and_self, ↓reduceIte, lift, bind_ok] at run
        have increases : c.cwnd.val < target.val := by
          have h : 0 < delta.val := grow
          rw [sub0_val deltaRun] at h
          omega
        have bounded := cubic_target_increase_le_largest_window c.cwnd updated.w_max
          updated.k_ms c.mss elapsed rtt_ms target targetRun increases
        iterate 3 (obtain ⟨_, -, run⟩ := bind_ok_inv run)
        obtain ⟨inc, -, run⟩ := bind_ok_inv run
        obtain ⟨cap, capRun, run⟩ := bind_ok_inv run
        obtain ⟨window, windowRun, run⟩ := bind_ok_inv run
        obtain ⟨_, -, run⟩ := bind_ok_inv run
        rw [← (Prod.mk.inj (ok_inj run)).1]
        change c.cwnd.val ≤ window.val
        rw [TcpEffect.min64_val windowRun, largest_window_val capRun, sat_add_u64_val]
        have capFits : (65535 * 2 ^ 14 : Nat) ≤ 2 ^ 64 - 1 := by decide
        change c.cwnd.val ≤ min (min (2 ^ 64 - 1) (c.cwnd.val + inc.val)) (65535 * 2 ^ 14)
        omega
      · simp only [grow, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at run
        rw [← (Prod.mk.inj (ok_inj run)).1]
  · simp only [↓reduceIte] at run
    rw [← (Prod.mk.inj (ok_inj run)).1]

/-- **The other arms of `congestion::cubic_new_ack` outside fast recovery**: no octets
ACKed keeps cwnd and CUBIC's state; an application-limited ACK keeps cwnd and ends
the epoch; slow start (`cwnd <= ssthresh`) raises cwnd by at most SMSS and ends the
epoch. Every arm keeps SMSS and ssthresh and leaves recovery. -/
theorem cubic_new_ack_other_arms (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app : Bool)
    (run : congestion.cubic_new_ack c cb acked ack rtt_ms now app = ok (c', cb'))
    (nonFast : c.recovery ≠ .Fast) :
    (acked.val = 0 → c'.cwnd = c.cwnd ∧ cb' = cb) ∧
    (0 < acked.val → app = true → c'.cwnd = c.cwnd ∧ cb'.epoch_active = false) ∧
    (0 < acked.val → c.cwnd.val ≤ c.ssthresh.val →
      c'.cwnd.val ≤ c.cwnd.val + c.mss.val ∧ cb'.epoch_active = false) ∧
    c'.mss = c.mss ∧ c'.ssthresh = c.ssthresh ∧ c'.recovery = .None := by
  unfold congestion.cubic_new_ack at run
  obtain ⟨⟨mode, fast⟩, hmode, run⟩ := bind_ok_inv run
  have notFast : fast = false := by
    cases he : c.recovery with
    | None => rw [he] at hmode; exact (Prod.mk.inj (ok_inj hmode)).2.symm
    | Fast => exact absurd he nonFast
    | Timeout => rw [he] at hmode; exact (Prod.mk.inj (ok_inj hmode)).2.symm
  subst fast
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
  by_cases empty : acked = 0#u64
  · have h0 : acked.val = 0 := by rw [empty]; rfl
    simp only [empty, ↓reduceIte] at run
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj run)
    subst hc'; subst hcb'
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hp => absurd h0 (by omega),
      fun hp => absurd h0 (by omega), rfl, rfl, rfl⟩
  have hnz : ¬ acked.val = 0 := fun h0 => empty (UScalar.eq_of_val_eq (by rw [h0]; rfl))
  simp only [empty, ↓reduceIte] at run
  cases app with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj run)
    subst hc'; subst hcb'
    exact ⟨fun h0 => absurd h0 hnz, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ => ⟨Nat.le_add_right _ _, rfl⟩, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    by_cases hss : c.cwnd ≤ c.ssthresh
    · simp only [hss, ↓reduceIte] at run
      obtain ⟨i, hi, run⟩ := bind_ok_inv run
      simp only [lift, bind_ok] at run
      obtain ⟨i2, -, run⟩ := bind_ok_inv run
      obtain ⟨i3, hi3, run⟩ := bind_ok_inv run
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj run)
      subst hc'; subst hcb'
      have hi3v : i3.val ≤ c.cwnd.val + c.mss.val := by
        rw [TcpEffect.min64_val hi3, sat_add_u64_val, TcpEffect.min64_val hi]
        omega
      exact ⟨fun h0 => absurd h0 hnz, fun _ hf => absurd hf (by decide),
        fun _ _ => ⟨hi3v, rfl⟩, rfl, rfl, rfl⟩
    · simp only [hss, ↓reduceIte] at run
      have hnss : ¬ c.cwnd.val ≤ c.ssthresh.val := hss
      obtain ⟨⟨_, _, _, _, _, _, _, _⟩, -, run⟩ := bind_ok_inv run
      obtain ⟨_, -, run⟩ := bind_ok_inv run
      obtain ⟨_, -, run⟩ := bind_ok_inv run
      obtain ⟨_, -, run⟩ := bind_ok_inv run
      split at run
      · obtain ⟨_, -, run⟩ := bind_ok_inv run
        rw [← (Prod.mk.inj (ok_inj run)).1]
        exact ⟨fun h0 => absurd h0 hnz, fun _ hf => absurd hf (by decide),
          fun _ h => absurd h hnss, rfl, rfl, rfl⟩
      · obtain ⟨_, -, run⟩ := bind_ok_inv run
        obtain ⟨_, -, run⟩ := bind_ok_inv run
        split at run
        · simp only [lift, bind_ok] at run
          iterate 7 (obtain ⟨_, -, run⟩ := bind_ok_inv run)
          rw [← (Prod.mk.inj (ok_inj run)).1]
          exact ⟨fun h0 => absurd h0 hnz, fun _ hf => absurd hf (by decide),
            fun _ h => absurd h hnss, rfl, rfl, rfl⟩
        · rw [← (Prod.mk.inj (ok_inj run)).1]
          exact ⟨fun h0 => absurd h0 hnz, fun _ hf => absurd hf (by decide),
            fun _ h => absurd h hnss, rfl, rfl, rfl⟩

/-- A new ACK that leaves an active CUBIC epoch does not lower the congestion window. -/
theorem cubic_new_ack_active_window_mono
    (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app : Bool)
    (run : congestion.cubic_new_ack c cb acked ack rtt_ms now app = ok (c', cb'))
    (nonFast : c.recovery ≠ .Fast) (active : cb'.epoch_active = true) :
    c.cwnd.val ≤ c'.cwnd.val := by
  obtain ⟨empty, _, slowStart, _, _, _⟩ :=
    cubic_new_ack_other_arms c c' cb cb' acked ack rtt_ms now app run nonFast
  by_cases zero : acked.val = 0
  · rw [(empty zero).1]
  by_cases slow : c.cwnd.val ≤ c.ssthresh.val
  · rw [(slowStart (Nat.pos_of_ne_zero zero) slow).2] at active
    cases active
  exact cubic_new_ack_ca_window_mono c c' cb cb' acked ack rtt_ms now app run nonFast
    (Nat.lt_of_not_ge slow)

/-- RFC 9438 section 4.10 with RFC 5681 section 3.1 (slow start): outside fast recovery, with
`cwnd ≤ ssthresh`, `congestion.cubic_new_ack` grows `cwnd` by at most one SMSS: by
`min(acked, SMSS)` (capped at the largest window), and not at all when no octet is acknowledged
or the sender is application-limited. -/
theorem cubic_new_ack_slow_start_le (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb'))
    (hnf : c.recovery ≠ congestion.Recovery.Fast) (hle : c.cwnd.val ≤ c.ssthresh.val) :
    c'.cwnd.val ≤ c.cwnd.val + c.mss.val := by
  unfold congestion.cubic_new_ack at h
  obtain ⟨⟨r_rec, b_rec⟩, hb_rec, h⟩ := bind_ok_inv h
  have hb_false : b_rec = false := by
    cases hr : c.recovery with
    | None => rw [hr] at hb_rec; exact (Prod.mk.inj (ok_inj hb_rec)).2.symm
    | Fast => exact absurd hr hnf
    | Timeout => rw [hr] at hb_rec; exact (Prod.mk.inj (ok_inj hb_rec)).2.symm
  subst hb_false
  simp only [uncurry_apply_pair] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hack0 : acked = 0#u64
  · simp only [hack0, ↓reduceIte] at h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    exact Nat.le_add_right _ _
  · simp only [hack0, ↓reduceIte] at h
    by_cases happ : app_limited = true
    · simp only [happ, ↓reduceIte] at h
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
      subst hc'; subst hcb'
      exact Nat.le_add_right _ _
    · have happf : app_limited = false := by cases app_limited <;> simp_all
      simp only [happf, Bool.false_eq_true, ↓reduceIte] at h
      have hss : c.cwnd ≤ c.ssthresh := hle
      simp only [hss, ↓reduceIte] at h
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
      subst hc'; subst hcb'
      have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
      have hi3_val : i3.val =
          min (c.cwnd.val + min acked.val c.mss.val) (65535 * 2 ^ 14) := by
        rw [TcpEffect.min64_val hi3, sat_add_u64_val, TcpEffect.min64_val hi, largest_window_val hi2, hmw_def]
        omega
      show i3.val ≤ c.cwnd.val + c.mss.val
      rw [hi3_val]
      omega

/-! ## 14. `cubic_duplicate_ack` (RFC 9438 §§4.2, 4.6) -/

/-- RFC 9438 §§4.2 and 4.6 with RFC 6582 §3.2 step 2: `congestion.cubic_duplicate_ack`
handles duplicate ACKs in CUBIC, with SND.UNA at `una` and SND.NXT at `next`. On the
3rd duplicate ACK (outside fast recovery) that covers more than `recover`
(`una - 1 > recover`), it triggers `conn.Resend.First`, enters
`congestion.Recovery.Fast`, sets `recover` to `next - 1`, refines an exact real
`TcpProtoSpec.Cubic.LossDecreaseOk` transition within `< 1` byte on truncated
fields (`w_max`, `ssthresh`), and inflates `cwnd` to
`min(ssthresh + 3 * SMSS, 65535 * 2^14)`. A 3rd duplicate ACK that does not cover
`recover` changes nothing but the count. -/
theorem cubic_duplicate_ack_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight una next : U64) (r : conn.Resend)
    (h : congestion.cubic_duplicate_ack c cb flight una next = ok (c', cb', r)) :
    (c.recovery ≠ congestion.Recovery.Fast → c.duplicate_acks.val + 1 = 3 →
      c.recover.val < una.val - 1 →
      r = conn.Resend.First ∧
      c'.recovery = congestion.Recovery.Fast ∧
      c'.duplicate_acks.val = 3 ∧
      c'.recover.val = next.val - 1 ∧
      c'.cwnd.val = min (c'.ssthresh.val + 3 * c.mss.val) (65535 * 2 ^ 14) ∧
      ∃ s_rfc : TcpProtoSpec.Cubic.State,
        TcpProtoSpec.Cubic.LossDecreaseOk cb⟦c, cb⟧ flight.val s_rfc ∧
        s_rfc.wMax - 1 < (cb'.w_max.val : ℝ) ∧ (cb'.w_max.val : ℝ) ≤ s_rfc.wMax ∧
        (cb'.cwnd_prior.val : ℝ) = s_rfc.cwndPrior ∧
        s_rfc.ssthresh - 1 < (c'.ssthresh.val : ℝ) ∧ (c'.ssthresh.val : ℝ) ≤ s_rfc.ssthresh ∧
        2 * c.mss.val ≤ c'.ssthresh.val ∧
        cb'.epoch_active = false) ∧
    (c.recovery = congestion.Recovery.Fast →
      r = conn.Resend.No ∧
      c'.recovery = congestion.Recovery.Fast ∧
      c'.cwnd.val = min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14) ∧
      cb' = cb) ∧
    (c.recovery ≠ congestion.Recovery.Fast → c.duplicate_acks.val + 1 ≠ 3 →
      r = conn.Resend.No ∧
      c'.cwnd = c.cwnd ∧ c'.ssthresh = c.ssthresh ∧ c'.recovery = c.recovery ∧ cb' = cb) ∧
    (c.recovery ≠ congestion.Recovery.Fast → c.duplicate_acks.val + 1 = 3 →
      ¬ c.recover.val < una.val - 1 →
      r = conn.Resend.No ∧
      c'.cwnd = c.cwnd ∧ c'.ssthresh = c.ssthresh ∧ c'.recovery = c.recovery ∧
      c'.recover = c.recover ∧ cb' = cb) := by
  unfold congestion.cubic_duplicate_ack at h
  simp only [lift, bind_ok] at h
  set i := core.num.U64.saturating_add c.duplicate_acks 1#u64
  have hiv : i.val = min (c.duplicate_acks.val + 1) 18446744073709551615 := by
    have hsat := sat_add_u64_val c.duplicate_acks 1#u64
    simpa [i, Nat.min_comm] using hsat
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
  cases hr : c.recovery with
  | Fast =>
    simp only [hr, bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨hc', hrest⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hcb', hr'⟩ := Prod.mk.inj hrest
    subst hc'; subst hcb'; subst hr'
    have hi3v : i3.val = min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14) := by
      rw [TcpEffect.min64_val hi3, sat_add_u64_val, largest_window_val hi2, hmw_def]; omega
    refine ⟨fun hnf => absurd rfl hnf,
      fun _ => ⟨rfl, rfl, hi3v, rfl⟩,
      fun hnf => absurd rfl hnf, fun hnf => absurd rfl hnf⟩
  | None | Timeout =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hi3 : i = 3#u64
    · simp only [hi3, ↓reduceIte] at h
      have h3 : c.duplicate_acks.val + 1 = 3 := by
        have hv : i.val = 3 := by rw [hi3]; rfl
        omega
      obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
      have hcv := covers_val hs1
      cases s1
      · have hcov' : ¬ c.recover.val < una.val - 1 := fun hl => absurd (hcv.mpr hl) (by simp)
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hc', hrest⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hcb', hr'⟩ := Prod.mk.inj hrest
        subst hc'; subst hcb'; subst hr'
        refine ⟨fun _ _ hc => absurd hc hcov', (fun hf => nomatch hf),
          fun _ hne => absurd h3 hne, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      · have hcov' : c.recover.val < una.val - 1 := hcv.mp rfl
        simp only [↓reduceIte] at h
        obtain ⟨⟨reduced, cb_out⟩, hloss, h⟩ := bind_ok_inv h
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        obtain ⟨i3', hi3', h⟩ := bind_ok_inv h
        obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
        obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
        obtain ⟨hc', hrest⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hcb', hr'⟩ := Prod.mk.inj hrest
        subst hc'; subst hcb'; subst hr'
        obtain ⟨s_rfc, hs_loss, hwm_lo, hwm_hi, hcp, hss_lo, hss_hi, -, -, -, -, hss_ge, hepoch⟩ :=
          cubic_on_loss_rfc _ reduced cb cb_out flight hloss
        have hred_dups : reduced.duplicate_acks = 3#u64 := by
          unfold congestion.cubic_on_loss at hloss
          obtain ⟨_, _, hloss⟩ := bind_ok_inv hloss
          obtain ⟨_, _, hloss⟩ := bind_ok_inv hloss
          obtain ⟨h1, _⟩ := Prod.mk.inj (ok_inj hloss)
          rw [← h1]
        have hi1v : i1.val = 3 * c.mss.val := by rw [mul_ok_val hi1]; rfl
        have hi4v : i4.val =
            min (reduced.ssthresh.val + 3 * c.mss.val) (65535 * 2 ^ 14) := by
          rw [TcpEffect.min64_val hi4, sat_add_u64_val, hi1v, largest_window_val hi3', hmw_def]; omega
        refine ⟨fun _ _ _ => ⟨rfl, rfl, by rw [hred_dups]; rfl, sub0_val hi5, hi4v,
          s_rfc, hs_loss, hwm_lo, hwm_hi, hcp, hss_lo, hss_hi, hss_ge, hepoch⟩,
          (fun hf => nomatch hf), fun _ hne => absurd h3 hne,
          fun _ _ hn => absurd hcov' hn⟩
    · simp only [hi3, ↓reduceIte] at h
      obtain ⟨hc', hrest⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨hcb', hr'⟩ := Prod.mk.inj hrest
      subst hc'; subst hcb'; subst hr'
      have hne3 : c.duplicate_acks.val + 1 ≠ 3 := by
        intro h3
        apply hi3
        exact UScalar.eq_of_val_eq (by rw [hiv, h3]; rfl)
      refine ⟨fun _ h3 => absurd h3 hne3,
        (fun hf => nomatch hf),
        fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h3 => absurd h3 hne3⟩

#print axioms icbrt_spec
#print axioms cubic_on_loss_rfc
#print axioms cubic_on_ece_rfc
#print axioms cubic_timeout_rfc
#print axioms cubic_hystart_exit_rfc
#print axioms cubic_duplicate_ack_rfc

end TcpLayerCubic
