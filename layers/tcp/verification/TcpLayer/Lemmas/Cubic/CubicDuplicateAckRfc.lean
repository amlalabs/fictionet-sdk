import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.Icbrt
import TcpLayer.Effect.Congestion.CubicOnLoss
import TcpLayer.Effect.Congestion.CubicOnEce
import TcpLayer.Effect.Congestion.CubicTimeout
import TcpLayer.Effect.Congestion.CubicDuplicateAck
import TcpLayer.Effect.Congestion.CubicHystartExit
import TcpLayer.Effect.Congestion.CubicNewAck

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
  have hn : n.val < 2 ^ 64 := u64_val_lt n
  obtain ⟨r, hr, hlo, hhi⟩ := TcpEffect.Congestion.icbrt_floor n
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
  obtain ⟨i, th, hi, hth, hout⟩ := (TcpEffect.Congestion.cubic_on_loss_effect _ _ _ _).mp h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj hout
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
  rcases (TcpEffect.Congestion.cubic_on_ece_effect _ _ _ _).mp h with @⟨i, i5, i4, i6, hi, double, hi4, hi6⟩
  obtain ⟨hfc_lo, hfc_hi, -⟩ := cubic_w_max_update_rfc c.cwnd cb.w_max cb.fast_convergence i hi
  have hi4v : i4.val = max ((flight.val * 7) / 10) c.mss.val := by
    rw [TcpEffect.max64_val hi4, TcpEffect.Congestion.scaledBeta_val]
  have hi6v : i6.val = max ((flight.val * 7) / 10) (2 * c.mss.val) := by
    rw [TcpEffect.max64_val hi6, TcpEffect.Congestion.scaledBeta_val, double]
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
  let prior := TcpEffect.Congestion.timeoutPrior c cb
  let threshold : ℝ := if resentByTimer then c.ssthresh.val
    else TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val
  cases (TcpEffect.Congestion.cubic_timeout_effect _ _ _ _ _ _).mp h with
  | alreadyResent resent _ =>
    subst resent
    refine ⟨{ cb⟦c, cb⟧ with
      cwnd := c.mss.val, ssthresh := threshold, cwndPrior := prior.val,
      k := 0, wMax := 0, epochActive := false, inTimeout := true },
      ?_, rfl, by simp [TcpEffect.Congestion.timeoutCubic], by simp [TcpEffect.Congestion.timeoutCubic], rfl, rfl,
      by change (c.ssthresh.val : ℝ) - 1 < c.ssthresh.val; linarith, le_refl _, rfl⟩
    cases recovery : c.recovery <;>
      simp [TcpProtoSpec.Cubic.TimeoutOk, prior, TcpEffect.Congestion.timeoutPrior, threshold, recovery]
  | @fresh th _ notResent thresholdCall _ =>
    subst notResent
    obtain ⟨low, high, _⟩ := cubic_ssthresh_rfc flight c.mss th thresholdCall
    refine ⟨{ cb⟦c, cb⟧ with
      cwnd := c.mss.val, ssthresh := threshold, cwndPrior := prior.val,
      k := 0, wMax := 0, epochActive := false, inTimeout := true },
      ?_, rfl, by simp [TcpEffect.Congestion.timeoutCubic], by simp [TcpEffect.Congestion.timeoutCubic], rfl, rfl, low, high, rfl⟩
    cases recovery : c.recovery <;>
      simp [TcpProtoSpec.Cubic.TimeoutOk, prior, TcpEffect.Congestion.timeoutPrior, threshold, recovery]

/-! ## 10. `cubic_hystart_exit` (RFC 9438 §4.10) -/

/-- RFC 9438 §4.10: `congestion.cubic_hystart_exit` satisfies exact real
`TcpProtoSpec.Cubic.HyStartExitOk` with zero truncation error. -/
theorem cubic_hystart_exit_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (now : U64)
    (h : congestion.cubic_hystart_exit c cb now = ok (c', cb')) :
    TcpProtoSpec.Cubic.HyStartExitOk cb⟦c, cb⟧ ((now.val : ℝ) / 1000) cb⟦c', cb'⟧ := by
  rw [TcpEffect.Congestion.cubic_hystart_exit_eq] at h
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
  cases (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mp run with
  | fastRecovery inRecovery _ => exact absurd inRecovery nonFast
  | zeroAcked => exact le_refl _
  | appLimited => exact le_refl _
  | slowStart _ _ _ slow _ _ =>
    exfalso
    have hlt : c.ssthresh.val < c.cwnd.val := avoidance
    omega
  | @tcpFriendly _ _ _ _ _ _ _ _ _ _ _ _ _ _ raised =>
    rw [TcpEffect.max64_val raised]
    exact Nat.le_max_left _ _
  | @cubicGrow _ cb2 t_ms _ target delta inc window _ _ _ _ _ _ est _ _ targetRun deltaRun posDelta _ _ _ windowRun =>
    have increases : c.cwnd.val < target.val := by
      rw [sub0_val deltaRun] at posDelta
      omega
    have bounded := cubic_target_increase_le_largest_window c.cwnd cb2.w_max
      cb2.k_ms c.mss t_ms rtt_ms target targetRun increases
    change c.cwnd.val ≤ window.val
    rw [TcpEffect.min64_val windowRun, sat_add_u64_val]
    have hlw : (1073725440#u64).val = 65535 * 2 ^ 14 := rfl
    rw [hlw]
    omega
  | cubicHold => exact le_refl _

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
  cases (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mp run with
  | fastRecovery inRecovery _ => exact absurd inRecovery nonFast
  | zeroAcked _ isZero =>
    have h0 : acked.val = 0 := by rw [isZero]; rfl
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hp => absurd h0 (by omega),
      fun hp => absurd h0 (by omega), rfl, rfl, rfl⟩
  | appLimited _ nonZero limited =>
    have hnz : ¬ acked.val = 0 := fun h0 => nonZero (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    exact ⟨fun h0 => absurd h0 hnz, fun _ _ => ⟨rfl, rfl⟩,
      fun _ _ => ⟨Nat.le_add_right _ _, rfl⟩, rfl, rfl, rfl⟩
  | @slowStart inc i3 _ nonZero notLimited _ step capped =>
    have hnz : ¬ acked.val = 0 := fun h0 => nonZero (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    have hi3v : i3.val ≤ c.cwnd.val + c.mss.val := by
      rw [TcpEffect.min64_val capped, sat_add_u64_val, TcpEffect.min64_val step]
      omega
    exact ⟨fun h0 => absurd h0 hnz, (fun _ hf => by rw [notLimited] at hf; cases hf),
      fun _ _ => ⟨hi3v, rfl⟩, rfl, rfl, rfl⟩
  | tcpFriendly _ nonZero notLimited avoid _ _ _ _ _ _ =>
    have hnz : ¬ acked.val = 0 := fun h0 => nonZero (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    exact ⟨fun h0 => absurd h0 hnz, (fun _ hf => by rw [notLimited] at hf; cases hf),
      fun _ h => by omega, rfl, rfl, rfl⟩
  | cubicGrow _ nonZero notLimited avoid _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hnz : ¬ acked.val = 0 := fun h0 => nonZero (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    exact ⟨fun h0 => absurd h0 hnz, (fun _ hf => by rw [notLimited] at hf; cases hf),
      fun _ h => by omega, rfl, rfl, rfl⟩
  | cubicHold _ nonZero notLimited avoid _ _ _ _ _ _ _ _ =>
    have hnz : ¬ acked.val = 0 := fun h0 => nonZero (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    exact ⟨fun h0 => absurd h0 hnz, (fun _ hf => by rw [notLimited] at hf; cases hf),
      fun _ h => by omega, rfl, rfl, rfl⟩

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
  cases (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mp h with
  | fastRecovery inRecovery _ => exact absurd inRecovery hnf
  | zeroAcked => exact Nat.le_add_right _ _
  | appLimited => exact Nat.le_add_right _ _
  | @slowStart i i3 _ _ _ _ hi hi3 =>
    have hi3_val : i3.val = min (c.cwnd.val + min acked.val c.mss.val) (65535 * 2 ^ 14) := by
      have hlw : (1073725440#u64).val = 65535 * 2 ^ 14 := rfl
      rw [TcpEffect.min64_val hi3, sat_add_u64_val, TcpEffect.min64_val hi, hlw]
      omega
    show i3.val ≤ c.cwnd.val + c.mss.val
    rw [hi3_val]
    omega
  | tcpFriendly _ _ _ avoid _ _ _ _ _ _ => omega
  | cubicGrow _ _ _ avoid _ _ _ _ _ _ _ _ _ _ _ _ => omega
  | cubicHold _ _ _ avoid _ _ _ _ _ _ _ _ => omega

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
  have hiv : (TcpEffect.Congestion.cubicNextDupCount c).val = min (c.duplicate_acks.val + 1) 18446744073709551615 := by
    have hsat := sat_add_u64_val c.duplicate_acks 1#u64
    simpa [TcpEffect.Congestion.cubicNextDupCount, Nat.min_comm] using hsat
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
  have hlw : (1073725440#u64 : U64).val = 65535 * 2 ^ 14 := rfl
  have third3 : TcpEffect.Congestion.cubicNextDupCount c = 3#u64 → c.duplicate_acks.val + 1 = 3 := by
    intro third
    have hv : (TcpEffect.Congestion.cubicNextDupCount c).val = 3 := by rw [third]; rfl
    omega
  cases (TcpEffect.Congestion.cubic_duplicate_ack_effect _ _ _ _ _ _).mp h with
  | @inFast cwnd' inRecovery capped =>
    have hi3v : cwnd'.val = min (c.cwnd.val + c.mss.val) (65535 * 2 ^ 14) := by
      rw [TcpEffect.min64_val capped, sat_add_u64_val, hlw]; omega
    exact ⟨fun hnf => absurd inRecovery hnf, fun _ => ⟨rfl, inRecovery, hi3v, rfl⟩,
      fun hnf => absurd inRecovery hnf, fun hnf => absurd inRecovery hnf⟩
  | thirdUncovered notFast third uncovered =>
    have h3 := third3 third
    have hcv := covers_val uncovered
    have hcov' : ¬ c.recover.val < una.val - 1 := fun hl => absurd (hcv.mpr hl) (by simp)
    exact ⟨fun _ _ hc => absurd hc hcov', (fun hf => absurd hf notFast),
      fun _ hne => absurd h3 hne, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | @enterFast reduced cb_out threeMss cwnd' rec notFast third covered hloss threeVal capped recoverCall =>
    have h3 := third3 third
    have hcv := covers_val covered
    have hcov' : c.recover.val < una.val - 1 := hcv.mp rfl
    obtain ⟨s_rfc, hs_loss, hwm_lo, hwm_hi, hcp, hss_lo, hss_hi, -, -, -, -, hss_ge, hepoch⟩ :=
      cubic_on_loss_rfc _ reduced cb cb' flight hloss
    have hred_dups : reduced.duplicate_acks = 3#u64 := by
      obtain ⟨_, _, _, _, hout⟩ := (TcpEffect.Congestion.cubic_on_loss_effect _ _ _ _).mp hloss
      rw [(Prod.mk.inj hout).1]
    have hi4v : cwnd'.val = min (reduced.ssthresh.val + 3 * c.mss.val) (65535 * 2 ^ 14) := by
      rw [TcpEffect.min64_val capped, sat_add_u64_val, threeVal, hlw]; omega
    exact ⟨fun _ _ _ => ⟨rfl, rfl, by rw [hred_dups]; rfl, sub0_val recoverCall, hi4v,
      s_rfc, hs_loss, hwm_lo, hwm_hi, hcp, hss_lo, hss_hi, hss_ge, hepoch⟩,
      (fun hf => absurd hf notFast), fun _ hne => absurd h3 hne,
      fun _ _ hn => absurd hcov' hn⟩
  | countOnly notFast notThird =>
    have hne3 : c.duplicate_acks.val + 1 ≠ 3 := by
      intro h3
      apply notThird
      exact UScalar.eq_of_val_eq (by rw [hiv, h3]; rfl)
    exact ⟨fun _ h3 => absurd h3 hne3, (fun hf => absurd hf notFast),
      fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ h3 => absurd h3 hne3⟩

#print axioms icbrt_spec
#print axioms cubic_on_loss_rfc
#print axioms cubic_on_ece_rfc
#print axioms cubic_timeout_rfc
#print axioms cubic_hystart_exit_rfc
#print axioms cubic_duplicate_ack_rfc

end TcpLayerCubic
