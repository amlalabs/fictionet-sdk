import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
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

/-- **The avoidance arm of `congestion::cubic_new_ack`** (outside fast recovery,
`ssthresh < cwnd`, octets ACKed, not application-limited), given bounds on an
active epoch with `W` a bound on `W_est`: cwnd does not fall; it rises by at
most `(SMSS + 1) / 2` (concave and convex regions, `ca_inc_le_half`) or to at
most the next `W_est` bound (Reno-friendly region, `est_inc_le_ceil`); and the
epoch it leaves is active with the bounds again. No window premise. -/
theorem cubic_new_ack_ca_bounds (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64)
    (run : congestion.cubic_new_ack c cb acked ack rtt_ms now false = ok (c', cb'))
    (nonFast : c.recovery ≠ .Fast) (avoidance : c.ssthresh < c.cwnd) (pos : 0 < acked.val)
    (W : Nat)
    (hw : cb.epoch_active = true → cb.w_est.val ≤ max W c.cwnd.val ∧
      cb.est_rem.val < 17 * c.cwnd.val ∧ cb.cwnd_cnt.val < c.cwnd.val) :
    c.cwnd.val ≤ c'.cwnd.val ∧
    (c'.cwnd.val ≤ c.cwnd.val + (c.mss.val + 1) / 2 ∨
      c'.cwnd.val ≤ max W c.cwnd.val + (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val) ∧
    cb'.epoch_active = true ∧
    cb'.w_est.val ≤ max W c.cwnd.val + (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val ∧
    cb'.est_rem.val < 17 * c.cwnd.val ∧ cb'.cwnd_cnt.val < c.cwnd.val := by
  have hcpos : 0 < c.cwnd.val := by
    have : c.ssthresh.val < c.cwnd.val := avoidance
    omega
  have common : ∀ (e cb_out : congestion.Cubic),
      TcpEffect.Congestion.CubicEpoch c cb now e →
      congestion.cubic_update_est e c.cwnd c.mss acked = ok cb_out →
      cb_out.epoch_active = true ∧
      cb_out.w_est.val ≤
        max W c.cwnd.val + (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val ∧
      cb_out.est_rem.val < 17 * c.cwnd.val ∧ cb_out.cwnd_cnt.val < c.cwnd.val := by
    intro e cb_out epoch hcb_out
    have hinit_props : e.epoch_active = true ∧ e.w_est.val ≤ max W c.cwnd.val ∧
        e.est_rem.val < 17 * c.cwnd.val ∧ e.cwnd_cnt.val < c.cwnd.val := by
      have z : (0#u64).val = 0 := rfl
      cases epoch with
      | running active =>
        obtain ⟨h1, h2, h3⟩ := hw active
        exact ⟨active, h1, h2, h3⟩
      | fresh =>
        exact ⟨rfl, le_max_right _ _, show (0#u64).val < 17 * c.cwnd.val by omega,
          show (0#u64).val < c.cwnd.val by omega⟩
      | freshK =>
        exact ⟨rfl, le_max_right _ _, show (0#u64).val < 17 * c.cwnd.val by omega,
          show (0#u64).val < c.cwnd.val by omega⟩
    obtain ⟨hb1, hi2, hi6, hi5⟩ := hinit_props
    obtain ⟨-, -, -, -, hcb_act, hcb_cnt, -⟩ :=
      cubic_update_est_fields _ cb_out c.cwnd c.mss acked hcb_out
    obtain ⟨hwe, hrem⟩ := cubic_update_est_le _ cb_out c.cwnd c.mss acked hcb_out hcpos hi6
    have hwe' : cb_out.w_est.val ≤
        e.w_est.val + (acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val := hwe
    have hceil : (acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val ≤
        (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val := by
      apply Nat.div_le_div_right
      rw [Nat.mul_assoc 3]
      omega
    refine ⟨by rw [hcb_act]; exact hb1, by omega, hrem, by rw [hcb_cnt]; exact hi5⟩
  have hcw64 : c.cwnd.val ≤ 18446744073709551615 := by
    have := u64_val_lt c.cwnd
    omega
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt_ms now false
      (c', cb')).mp run with
  | fast inFast => exact absurd inFast nonFast
  | nothing _ zero =>
    have : acked.val = 0 := by rw [zero]; rfl
    omega
  | appLimited _ _ app => cases app
  | slow _ _ _ slowStart =>
    have : c.ssthresh.val < c.cwnd.val := avoidance
    have : c.cwnd.val ≤ c.ssthresh.val := slowStart
    omega
  | @friendly e _ _ _ _ _ _ _ epoch _ hcb' =>
    obtain ⟨hact', hwest, hrem, hcnt⟩ := common e cb' epoch hcb'
    have hwv := TcpEffect.greater_val c.cwnd cb'.w_est
    refine ⟨?_, Or.inr ?_, hact', hwest, hrem, hcnt⟩
    · show c.cwnd.val ≤ (TcpEffect.greater c.cwnd cb'.w_est).val
      omega
    · show (TcpEffect.greater c.cwnd cb'.w_est).val ≤ _
      rw [hwv]
      exact max_le (le_trans (le_max_right W _) (Nat.le_add_right _ _)) hwest
  | @concave e cb_out t_ms _ target delta p num q r _ _ _ _ epoch _ hcb_out _ _ targetRun
      deltaRun grow hi10 hnum hi11 hi16 =>
    obtain ⟨hact', hwest, hrem, hcnt⟩ := common e cb_out epoch hcb_out
    have hdv : delta.val = target.val - c.cwnd.val := sub0_val deltaRun
    have increases : c.cwnd.val < target.val := by
      have h : 0 < delta.val := grow.1
      omega
    have bounded := cubic_target_increase_le_largest_window c.cwnd cb_out.w_max
      cb_out.k_ms c.mss t_ms rtt_ms target targetRun increases
    have halfb := cubic_target_increase_le_half c.cwnd cb_out.w_max
      cb_out.k_ms c.mss t_ms rtt_ms target targetRun increases
    have hi10v : p.val = delta.val * c.mss.val := by
      rw [mul_ok_val hi10, cast_u64_to_u128_val, cast_u64_to_u128_val]
    have hnumv : num.val = cb_out.cwnd_cnt.val + delta.val * c.mss.val := by
      rw [add_ok_val hnum, cast_u64_to_u128_val, hi10v]
    have hi11v : q.val = num.val / c.cwnd.val := by
      rw [(div_ok_val hi11).2, cast_u64_to_u128_val]
    have hi16v : r.val = num.val % c.cwnd.val := by
      rw [(rem_ok_val hi16).2, cast_u64_to_u128_val]
    have hcast11 : (UScalar.cast .U64 q).val ≤ q.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    have hincle : (TcpEffect.lesser (UScalar.cast .U64 q) c.mss).val ≤ num.val / c.cwnd.val := by
      rw [TcpEffect.lesser_val]
      omega
    have hhalf' : num.val / c.cwnd.val ≤ (c.mss.val + 1) / 2 := by
      rw [hnumv]
      exact ca_inc_le_half hcnt (by omega)
    have hwin := TcpEffect.Congestion.grown_val c (TcpEffect.lesser (UScalar.cast .U64 q) c.mss)
    have hcnt' : (UScalar.cast .U64 r).val < c.cwnd.val := by
      have hm : (UScalar.cast .U64 r).val ≤ r.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have := Nat.mod_lt num.val hcpos
      omega
    refine ⟨?_, Or.inl ?_, hact', hwest, hrem, hcnt'⟩
    · show c.cwnd.val ≤
        (TcpEffect.Congestion.grown c (TcpEffect.lesser (UScalar.cast .U64 q) c.mss)).val
      omega
    · show (TcpEffect.Congestion.grown c (TcpEffect.lesser (UScalar.cast .U64 q) c.mss)).val ≤ _
      omega
  | @flat e _ _ _ _ _ _ _ _ _ epoch _ hcb' =>
    obtain ⟨hact', hwest, hrem, hcnt⟩ := common e cb' epoch hcb'
    refine ⟨Nat.le_refl _, Or.inl ?_, hact', hwest, hrem, hcnt⟩
    show c.cwnd.val ≤ _
    omega

end TcpLayerCubic
