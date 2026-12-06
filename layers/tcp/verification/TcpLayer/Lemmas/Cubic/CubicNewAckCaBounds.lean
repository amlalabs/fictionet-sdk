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
  have epochProps {cb1} (epoch : TcpEffect.Congestion.EpochPrepared c cb now cb1) :
      cb1.epoch_active = true ∧ cb1.w_est.val ≤ max W c.cwnd.val ∧
      cb1.est_rem.val < 17 * c.cwnd.val ∧ cb1.cwnd_cnt.val < c.cwnd.val := by
    cases epoch with
    | active isActive =>
      obtain ⟨h1, h2, h3⟩ := hw isActive
      exact ⟨isActive, h1, h2, h3⟩
    | startAtCwnd =>
      have hz : (0#u64).val = 0 := rfl
      exact ⟨rfl, le_max_right _ _, by dsimp only; rw [hz]; omega, by dsimp only; rw [hz]; omega⟩
    | startBelowWMax =>
      have hz : (0#u64).val = 0 := rfl
      exact ⟨rfl, le_max_right _ _, by dsimp only; rw [hz]; omega, by dsimp only; rw [hz]; omega⟩
  have estStep {cb1 cb2} (epoch : TcpEffect.Congestion.EpochPrepared c cb now cb1)
      (hcb_out : congestion.cubic_update_est cb1 c.cwnd c.mss acked = ok cb2) :
      cb2.epoch_active = true ∧
      cb2.w_est.val ≤ max W c.cwnd.val + (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val ∧
      cb2.est_rem.val < 17 * c.cwnd.val ∧ cb2.cwnd_cnt.val < c.cwnd.val := by
    obtain ⟨hb1, hi2, hi6, hi5⟩ := epochProps epoch
    obtain ⟨-, -, -, -, hcb_act, hcb_cnt⟩ :=
      cubic_update_est_fields _ cb2 c.cwnd c.mss acked hcb_out
    obtain ⟨hwe, hrem⟩ := cubic_update_est_le _ cb2 c.cwnd c.mss acked hcb_out hcpos hi6
    have hceil : (acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val ≤
        (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val := by
      apply Nat.div_le_div_right
      rw [Nat.mul_assoc 3]
      omega
    exact ⟨by rw [hcb_act]; exact hb1, by omega, hrem, by rw [hcb_cnt]; exact hi5⟩
  cases (TcpEffect.Congestion.cubic_new_ack_effect _ _ _ _ _ _ _ _).mp run with
  | fastRecovery inRecovery _ => exact absurd inRecovery nonFast
  | zeroAcked _ isZero =>
    have h0 : acked.val = 0 := by rw [isZero]; rfl
    omega
  | appLimited _ _ limited => cases limited
  | slowStart _ _ _ slow _ _ => exfalso; have : c.ssthresh.val < c.cwnd.val := avoidance; omega
  | @tcpFriendly _ cb2 _ _ w _ _ _ _ epoch _ est _ _ raised =>
    obtain ⟨hact', hwest, hrem, hcnt⟩ := estStep epoch est
    have hwv := TcpEffect.max64_val raised
    refine ⟨?_, Or.inr ?_, hact', hwest, hrem, hcnt⟩
    · show c.cwnd.val ≤ w.val; omega
    · show w.val ≤ _
      rw [hwv]
      exact max_le (le_trans (le_max_right W _) (Nat.le_add_right _ _)) hwest
  | @cubicGrow cb1 cb2 t_ms _ target delta inc window _ _ _ _ epoch _ est _ _ targetRun deltaRun posDelta _ fits hinc windowRun =>
    obtain ⟨hact', hwest, hrem, hcnt⟩ := estStep epoch est
    have hdv : delta.val = target.val - c.cwnd.val := sub0_val deltaRun
    have increases : c.cwnd.val < target.val := by omega
    have bounded := cubic_target_increase_le_largest_window c.cwnd cb2.w_max
      cb2.k_ms c.mss t_ms rtt_ms target targetRun increases
    have halfb := cubic_target_increase_le_half c.cwnd cb2.w_max
      cb2.k_ms c.mss t_ms rtt_ms target targetRun increases
    have hnumv : TcpEffect.Congestion.caNum cb2.cwnd_cnt delta c.mss =
        cb2.cwnd_cnt.val + delta.val * c.mss.val := rfl
    have hquot : (TcpEffect.Congestion.caQuot cb2.cwnd_cnt delta c.mss c.cwnd).val ≤
        TcpEffect.Congestion.caNum cb2.cwnd_cnt delta c.mss / c.cwnd.val := by
      rw [TcpEffect.Congestion.caQuot_val]; exact Nat.mod_le _ _
    have hincle : inc.val ≤ TcpEffect.Congestion.caNum cb2.cwnd_cnt delta c.mss / c.cwnd.val := by
      rw [TcpEffect.min64_val hinc]; omega
    have hhalf' : TcpEffect.Congestion.caNum cb2.cwnd_cnt delta c.mss / c.cwnd.val ≤
        (c.mss.val + 1) / 2 := by
      rw [hnumv]; exact ca_inc_le_half hcnt (by omega)
    have hlw : (1073725440#u64).val = 65535 * 2 ^ 14 := rfl
    have hw1 : window.val ≤ c.cwnd.val + inc.val := by
      rw [TcpEffect.min64_val windowRun, sat_add_u64_val]; omega
    have hw2 : c.cwnd.val ≤ window.val := by
      rw [TcpEffect.min64_val windowRun, sat_add_u64_val, hlw]; omega
    have hcnt' : (TcpEffect.Congestion.caRem cb2.cwnd_cnt delta c.mss c.cwnd).val < c.cwnd.val := by
      rw [TcpEffect.Congestion.caRem_val]
      have hm := Nat.mod_lt (TcpEffect.Congestion.caNum cb2.cwnd_cnt delta c.mss) hcpos
      have hml := Nat.mod_le (TcpEffect.Congestion.caNum cb2.cwnd_cnt delta c.mss % c.cwnd.val) (2 ^ 64)
      omega
    exact ⟨hw2, Or.inl (by show window.val ≤ _; omega), hact', hwest, hrem, hcnt'⟩
  | @cubicHold cb1 cb2 _ _ _ _ _ _ _ _ epoch _ est _ _ _ _ _ =>
    obtain ⟨hact', hwest, hrem, hcnt⟩ := estStep epoch est
    exact ⟨Nat.le_refl _, Or.inl (by show c.cwnd.val ≤ _; omega), hact', hwest, hrem, hcnt⟩

end TcpLayerCubic
