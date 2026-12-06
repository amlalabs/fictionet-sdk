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
  unfold congestion.cubic_new_ack at run
  obtain ⟨⟨mode, fast⟩, hmode, run⟩ := bind_ok_inv run
  have notFast : fast = false := by
    cases he : c.recovery with
    | None => rw [he] at hmode; exact (Prod.mk.inj (ok_inj hmode)).2.symm
    | Fast => exact absurd he nonFast
    | Timeout => rw [he] at hmode; exact (Prod.mk.inj (ok_inj hmode)).2.symm
  subst fast
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
  have hne : ¬ acked = 0#u64 := by
    intro hz
    have : acked.val = 0 := by rw [hz]; rfl
    omega
  simp only [hne, ↓reduceIte, not_le_of_gt avoidance] at run
  have hcpos : 0 < c.cwnd.val := by
    have : c.ssthresh.val < c.cwnd.val := avoidance
    omega
  obtain ⟨⟨i, i1, i2, i3, i4, b1, i5, i6⟩, hinit, run⟩ := bind_ok_inv run
  obtain ⟨t_ms, -, run⟩ := bind_ok_inv run
  obtain ⟨cb_out, hcb_out, run⟩ := bind_ok_inv run
  obtain ⟨w_now, -, run⟩ := bind_ok_inv run
  have hinit_props : b1 = true ∧ i2.val ≤ max W c.cwnd.val ∧ i6.val < 17 * c.cwnd.val ∧
      i5.val < c.cwnd.val := by
    cases hact : cb.epoch_active
    · simp only [hact, Bool.false_eq_true, ↓reduceIte] at hinit
      obtain ⟨⟨i7, i8⟩, -, hinit⟩ := bind_ok_inv hinit
      have heq := ok_inj hinit
      have e0 := congrArg Prod.fst heq
      have e1 := congrArg (fun p => p.2.1) heq
      have e2 := congrArg (fun p => p.2.2.1) heq
      have e3 := congrArg (fun p => p.2.2.2.1) heq
      have e4 := congrArg (fun p => p.2.2.2.2.1) heq
      have e5 := congrArg (fun p => p.2.2.2.2.2.1) heq
      have e6 := congrArg (fun p => p.2.2.2.2.2.2.1) heq
      have e7 := congrArg (fun p => p.2.2.2.2.2.2.2) heq
      subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
      have z : (0#u64).val = 0 := rfl
      exact ⟨rfl, le_max_right _ _, show (0#u64).val < 17 * c.cwnd.val by omega,
        show (0#u64).val < c.cwnd.val by omega⟩
    · simp only [hact, ↓reduceIte] at hinit
      have heq := ok_inj hinit
      have e0 := congrArg Prod.fst heq
      have e1 := congrArg (fun p => p.2.1) heq
      have e2 := congrArg (fun p => p.2.2.1) heq
      have e3 := congrArg (fun p => p.2.2.2.1) heq
      have e4 := congrArg (fun p => p.2.2.2.2.1) heq
      have e5 := congrArg (fun p => p.2.2.2.2.2.1) heq
      have e6 := congrArg (fun p => p.2.2.2.2.2.2.1) heq
      have e7 := congrArg (fun p => p.2.2.2.2.2.2.2) heq
      subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
      obtain ⟨h1, h2, h3⟩ := hw hact
      exact ⟨rfl, h1, h2, h3⟩
  obtain ⟨hb1, hi2, hi6, hi5⟩ := hinit_props
  obtain ⟨-, -, -, -, hcb_act, hcb_cnt⟩ :=
    cubic_update_est_fields _ cb_out c.cwnd c.mss acked hcb_out
  obtain ⟨hwe, hrem⟩ := cubic_update_est_le _ cb_out c.cwnd c.mss acked hcb_out hcpos hi6
  have hwe' : cb_out.w_est.val ≤ i2.val + (acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val :=
    hwe
  have hceil : (acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val ≤
      (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val := by
    apply Nat.div_le_div_right
    rw [Nat.mul_assoc 3]
    omega
  have hwest : cb_out.w_est.val ≤
      max W c.cwnd.val + (3 * acked.val * c.mss.val + c.cwnd.val - 1) / c.cwnd.val := by
    omega
  have hcnt : cb_out.cwnd_cnt.val < c.cwnd.val := by rw [hcb_cnt]; exact hi5
  have hact' : cb_out.epoch_active = true := by rw [hcb_act]; exact hb1
  by_cases reno : w_now < cb_out.w_est
  · simp only [reno, ↓reduceIte] at run
    obtain ⟨w, hw7, run⟩ := bind_ok_inv run
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj run)
    subst hc'; subst hcb'
    have hwv := TcpEffect.max64_val hw7
    refine ⟨?_, Or.inr ?_, hact', hwest, hrem, hcnt⟩
    · show c.cwnd.val ≤ w.val
      omega
    · show w.val ≤ _
      rw [hwv]
      exact max_le (le_trans (le_max_right W _) (Nat.le_add_right _ _)) hwest
  · simp only [reno, ↓reduceIte] at run
    obtain ⟨target, targetRun, run⟩ := bind_ok_inv run
    obtain ⟨delta, deltaRun, run⟩ := bind_ok_inv run
    have positive : c.cwnd > 0#u64 := by
      change 0 < c.cwnd.val
      omega
    by_cases grow : delta > 0#u64
    · simp only [grow, positive, decide_true, Bool.and_self, ↓reduceIte, lift, bind_ok] at run
      have hdv : delta.val = target.val - c.cwnd.val := sub0_val deltaRun
      have increases : c.cwnd.val < target.val := by
        have h : 0 < delta.val := grow
        omega
      have bounded := cubic_target_increase_le_largest_window c.cwnd cb_out.w_max
        cb_out.k_ms c.mss t_ms rtt_ms target targetRun increases
      have halfb := cubic_target_increase_le_half c.cwnd cb_out.w_max
        cb_out.k_ms c.mss t_ms rtt_ms target targetRun increases
      obtain ⟨i10, hi10, run⟩ := bind_ok_inv run
      obtain ⟨num, hnum, run⟩ := bind_ok_inv run
      obtain ⟨i11, hi11, run⟩ := bind_ok_inv run
      obtain ⟨inc, hinc, run⟩ := bind_ok_inv run
      obtain ⟨cap, capRun, run⟩ := bind_ok_inv run
      obtain ⟨window, windowRun, run⟩ := bind_ok_inv run
      obtain ⟨i16, hi16, run⟩ := bind_ok_inv run
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj run)
      subst hc'; subst hcb'
      have hi10v : i10.val = delta.val * c.mss.val := by
        rw [mul_ok_val hi10, cast_u64_to_u128_val, cast_u64_to_u128_val]
      have hnumv : num.val = cb_out.cwnd_cnt.val + delta.val * c.mss.val := by
        rw [add_ok_val hnum, cast_u64_to_u128_val, hi10v]
      have hi11v : i11.val = num.val / c.cwnd.val := by
        rw [(div_ok_val hi11).2, cast_u64_to_u128_val]
      have hi16v : i16.val = num.val % c.cwnd.val := by
        rw [(rem_ok_val hi16).2, cast_u64_to_u128_val]
      have hcast11 : (UScalar.cast .U64 i11).val ≤ i11.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hincle : inc.val ≤ num.val / c.cwnd.val := by
        rw [TcpEffect.min64_val hinc]
        omega
      have hhalf' : num.val / c.cwnd.val ≤ (c.mss.val + 1) / 2 := by
        rw [hnumv]
        exact ca_inc_le_half hcnt (by omega)
      have hcw64 : c.cwnd.val ≤ 18446744073709551615 := by
        have := u64_val_lt c.cwnd
        omega
      have hmw : maxWindow = 65535 * 2 ^ 14 := rfl
      have hw1 : window.val ≤ c.cwnd.val + inc.val := by
        rw [TcpEffect.min64_val windowRun, sat_add_u64_val]
        omega
      have hw2 : c.cwnd.val ≤ window.val := by
        rw [TcpEffect.min64_val windowRun, largest_window_val capRun, sat_add_u64_val, hmw]
        omega
      have hcnt' : (UScalar.cast .U64 i16).val < c.cwnd.val := by
        have hm : (UScalar.cast .U64 i16).val ≤ i16.val := by
          rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
        have := Nat.mod_lt num.val hcpos
        omega
      refine ⟨hw2, Or.inl ?_, hact', hwest, hrem, hcnt'⟩
      show window.val ≤ _
      omega
    · simp only [grow, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj run)
      subst hc'; subst hcb'
      refine ⟨Nat.le_refl _, Or.inl ?_, hact', hwest, hrem, hcnt⟩
      show c.cwnd.val ≤ _
      omega

end TcpLayerCubic
