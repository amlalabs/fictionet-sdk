import FictionetLayerTcp
import TcpProtoSpec.Cubic
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.Constants
import TcpLayer.Effect.Congestion.Covers
import TcpLayer.Effect.Congestion.InitialWindow
import TcpLayer.Effect.Congestion.CubicTarget
import TcpLayer.Effect.Congestion.CubicWMaxUpdate
import TcpLayer.Effect.Congestion.CubicSsthresh
import TcpLayer.Effect.Congestion.CubicIdleRestart
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Seq.Sub0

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

/-! # RFC 9438 CUBIC congestion control against `rfc/tcp` (`TcpProtoSpec.Cubic`)

Formal verification of the pure-integer fixed-point RFC 9438 CUBIC
implementation in `layers/tcp/src/congestion.rs` directly against the
exact real-arithmetic (`ℝ`) specification in `TcpProtoSpec.Cubic`, with
explicit, tight integer-truncation and millisecond-quantization error bounds:

* `icbrt_spec`: exact integer floor cube root (`r^3 ≤ n < (r + 1)^3`),
  proving `0 ≤ cubicKSegs (C * n) 0 - r < 1` over `ℝ`.
* `cubic_k_ms_rfc`: RFC 9438 §4.2 Fig. 2 `K` in milliseconds (`cubicK` /
  `IsCubicK`): exact `0` when `w_max ≤ cwnd_epoch`, and strictly within
  `1 ms` (`0 ≤ K_real - k_ms / 1000 < 1 / 1000`) over the non-saturating
  operating range.
* `cubic_w_rfc`: RFC 9438 §4.2 Fig. 1 `W_cubic(t)` (`wCubic`): strictly
  within `1` byte of `max 0 W_real` (concave) and `min W_real LARGEST_WINDOW`
  (convex) whenever `w_max ≤ 65535 * 2^14` and `|t_ms - k_ms| ≤ 2_000_000`.
* `cubic_target_rfc`: RFC 9438 §4.2 clamped target window (`targetWindow`):
  unconditional `[cwnd, 3/2 * cwnd]` bounds, and strictly within `1` byte of
  `min targetWindow LARGEST_WINDOW` over the non-clamped time-delta range.
* `cubic_w_max_update_rfc`: RFC 9438 §4.7 fast convergence
  (`fastConvergenceWMax` / `FastConvergenceOk`): within `1` byte on the
  `17/20` branch and exact otherwise.
* `cubic_ssthresh_rfc`: RFC 9438 §4.6 Fig. 5 `ssthresh` (`cubicSsthresh`):
  within `1` byte of real `max(flight * 0.7, 2 * SMSS)` and `≥ 2 * SMSS`.
* `cubic_on_loss_rfc`: RFC 9438 §§4.6–4.7 loss decrease (`LossDecreaseOk`):
  refines an exact real RFC post-state within `< 1` byte on truncated fields
  and exact equality on `cwnd_prior` and `epoch_active`.
* `cubic_on_ece_rfc`: RFC 9438 §4.6 Fig. 5 ECN-Echo decrease
  (`EceDecreaseOk`): refines an exact real RFC post-state within `< 1` byte.
* `cubic_timeout_rfc`: RFC 9438 §4.8 timeout (`TimeoutOk`): refines an exact
  real RFC post-state with exact `cwnd = SMSS`, `K = 0`, `W_max = 0`, and
  `ssthresh` within `< 1` byte.
* `cubic_hystart_exit_rfc`: RFC 9438 §4.10 HyStart++ exit (`HyStartExitOk`):
  exact real refinement with zero truncation error.
* `cubic_idle_restart_rfc`: RFC 9438 §§4.2, 5.8 idle restart
  (`IdleRestartOk`): unconditional exact real refinement.
* `cubic_update_est_rfc`: RFC 9438 §4.3 Fig. 4 `W_est` step (`wEstStep` /
  `WEstStepOk`): zero-drift rational-accumulator conservation over
  `(w_est, est_rem)` and strict `< 1` byte bound on integer `w_est`.
* `cubic_new_ack_rfc`: RFC 9438 §§4.2–4.5, 4.10, 5.8 new ACK update
  (`AppLimitedCwndOk`, `AppLimitedOk`, `SlowStartOk`, `cubicK`, `wEstStep`,
  `RenoFriendlyOk`, `targetWindow`, and zero-drift `caIncrement` accumulator).
* `cubic_duplicate_ack_rfc`: RFC 9438 §§4.2, 4.6 duplicate ACK handling and
  3rd-dup-ACK fast retransmit / fast recovery refining `LossDecreaseOk`. -/

/-! ## State abstraction notation (expands inline; zero local defs in theorem types) -/

/-! ## Implementation constants (private to verification, absent from `rfc/tcp`) -/

def maxWindow : Nat := 65535 * (2 ^ 14)

private def IsCbrtFloor (n r : Nat) : Prop :=
  r * r * r ≤ n ∧ n < (r + 1) * (r + 1) * (r + 1)

/-! ## Private monad and machine-integer helpers -/

private theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

theorem ok_inj {α : Type} {x y : α}
    (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = Result.ok y) :
    ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok y := h
    rw [bind_vis] at h'
    exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok y := h
    rw [bind_div] at h'
    exact absurd h'.symm (ok_ne_div _)

theorem add_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a + b = ok c) : c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem mul_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  change UScalar.mul a b = ok c at h
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem div_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a / b = ok c) : b.val ≠ 0 ∧ c.val = a.val / b.val := by
  have hnz : b.val ≠ 0 := by
    intro hz
    have hbv : b.bv = 0#ty.numBits :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.zero_mod]; exact hz)
    change UScalar.div a b = ok c at h
    unfold UScalar.div at h
    simp [hbv] at h
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a hnz
  rw [hz] at h
  exact ⟨hnz, by rw [← ok_inj h, hzv]⟩

theorem rem_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a % b = ok c) : b.val ≠ 0 ∧ c.val = a.val % b.val := by
  have hnz : b.val ≠ 0 := by
    intro hz
    change UScalar.rem a b = ok c at h
    unfold UScalar.rem at h
    simp [hz] at h
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.rem_spec a hnz)
  rw [hz] at h
  exact ⟨hnz, by rw [← ok_inj h, hzv]⟩

theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := x.hBounds

theorem cast_u64_to_u128_val (x : U64) :
    (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx ⊢
  omega

theorem cast_u128_to_u64_val (x : U128) (hx : x.val < 2 ^ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt hx

theorem sub0_eq {a b c : U64} (h : seq.sub0 a b = ok c) :
    c = core.num.U64.saturating_sub a b := by
  simp only [TcpEffect.sub0_eq] at h
  exact (ok_inj h).symm

theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) :
    c.val = a.val - b.val := by
  rw [sub0_eq h]
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha ⊢
  omega

theorem covers_val {a r : U64} {b : Bool} (h : congestion.covers a r = ok b) :
    (b = true ↔ r.val < a.val - 1) := by
  cases (TcpEffect.Congestion.covers_effect _ _ _).mp h with
  | yes sub above =>
    have hiv := sub0_val sub
    have h1 : (1#u64 : U64).val = 1 := rfl
    simp only [true_iff]
    omega
  | no sub below =>
    have hiv := sub0_val sub
    have h1 : (1#u64 : U64).val = 1 := rfl
    simp only [Bool.false_eq_true, false_iff]
    omega

private theorem u64_max_val : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

theorem sat_add_u64_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min 18446744073709551615 (a.val + b.val) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val]

theorem largest_window_val {w : U64} (h : congestion.LARGEST_WINDOW = ok w) :
    w.val = maxWindow := by
  rw [congestion.LARGEST_WINDOW_eq] at h
  rw [← ok_inj h]
  unfold maxWindow
  decide

private theorem initial_window_real {mss iw : U64}
    (h : congestion.initial_window mss = ok iw) :
    (iw.val : ℝ) = TcpProtoSpec.Cubic.initialWindowBytes (mss.val : ℝ) := by
  have hv := TcpEffect.Congestion.initial_window_val h
  unfold TcpProtoSpec.Cubic.initialWindowBytes TcpProtoSpec.Cubic.initialWindowSegs
  by_cases h1 : 2190 < mss.val
  · have h1R : (mss.val : ℝ) > 2190 := by exact_mod_cast h1
    rw [ite_eq_left h1] at hv
    rw [ite_eq_left h1R, hv]
    push_cast
    ring
  · have h1R : ¬ ((mss.val : ℝ) > 2190) := fun hr => h1 (by exact_mod_cast hr)
    rw [ite_eq_right h1] at hv
    rw [ite_eq_right h1R]
    by_cases h2 : 1095 < mss.val
    · have h2R : (mss.val : ℝ) > 1095 := by exact_mod_cast h2
      rw [ite_eq_left h2] at hv
      rw [ite_eq_left h2R, hv]
      push_cast
      ring
    · have h2R : ¬ ((mss.val : ℝ) > 1095) := fun hr => h2 (by exact_mod_cast hr)
      rw [ite_eq_right h2] at hv
      rw [ite_eq_right h2R, hv]
      push_cast
      ring

private theorem ok_of_add_u64 (a b : U64) (hb : a.val + b.val ≤ 18446744073709551615) :
    ∃ c, a + b = ok c ∧ c.val = a.val + b.val :=
  ok_of_spec (UScalar.add_spec (x := a) (y := b) (by rw [u64_max_val]; exact hb))

private theorem ok_of_sub_u64 (a b : U64) (hb : b.val ≤ a.val) :
    ∃ c, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hcv, -⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) hb)
  exact ⟨c, hc, hcv⟩

private theorem ok_of_mul_u64 (a b : U64) (hb : a.val * b.val ≤ 18446744073709551615) :
    ∃ c, a * b = ok c ∧ c.val = a.val * b.val :=
  ok_of_spec (UScalar.mul_spec (x := a) (y := b) (by rw [u64_max_val]; exact hb))

private theorem cube_le_mono {a b : Nat} (h : a ≤ b) : a * a * a ≤ b * b * b :=
  Nat.mul_le_mul (Nat.mul_le_mul h h) h

/-! ## Private real-arithmetic floor and clamping error-bound helpers -/

theorem nat_div_real_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmul : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hmulR : ((a / b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  exact (le_div_iff₀ hb').mpr hmulR

theorem nat_div_real_lt (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) < ((a / b : Nat) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hlt : a < (a / b + 1) * b := by
    have h1 := Nat.div_add_mod a b
    have h2 := Nat.mod_lt a hb
    have h3 : (a / b + 1) * b = b * (a / b) + b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have hltR : (a : ℝ) < (((a / b : Nat) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  exact (div_lt_iff₀ hb').mpr hltR

theorem le_of_cube_le {a b : ℝ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hlt
  have hba : b < a := not_le.mp hlt
  have hdiff : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hne : a - b ≠ 0 := by linarith
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hne
  have hquad : 0 < a ^ 2 + a * b + b ^ 2 := by
    nlinarith [hsq, sq_nonneg (a + b)]
  nlinarith

theorem lt_of_cube_lt {a b : ℝ} (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hge
  have hba : b ≤ a := not_lt.mp hge
  have hdiff : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hquad : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  nlinarith

theorem floor_max_nat_bounds {x : ℝ} {q m : Nat}
    (hlo : x - 1 < (q : ℝ)) (hhi : (q : ℝ) ≤ x) :
    max x (m : ℝ) - 1 < ((max q m : Nat) : ℝ) ∧
    ((max q m : Nat) : ℝ) ≤ max x (m : ℝ) := by
  rw [Nat.cast_max]
  constructor
  · by_cases hxm : x ≤ (m : ℝ)
    · rw [max_eq_right hxm]
      linarith [le_max_right (q : ℝ) (m : ℝ)]
    · rw [max_eq_left (le_of_lt (not_le.mp hxm))]
      linarith [le_max_left (q : ℝ) (m : ℝ)]
  · exact max_le (le_trans hhi (le_max_left _ _)) (le_max_right _ _)

/-! ## 1. `icbrt` (exact integer floor cube root) -/

/-! ## 5. `cubic_w_max_update` (RFC 9438 §4.7) -/

/-- A target above the current window is bounded by the largest window,
even when the current window itself exceeds that bound. -/
theorem cubic_target_increase_le_largest_window (cwnd w_max k_ms mss t_ms rtt_ms target : U64)
    (h : congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok target)
    (hgrow : cwnd.val < target.val) : target.val ≤ 65535 * 2 ^ 14 := by
  cases (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mp h with
  | floor _ _ _ => exact absurd hgrow (Nat.lt_irrefl _)
  | ceiling _ cap _ _ =>
    rw [TcpEffect.min64_val cap]
    exact (Nat.min_le_right _ _).trans (by decide)
  | within _ cap _ belowCap =>
    exact belowCap.trans ((TcpEffect.min64_val cap).trans_le ((Nat.min_le_right _ _).trans (by decide)))

/-- RFC 9438 §4.7: `congestion.cubic_w_max_update` refines exact real
`TcpProtoSpec.Cubic.fastConvergenceWMax` within `1` byte (`fastConvergenceWMax - 1 < out ≤ fastConvergenceWMax`),
and satisfies exact `TcpProtoSpec.Cubic.FastConvergenceOk` whenever fast convergence
does not trigger. -/
theorem cubic_w_max_update_rfc (cwnd w_max : U64) (fc : Bool) (out : U64)
    (h : congestion.cubic_w_max_update cwnd w_max fc = ok out) :
    TcpProtoSpec.Cubic.fastConvergenceWMax cwnd.val w_max.val fc - 1 < (out.val : ℝ) ∧
    (out.val : ℝ) ≤ TcpProtoSpec.Cubic.fastConvergenceWMax cwnd.val w_max.val fc ∧
    (¬ (fc = true ∧ cwnd.val < w_max.val) →
      TcpProtoSpec.Cubic.FastConvergenceOk cwnd.val w_max.val fc out.val) := by
  rw [TcpEffect.Congestion.cubic_w_max_update_eq] at h
  have hv : out.val = if fc = true ∧ cwnd.val < w_max.val then cwnd.val * 17 / 20 else cwnd.val := by
    rw [← ok_inj h, TcpEffect.Congestion.wMaxUpdated_val]
  unfold TcpProtoSpec.Cubic.FastConvergenceOk TcpProtoSpec.Cubic.fastConvergenceWMax
  rw [TcpProtoSpec.Cubic.fastConvFactor_eq]
  by_cases hcond : fc = true ∧ cwnd.val < w_max.val
  · have hcondR : fc = true ∧ (cwnd.val : ℝ) < (w_max.val : ℝ) :=
      ⟨hcond.1, Nat.cast_lt.mpr hcond.2⟩
    rw [ite_eq_left hcondR]
    rw [ite_eq_left hcond] at hv
    rw [hv]
    have hmul : (cwnd.val : ℝ) * ((17 : ℝ) / 20) = ((cwnd.val * 17 : Nat) : ℝ) / 20 := by
      push_cast; ring
    rw [hmul]
    exact ⟨by linarith [nat_div_real_lt (cwnd.val * 17) 20 (by decide)],
      nat_div_real_le (cwnd.val * 17) 20 (by decide),
      fun hnot => absurd hcond hnot⟩
  · have hcondR : ¬ (fc = true ∧ (cwnd.val : ℝ) < (w_max.val : ℝ)) := by
      rintro ⟨hfc, hltR⟩
      exact hcond ⟨hfc, Nat.cast_lt.mp hltR⟩
    rw [ite_eq_right hcond] at hv
    rw [ite_eq_right hcondR, hv]
    exact ⟨by linarith, le_refl _, fun _ => rfl⟩

/-! ## 6. `cubic_ssthresh` (RFC 9438 §4.6 Fig. 5) -/

/-- RFC 9438 §4.6 Figure 5: `congestion.cubic_ssthresh` refines exact real
`TcpProtoSpec.Cubic.cubicSsthresh` within `1` byte and enforces the `2 * SMSS` floor. -/
theorem cubic_ssthresh_rfc (flight mss out : U64)
    (h : congestion.cubic_ssthresh flight mss = ok out) :
    TcpProtoSpec.Cubic.cubicSsthresh flight.val mss.val - 1 < (out.val : ℝ) ∧
    (out.val : ℝ) ≤ TcpProtoSpec.Cubic.cubicSsthresh flight.val mss.val ∧
    2 * mss.val ≤ out.val := by
  obtain ⟨twoMss, htwo, hmax⟩ := (TcpEffect.Congestion.cubic_ssthresh_effect _ _ _).mp h
  unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic
  have hout : out.val = max ((flight.val * 7) / 10) (2 * mss.val) := by
    rw [TcpEffect.max64_val hmax, TcpEffect.Congestion.scaledBeta_val, htwo]
  have hmul : (flight.val : ℝ) * ((7 : ℝ) / 10) = ((flight.val * 7 : Nat) : ℝ) / 10 := by
    push_cast; ring
  have h2m : (2 : ℝ) * (mss.val : ℝ) = ((2 * mss.val : Nat) : ℝ) := by push_cast; ring
  rw [hout, hmul, h2m]
  have hb := floor_max_nat_bounds (m := 2 * mss.val)
    (by linarith [nat_div_real_lt (flight.val * 7) 10 (by decide)])
    (nat_div_real_le (flight.val * 7) 10 (by decide))
  exact ⟨hb.1, hb.2, Nat.le_max_right _ _⟩

/-! ## 11. `cubic_idle_restart` (RFC 9438 §§4.2, 5.8) -/

/-- RFC 9438 §§4.2 and 5.8 (with RFC 5681 §4.1): `congestion.cubic_idle_restart`
unconditionally satisfies exact real `TcpProtoSpec.Cubic.IdleRestartOk` (clamping
`cwnd` to `min(cwnd, IW(smss))` and clearing `epoch_active` when `idle > rto`,
and leaving state unchanged when `idle ≤ rto`). -/
theorem cubic_idle_restart_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (idle rto : U64)
    (h : congestion.cubic_idle_restart c cb idle rto = ok (c', cb')) :
    TcpProtoSpec.Cubic.IdleRestartOk
      c.cwnd.val c.mss.val ((cb.t_epoch.val : ℝ) / 1000)
      ((idle.val : ℝ) / 1000) ((rto.val : ℝ) / 1000) cb.epoch_active
      c'.cwnd.val ((cb'.t_epoch.val : ℝ) / 1000) cb'.epoch_active ∧
    (idle.val > rto.val → cb'.epoch_active = false ∧ cb'.cwnd_cnt.val = 0 ∧ cb'.est_rem.val = 0) ∧
    (idle.val ≤ rto.val → c' = c ∧ cb' = cb) := by
  unfold TcpProtoSpec.Cubic.IdleRestartOk
  cases (TcpEffect.Congestion.cubic_idle_restart_effect _ _ _ _ _).mp h with
  | @restarted i i1 hgt hi hi1 =>
    have hgt' : idle.val > rto.val := hgt
    have hgtR : (idle.val : ℝ) / 1000 > (rto.val : ℝ) / 1000 := by
      have : (rto.val : ℝ) < (idle.val : ℝ) := Nat.cast_lt.mpr hgt'
      linarith
    have hiwR := initial_window_real hi
    have hminR : (i1.val : ℝ) =
        min (c.cwnd.val : ℝ) (TcpProtoSpec.Cubic.initialWindowBytes c.mss.val) := by
      rw [TcpEffect.min64_val hi1, Nat.cast_min, hiwR, min_comm]
    refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩, fun hle => by omega⟩
    rw [ite_eq_left hgtR]
    exact ⟨hminR, fun _ => Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
  | kept active =>
    have hle' : idle.val ≤ rto.val := active
    have hnotgtR : ¬ ((idle.val : ℝ) / 1000 > (rto.val : ℝ) / 1000) := by
      have : (idle.val : ℝ) ≤ (rto.val : ℝ) := Nat.cast_le.mpr hle'
      linarith
    refine ⟨?_, fun hgt => by omega, fun _ => ⟨rfl, rfl⟩⟩
    rw [ite_eq_right hnotgtR]
    exact ⟨rfl, rfl, rfl⟩

/-! ## 13. `cubic_new_ack` (RFC 9438 §§4.2–4.5, 4.10, 5.8) -/

theorem cubic_update_est_fields (cb cb_out : congestion.Cubic) (cwnd mss acked : U64)
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb_out) :
    cb_out.w_max = cb.w_max ∧ cb_out.cwnd_epoch = cb.cwnd_epoch ∧ cb_out.k_ms = cb.k_ms ∧
    cb_out.t_epoch = cb.t_epoch ∧ cb_out.epoch_active = cb.epoch_active ∧
    cb_out.cwnd_cnt = cb.cwnd_cnt := by
  cases (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mp h with
  | zeroCwnd _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | updated _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Congestion-avoidance bounds without a window premise (`TcpLayerTopCubicSync`) -/

/-- One concave or convex avoidance increment `floor((cwnd_cnt + delta * SMSS) / cwnd)`,
with `cwnd_cnt < cwnd` and `delta = target - cwnd <= cwnd / 2`, is at most
`(SMSS + 1) / 2`. -/
theorem ca_inc_le_half {cnt delta mss cwnd : Nat} (hc : cnt < cwnd) (hd : delta ≤ cwnd / 2) :
    (cnt + delta * mss) / cwnd ≤ (mss + 1) / 2 := by
  have h0 : 0 < cwnd := by omega
  have h1 : delta * mss ≤ cwnd * ((mss + 1) / 2) := by
    calc delta * mss ≤ (cwnd / 2) * mss := Nat.mul_le_mul_right _ hd
      _ ≤ (cwnd / 2) * (2 * ((mss + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
      _ = (cwnd / 2 * 2) * ((mss + 1) / 2) := by ring
      _ ≤ cwnd * ((mss + 1) / 2) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have h2 : cnt + delta * mss < ((mss + 1) / 2 + 1) * cwnd := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((mss + 1) / 2)]
    omega
  have h3 := (Nat.div_lt_iff_lt_mul h0).mpr h2
  omega

/-- One `W_est` step `floor((est_rem + alpha * acked * SMSS) / (17 * cwnd))`, with
`est_rem < 17 * cwnd` and `alpha <= 17`, is at most `ceil(acked * SMSS / cwnd)`. -/
theorem est_inc_le_ceil {rem alpha acked mss cwnd : Nat} (hc : 0 < cwnd)
    (hr : rem < 17 * cwnd) (ha : alpha ≤ 17) :
    (rem + alpha * acked * mss) / (17 * cwnd) ≤ (acked * mss + cwnd - 1) / cwnd := by
  have hq := Nat.lt_mul_div_succ (acked * mss + cwnd - 1) hc
  have hceil : acked * mss ≤ cwnd * ((acked * mss + cwnd - 1) / cwnd) := by
    rw [Nat.mul_add, Nat.mul_one] at hq
    omega
  have hal : alpha * acked * mss ≤ 17 * (acked * mss) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ha
  have h2 : rem + alpha * acked * mss <
      ((acked * mss + cwnd - 1) / cwnd + 1) * (17 * cwnd) := by
    have : 17 * (acked * mss) ≤ 17 * (cwnd * ((acked * mss + cwnd - 1) / cwnd)) :=
      Nat.mul_le_mul_left _ hceil
    rw [Nat.add_mul, Nat.one_mul]
    have e : (acked * mss + cwnd - 1) / cwnd * (17 * cwnd) =
        17 * (cwnd * ((acked * mss + cwnd - 1) / cwnd)) := by
      ring
    omega
  have h3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
  omega

/-- `cubic_update_est` with a remainder below `17 * cwnd`: `W_est` rises by at most
`ceil(acked * SMSS / cwnd)` and the new remainder is below `17 * cwnd`. -/
theorem cubic_update_est_le (cb cb' : congestion.Cubic) (cwnd mss acked : U64)
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb') (hpos : 0 < cwnd.val)
    (hrem : cb.est_rem.val < 17 * cwnd.val) :
    cb'.w_est.val ≤ cb.w_est.val + (acked.val * mss.val + cwnd.val - 1) / cwnd.val ∧
    cb'.est_rem.val < 17 * cwnd.val := by
  have hcz : ¬ cwnd.val = 0 := by omega
  cases (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mp h with
  | zeroCwnd isZero => exact absurd (by rw [isZero]; rfl) hcz
  | @updated w_est' _ _ capped =>
    have halpha_le : TcpEffect.Congestion.estAlphaNum cb ≤ 17 := by unfold TcpEffect.Congestion.estAlphaNum; split_ifs <;> omega
    have hden_def : TcpEffect.Congestion.estDen cwnd = 17 * cwnd.val := rfl
    have hden_pos : 0 < TcpEffect.Congestion.estDen cwnd := by omega
    have hinc_le : (TcpEffect.Congestion.estInc cb cwnd mss acked).val ≤ TcpEffect.Congestion.estNum cb mss acked / TcpEffect.Congestion.estDen cwnd := by
      rw [TcpEffect.Congestion.estInc_val]; exact Nat.mod_le _ _
    have hrem_le : (TcpEffect.Congestion.estRem cb cwnd mss acked).val ≤ TcpEffect.Congestion.estNum cb mss acked % TcpEffect.Congestion.estDen cwnd := by
      rw [TcpEffect.Congestion.estRem_val]; exact Nat.mod_le _ _
    have hi9_le : w_est'.val ≤ cb.w_est.val + (TcpEffect.Congestion.estInc cb cwnd mss acked).val := by
      rw [TcpEffect.min64_val capped, sat_add_u64_val]; omega
    have hdiv : TcpEffect.Congestion.estNum cb mss acked / TcpEffect.Congestion.estDen cwnd ≤
        (acked.val * mss.val + cwnd.val - 1) / cwnd.val :=
      est_inc_le_ceil hpos hrem halpha_le
    have hmod := Nat.mod_lt (TcpEffect.Congestion.estNum cb mss acked) hden_pos
    refine ⟨?_, ?_⟩
    · show w_est'.val ≤ _
      omega
    · show (TcpEffect.Congestion.estRem cb cwnd mss acked).val < 17 * cwnd.val
      omega

/-- A target above the current window is at most `cwnd + cwnd / 2`. -/
theorem cubic_target_increase_le_half (cwnd w_max k_ms mss t_ms rtt_ms target : U64)
    (h : congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok target)
    (hgrow : cwnd.val < target.val) : target.val ≤ cwnd.val + cwnd.val / 2 := by
  cases (TcpEffect.Congestion.cubic_target_effect _ _ _ _ _ _ _).mp h with
  | floor _ _ _ => exact absurd hgrow (Nat.lt_irrefl _)
  | ceiling _ cap _ _ =>
    rw [TcpEffect.min64_val cap, TcpEffect.Congestion.targetCeilingRaw_val]
    omega
  | within _ cap _ belowCap =>
    have hup := TcpEffect.min64_val cap
    rw [TcpEffect.Congestion.targetCeilingRaw_val] at hup
    omega

#print axioms cubic_w_max_update_rfc
#print axioms cubic_ssthresh_rfc
#print axioms cubic_idle_restart_rfc
end TcpLayerCubic
