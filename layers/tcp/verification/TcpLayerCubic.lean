import FictionetLayerTcp
import TcpProtoSpec.Cubic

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerCubic

/-! ## State abstraction notation (expands inline; zero local defs in theorem types) -/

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

/-! ## Implementation constants (private to verification, absent from `rfc/tcp`) -/

private def maxWindow : Nat := 65535 * (2 ^ 14)

private def deltaMaxMs : Nat := 2000000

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

private theorem ok_inj {α : Type} {x y : α}
    (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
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

private theorem add_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a + b = ok c) : c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem sub_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a - b = ok c) : b.val ≤ a.val ∧ c.val = a.val - b.val := by
  have e := UScalar.sub_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact ⟨e.1, by omega⟩

private theorem mul_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a * b = ok c) : c.val = a.val * b.val := by
  have e := UScalar.mul_equiv a b
  change UScalar.mul a b = ok c at h
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

private theorem div_ok_val {ty : UScalarTy} {a b c : UScalar ty}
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

private theorem rem_ok_val {ty : UScalarTy} {a b c : UScalar ty}
    (h : a % b = ok c) : b.val ≠ 0 ∧ c.val = a.val % b.val := by
  have hnz : b.val ≠ 0 := by
    intro hz
    change UScalar.rem a b = ok c at h
    unfold UScalar.rem at h
    simp [hz] at h
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.rem_spec a hnz)
  rw [hz] at h
  exact ⟨hnz, by rw [← ok_inj h, hzv]⟩

private theorem u64_val_lt (x : U64) : x.val < 2 ^ 64 := x.hBounds

private theorem cast_u64_to_u128_val (x : U64) :
    (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  simp only [UScalarTy.numBits] at hx ⊢
  omega

private theorem cast_u128_to_u64_val (x : U128) (hx : x.val < 2 ^ 64) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt hx

private theorem min64_val {a b c : U64} (h : seq.min64 a b = ok c) :
    c.val = min a.val b.val := by
  unfold seq.min64 at h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have : a.val < b.val := hlt
    omega
  · rename_i hge
    rw [← ok_inj h]
    have : ¬ (a.val < b.val) := hge
    omega

private theorem max64_val {a b c : U64} (h : seq.max64 a b = ok c) :
    c.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have : a.val < b.val := hlt
    omega
  · rename_i hge
    rw [← ok_inj h]
    have : ¬ (a.val < b.val) := hge
    omega

private theorem sub0_eq {a b c : U64} (h : seq.sub0 a b = ok c) :
    c = core.num.U64.saturating_sub a b := by
  unfold seq.sub0 at h
  exact (ok_inj h).symm

private theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) :
    c.val = a.val - b.val := by
  rw [sub0_eq h]
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha ⊢
  omega

private theorem covers_val {a r : U64} {b : Bool} (h : congestion.covers a r = ok b) :
    (b = true ↔ r.val < a.val - 1) := by
  unfold congestion.covers at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv := sub0_val hi
  rw [← ok_inj h, decide_eq_true_iff]
  show r.val < i.val ↔ r.val < a.val - 1
  rw [hiv]
  exact Iff.rfl

private theorem u64_max_val : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_u64_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min 18446744073709551615 (a.val + b.val) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val]

private theorem u64_max_const_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  decide

private theorem largest_window_val {w : U64} (h : congestion.LARGEST_WINDOW = ok w) :
    w.val = maxWindow := by
  unfold congestion.LARGEST_WINDOW at h
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (65535#u64) 14#i32 (UScalar.size .U64)
      (by decide) (by decide) rfl)
  rw [hz] at h
  rw [← ok_inj h, hzv]
  have hsz : UScalar.size .U64 = 18446744073709551616 := by
    rw [UScalar.size_def]; simp [UScalarTy.numBits]
  rw [hsz]
  unfold maxWindow
  decide

private theorem cubic_delta_max_val :
    congestion.CUBIC_DELTA_MAX_MS.val = deltaMaxMs := by
  unfold congestion.CUBIC_DELTA_MAX_MS deltaMaxMs
  rfl

private theorem initial_window_real {mss iw : U64}
    (h : congestion.initial_window mss = ok iw) :
    (iw.val : ℝ) = TcpProtoSpec.Cubic.initialWindowBytes (mss.val : ℝ) := by
  unfold congestion.initial_window at h
  unfold TcpProtoSpec.Cubic.initialWindowBytes TcpProtoSpec.Cubic.initialWindowSegs
  split at h
  · rename_i h1
    have h1' : mss.val > 2190 := h1
    have h1R : (mss.val : ℝ) > 2190 := by exact_mod_cast h1'
    have hmul : iw.val = 2 * mss.val := by rw [mul_ok_val h]; rfl
    rw [ite_eq_left h1R, hmul]
    push_cast
    ring
  · rename_i h1
    have h1' : ¬ (mss.val > 2190) := h1
    have h1R : ¬ ((mss.val : ℝ) > 2190) := fun hr => h1' (by exact_mod_cast hr)
    rw [ite_eq_right h1R]
    split at h
    · rename_i h2
      have h2' : mss.val > 1095 := h2
      have h2R : (mss.val : ℝ) > 1095 := by exact_mod_cast h2'
      have hmul : iw.val = 3 * mss.val := by rw [mul_ok_val h]; rfl
      rw [ite_eq_left h2R, hmul]
      push_cast
      ring
    · rename_i h2
      have h2' : ¬ (mss.val > 1095) := h2
      have h2R : ¬ ((mss.val : ℝ) > 1095) := fun hr => h2' (by exact_mod_cast hr)
      have hmul : iw.val = 4 * mss.val := by rw [mul_ok_val h]; rfl
      rw [ite_eq_right h2R, hmul]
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

private theorem nat_div_real_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmul : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hmulR : ((a / b : Nat) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  exact (le_div_iff₀ hb').mpr hmulR

private theorem nat_div_real_lt (a b : Nat) (hb : 0 < b) :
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

private theorem le_of_cube_le {a b : ℝ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hlt
  have hba : b < a := not_le.mp hlt
  have hdiff : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hne : a - b ≠ 0 := by linarith
  have hsq : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero hne
  have hquad : 0 < a ^ 2 + a * b + b ^ 2 := by
    nlinarith [hsq, sq_nonneg (a + b)]
  nlinarith

private theorem lt_of_cube_lt {a b : ℝ} (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hge
  have hba : b ≤ a := not_lt.mp hge
  have hdiff : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hquad : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  nlinarith

private theorem floor_max_nat_bounds {x : ℝ} {q m : Nat}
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

private theorem floor_min_nat_bounds {x : ℝ} {q m : Nat}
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

private theorem clamp_upper_lt {a u u' x x' : ℝ}
    (hu : u < u' + 1) (hx : x < x' + 1) :
    max a (min u x) < max a (min u' x') + 1 := by
  have h1 : min u x < min u' x' + 1 := by
    rcases le_total u' x' with h | h
    · rw [min_eq_left h]; linarith [min_le_left u x]
    · rw [min_eq_right h]; linarith [min_le_right u x]
  rcases le_total a (min u x) with h | h
  · rw [max_eq_right h]; linarith [le_max_right a (min u' x')]
  · rw [max_eq_left h]; linarith [le_max_left a (min u' x')]

private theorem target_ite_eq_max_min {cwnd upper w_next : ℝ} (hcu : cwnd ≤ upper) :
    (if w_next < cwnd then cwnd else if w_next > upper then upper else w_next) =
      max cwnd (min upper w_next) := by
  split_ifs with h1 h2
  · rw [min_eq_right (by linarith), max_eq_left (le_of_lt h1)]
  · rw [min_eq_left (le_of_lt h2), max_eq_right hcu]
  · rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]

private theorem min_targetWindow_eq {cwnd wMax k smss t rtt L : ℝ}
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

/-! ## 1. `icbrt` (exact integer floor cube root) -/

private theorem icbrt_loop_spec (n : U64) :
    ∀ (k : Nat) (lo hi : U64),
      hi.val - lo.val ≤ k →
      lo.val < hi.val →
      hi.val ≤ 2642246 →
      lo.val * lo.val * lo.val ≤ n.val →
      n.val < hi.val * hi.val * hi.val →
      ∃ r, congestion.icbrt_loop n lo hi = ok r ∧ IsCbrtFloor n.val r.val := by
  intro k
  induction k with
  | zero =>
    intro lo hi hk hlt
    omega
  | succ k ih =>
    intro lo hi hk hlt hhi hlo hnhi
    rw [congestion.icbrt_loop]
    have h1v : (1#u64 : U64).val = 1 := rfl
    obtain ⟨i, hi_eq, hiv⟩ := ok_of_add_u64 lo 1#u64 (by rw [h1v]; omega)
    rw [hi_eq, bind_ok]
    have hi_val : i.val = lo.val + 1 := by rw [hiv, h1v]
    by_cases hcond : i < hi
    · simp only [hcond, ↓reduceIte]
      have hlt2 : lo.val + 1 < hi.val := by
        have : i.val < hi.val := hcond
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_sub_u64 hi lo (by omega)
      rw [hi1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := UScalar.div_spec i1 (y := 2#u64) (by decide)
      rw [hi2, bind_ok]
      have hi2_val : i2.val = (hi.val - lo.val) / 2 := by
        rw [hi2v, hi1v]; rfl
      obtain ⟨mid, hmid, hmidv⟩ := ok_of_add_u64 lo i2 (by omega)
      rw [hmid, bind_ok]
      have hmid_lo : lo.val < mid.val := by omega
      have hmid_hi : mid.val < hi.val := by omega
      have hmid_cap : mid.val ≤ 2642245 := by omega
      have hmid2_le : mid.val * mid.val ≤ 2642245 * 2642245 :=
        Nat.mul_le_mul hmid_cap hmid_cap
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_mul_u64 mid mid (by omega)
      rw [hi3, bind_ok]
      have hmid3_le : mid.val * mid.val * mid.val ≤ 2642245 * 2642245 * 2642245 :=
        cube_le_mono hmid_cap
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_mul_u64 i3 mid (by rw [hi3v]; omega)
      rw [hi4, bind_ok]
      have hi4_val : i4.val = mid.val * mid.val * mid.val := by rw [hi4v, hi3v]
      by_cases hle : i4 ≤ n
      · simp only [hle, ↓reduceIte]
        have hmid_le : mid.val * mid.val * mid.val ≤ n.val := by
          have : i4.val ≤ n.val := hle
          omega
        exact ih mid hi (by omega) hmid_hi hhi hmid_le hnhi
      · simp only [hle, ↓reduceIte]
        have hmid_gt : n.val < mid.val * mid.val * mid.val := by
          have : ¬ (i4.val ≤ n.val) := hle
          omega
        exact ih lo mid (by omega) hmid_lo (by omega) hlo hmid_gt
    · simp only [hcond, ↓reduceIte]
      have hge : hi.val ≤ lo.val + 1 := by
        have : ¬ (i.val < hi.val) := hcond
        omega
      have heq : hi.val = lo.val + 1 := by omega
      refine ⟨lo, rfl, hlo, ?_⟩
      rw [← heq]
      exact hnhi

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
  unfold congestion.cubic_k_ms at h
  by_cases hcond : w_max.val ≤ cwnd_epoch.val ∨ mss.val = 0
  · have hb : ((decide (w_max ≤ cwnd_epoch) || decide (mss = 0#u64)) = true) := by
      rcases hcond with hle | hz
      · have : w_max ≤ cwnd_epoch := hle
        simp [this]
      · have : mss = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
        simp [this]
    simp only [hb, ↓reduceIte] at h
    have hk0 : k.val = 0 := by rw [← ok_inj h]; rfl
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
    simp only [hnotle, hnotz, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨arg, harg, h⟩ := bind_ok_inv h
    obtain ⟨capped, hcap, h⟩ := bind_ok_inv h
    have hiv := (sub_ok_val hi).2
    have hi1v := mul_ok_val hi1
    have hargv := (div_ok_val harg).2
    have hc_diff : (UScalar.cast .U128 i).val = w_max.val - cwnd_epoch.val := by
      rw [cast_u64_to_u128_val, hiv]
    have hc_mss : (UScalar.cast .U128 mss).val = mss.val := cast_u64_to_u128_val mss
    have harg_val : arg.val = (2500000000 * (w_max.val - cwnd_epoch.val)) / mss.val := by
      rw [hargv, hi1v, hc_diff, hc_mss]; rfl
    have hcap_val : capped.val = min arg.val (2 ^ 64 - 1) := by
      split at hcap
      · rename_i hgt_max
        rw [← ok_inj hcap, u64_max_const_val]
        have : arg.val > 2 ^ 64 - 1 := by
          have : arg.val > (UScalar.cast .U128 core.num.U64.MAX).val := hgt_max
          rw [cast_u64_to_u128_val, u64_max_const_val] at this
          omega
        omega
      · rename_i hle_max
        rw [← ok_inj hcap]
        have hle' : arg.val ≤ 2 ^ 64 - 1 := by
          have : ¬ (arg.val > (UScalar.cast .U128 core.num.U64.MAX).val) := hle_max
          rw [cast_u64_to_u128_val, u64_max_const_val] at this
          omega
        rw [cast_u128_to_u64_val arg (by omega)]
        omega
    obtain ⟨r, hr, hfloor, -, -⟩ := icbrt_spec capped
    rw [hr] at h
    have hkr : k = r := (ok_inj h).symm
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
    · have hk3_le_arg : k.val * k.val * k.val ≤ arg.val := by
        have := hfloor.1
        omega
      have hk3R : ((k.val : ℝ)) ^ 3 ≤ (arg.val : ℝ) := by
        have : ((k.val * k.val * k.val : Nat) : ℝ) ≤ (arg.val : ℝ) := by
          exact_mod_cast hk3_le_arg
        have hpow : ((k.val * k.val * k.val : Nat) : ℝ) = ((k.val : ℝ)) ^ 3 := by
          push_cast; ring
        linarith
      have harg_le : (arg.val : ℝ) ≤ (1000 * K) ^ 3 := by
        rw [hK3_eq, harg_val]
        exact nat_div_real_le _ _ hmp
      have hle1000 : (k.val : ℝ) ≤ 1000 * K := le_of_cube_le (le_trans hk3R harg_le)
      linarith
    · intro hnosat
      have hcap_eq : capped.val = arg.val := by omega
      have harg_lt : arg.val < (k.val + 1) * (k.val + 1) * (k.val + 1) := by
        rw [← hcap_eq]; exact hfloor.2
      have harg1_le : arg.val + 1 ≤ (k.val + 1) * (k.val + 1) * (k.val + 1) := harg_lt
      have harg1R : (arg.val : ℝ) + 1 ≤ ((k.val : ℝ) + 1) ^ 3 := by
        have : ((arg.val + 1 : Nat) : ℝ) ≤
            (((k.val + 1) * (k.val + 1) * (k.val + 1) : Nat) : ℝ) := by
          exact_mod_cast harg1_le
        have hpow : (((k.val + 1) * (k.val + 1) * (k.val + 1) : Nat) : ℝ) =
            ((k.val : ℝ) + 1) ^ 3 := by
          push_cast; ring
        have hadd : ((arg.val + 1 : Nat) : ℝ) = (arg.val : ℝ) + 1 := by push_cast; ring
        linarith
      have hK3_lt : (1000 * K) ^ 3 < (arg.val : ℝ) + 1 := by
        rw [hK3_eq, harg_val]
        exact nat_div_real_lt _ _ hmp
      have hlt1000 : 1000 * K < (k.val : ℝ) + 1 := lt_of_cube_lt (lt_of_lt_of_le hK3_lt harg1R)
      linarith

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
  unfold congestion.cubic_w at h
  obtain ⟨delta, hdelta, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨d3, hd3, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨bytes_u128, hbu, h⟩ := bind_ok_inv h
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨bytes, hbytes, h⟩ := bind_ok_inv h
  have hdelta_val : delta.val =
      if t_ms.val ≥ k_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val := by
    split at hdelta
    · rename_i hge
      have hge' : t_ms.val ≥ k_ms.val := hge
      rw [ite_eq_left hge']
      exact (sub_ok_val hdelta).2
    · rename_i hlt
      have hlt' : ¬ (t_ms.val ≥ k_ms.val) := hlt
      rw [ite_eq_right hlt']
      exact (sub_ok_val hdelta).2
  have hi_val : i.val = min delta.val deltaMaxMs := by
    rw [min64_val hi, cubic_delta_max_val]
  have hd_val : (UScalar.cast .U128 i).val = i.val := cast_u64_to_u128_val i
  have hi1_val : i1.val = i.val * i.val := by rw [mul_ok_val hi1, hd_val]
  have hd3_val : d3.val = i.val * i.val * i.val := by rw [mul_ok_val hd3, hi1_val, hd_val]
  have hi2_val : i2.val = 4 * (i.val * i.val * i.val) := by
    rw [mul_ok_val hi2, hd3_val]; rfl
  have hi4_val : i4.val = 4 * (i.val * i.val * i.val) * mss.val := by
    rw [mul_ok_val hi4, hi2_val, cast_u64_to_u128_val]
  have hbu_val : bytes_u128.val = (4 * i.val * i.val * i.val * mss.val) / 10000000000 := by
    rw [(div_ok_val hbu).2, hi4_val]
    have hmul : 4 * (i.val * i.val * i.val) = 4 * i.val * i.val * i.val := by
      simp only [Nat.mul_assoc]
    rw [hmul]
    rfl
  have hi5_val : i5.val = maxWindow := largest_window_val hi5
  have hbytes_val : bytes.val = min bytes_u128.val maxWindow := by
    split at hbytes
    · rename_i hgt
      rw [← ok_inj hbytes, hi5_val]
      have : bytes_u128.val > i5.val := by
        have hgt' : bytes_u128.val > (UScalar.cast .U128 i5).val := hgt
        rwa [cast_u64_to_u128_val] at hgt'
      omega
    · rename_i hle
      rw [← ok_inj hbytes]
      have hle' : bytes_u128.val ≤ maxWindow := by
        have : ¬ (bytes_u128.val > (UScalar.cast .U128 i5).val) := hle
        rw [cast_u64_to_u128_val, hi5_val] at this
        omega
      have hmw_lt : maxWindow < 2 ^ 64 := by unfold maxWindow; decide
      rw [cast_u128_to_u64_val bytes_u128 (by omega)]
      omega
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
  have hout_val : out.val =
      if t_ms.val < k_ms.val then w_max.val - bytes.val
      else min (w_max.val + bytes.val) maxWindow := by
    split at h
    · rename_i hlt
      have hlt' : t_ms.val < k_ms.val := hlt
      rw [ite_eq_left hlt', sub0_val h]
    · rename_i hge
      have hge' : ¬ (t_ms.val < k_ms.val) := hge
      rw [ite_eq_right hge', min64_val h, sat_add_u64_val, hi5_val]
      omega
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
    have hbu0 : bytes_u128.val = 0 := by rw [hbu_val, hi0]; simp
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
    have hbu_le : (bytes_u128.val : ℝ) ≤ D := by
      rw [hbu_val, hi_eq]
      exact nat_div_real_le _ _ hD_pos
    have hbu_lt : D < (bytes_u128.val : ℝ) + 1 := by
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
      by_cases hsat : bytes_u128.val ≤ maxWindow
      · have hb_eq : bytes.val = bytes_u128.val := by rw [hbytes_val]; omega
        rw [hb_eq]
        exact sub0_floor_bounds (by linarith) hbu_le
      · have hb_eq : bytes.val = maxWindow := by rw [hbytes_val]; omega
        have hsub0 : w_max.val - bytes.val = 0 := by rw [hb_eq, hmw_def]; omega
        have hgt : maxWindow < bytes_u128.val := Nat.lt_of_not_le hsat
        have hgtR : ((maxWindow : Nat) : ℝ) < (bytes_u128.val : ℝ) := Nat.cast_lt.mpr hgt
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
      by_cases hsat : bytes_u128.val ≤ maxWindow
      · have hb_eq : bytes.val = bytes_u128.val := by rw [hbytes_val]; omega
        rw [hb_eq]
        have hsum_lo : (w_max.val : ℝ) + D - 1 < ((w_max.val + bytes_u128.val : Nat) : ℝ) := by
          push_cast; linarith
        have hsum_hi : ((w_max.val + bytes_u128.val : Nat) : ℝ) ≤ (w_max.val : ℝ) + D := by
          push_cast; linarith
        have hbounds := floor_min_nat_bounds (m := maxWindow) hsum_lo hsum_hi
        rwa [hL_cast] at hbounds
      · have hb_eq : bytes.val = maxWindow := by rw [hbytes_val]; omega
        have hmin_eq : min (w_max.val + bytes.val) maxWindow = maxWindow := by
          rw [hb_eq]; exact Nat.min_eq_right (Nat.le_add_left maxWindow w_max.val)
        have hgt : maxWindow < bytes_u128.val := Nat.lt_of_not_le hsat
        have hgtR : ((maxWindow : Nat) : ℝ) < (bytes_u128.val : ℝ) := Nat.cast_lt.mpr hgt
        have hwR_nn : 0 ≤ (w_max.val : ℝ) := Nat.cast_nonneg _
        have hW_gt : (65535 * 2 ^ 14 : ℝ) ≤ (w_max.val : ℝ) + D := by linarith
        rw [hmin_eq, hL_cast, min_eq_right hW_gt]
        constructor <;> linarith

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
  unfold congestion.cubic_target at h
  simp only [lift, bind_ok] at h
  obtain ⟨w_next, hw, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨upper, hupper, h⟩ := bind_ok_inv h
  have ht_val : (core.num.U64.saturating_add t_ms rtt_ms).val = t_ms.val + rtt_ms.val := by
    rw [sat_add_u64_val]; omega
  have hi1_val : i1.val = cwnd.val / 2 := by
    rw [(div_ok_val hi1).2]; rfl
  have hi3_val : i3.val = maxWindow := largest_window_val hi3
  have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
  have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
  have hupper_val : upper.val = min (cwnd.val + cwnd.val / 2) maxWindow := by
    rw [min64_val hupper, sat_add_u64_val, hi1_val, hi3_val]
    omega
  have hcwnd_le_upper : cwnd.val ≤ upper.val := by rw [hupper_val, hmw_def]; omega
  have htarget_val : target.val =
      if w_next.val < cwnd.val then cwnd.val
      else if w_next.val > upper.val then upper.val
      else w_next.val := by
    split at h
    · rename_i hlt
      have hlt' : w_next.val < cwnd.val := hlt
      rw [← ok_inj h, ite_eq_left hlt']
    · rename_i hge
      have hge' : ¬ (w_next.val < cwnd.val) := hge
      rw [ite_eq_right hge']
      split at h
      · rename_i hgt
        have hgt' : w_next.val > upper.val := hgt
        rw [← ok_inj h, ite_eq_left hgt']
      · rename_i hle
        have hle' : ¬ (w_next.val > upper.val) := hle
        rw [← ok_inj h, ite_eq_right hle']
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

/-! ## 5. `cubic_w_max_update` (RFC 9438 §4.7) -/

/-- A target above the current window is bounded by the largest window,
even when the current window itself exceeds that bound. -/
theorem cubic_target_increase_le_largest_window (cwnd w_max k_ms mss t_ms rtt_ms target : U64)
    (h : congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok target)
    (hgrow : cwnd.val < target.val) : target.val ≤ 65535 * 2 ^ 14 := by
  unfold congestion.cubic_target at h
  simp only [lift, bind_ok] at h
  obtain ⟨w_next, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨cap, hcap, h⟩ := bind_ok_inv h
  obtain ⟨upper, hupper, h⟩ := bind_ok_inv h
  have hup : upper.val ≤ 65535 * 2 ^ 14 := by
    rw [min64_val hupper, largest_window_val hcap]
    exact Nat.min_le_right _ _
  split at h
  · rw [← ok_inj h] at hgrow
    exact False.elim (Nat.lt_irrefl _ hgrow)
  · split at h
    · rw [← ok_inj h]
      exact hup
    · rename_i hle
      rw [← ok_inj h]
      have hn : ¬ upper.val < w_next.val := hle
      exact (Nat.le_of_not_gt hn).trans hup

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
  unfold congestion.cubic_w_max_update at h
  unfold TcpProtoSpec.Cubic.FastConvergenceOk TcpProtoSpec.Cubic.fastConvergenceWMax
  rw [TcpProtoSpec.Cubic.fastConvFactor_eq]
  by_cases hcond : fc = true ∧ cwnd.val < w_max.val
  · have hlt : cwnd < w_max := hcond.2
    simp only [hcond.1, hlt, decide_true, Bool.and_self, ↓reduceIte] at h
    have hcondR : fc = true ∧ (cwnd.val : ℝ) < (w_max.val : ℝ) :=
      ⟨hcond.1, Nat.cast_lt.mpr hcond.2⟩
    rw [ite_eq_left hcondR]
    simp only [lift, bind_ok] at h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    have hi1v : i1.val = cwnd.val * 17 := by
      rw [mul_ok_val hi1, cast_u64_to_u128_val]; rfl
    have hi2v : i2.val = (cwnd.val * 17) / 20 := by
      rw [(div_ok_val hi2).2, hi1v]; rfl
    have hcwnd_lt : cwnd.val < 2 ^ 64 := u64_val_lt cwnd
    rw [cast_u128_to_u64_val i2 (by omega), hi2v]
    have hmul : (cwnd.val : ℝ) * ((17 : ℝ) / 20) = ((cwnd.val * 17 : Nat) : ℝ) / 20 := by
      push_cast; ring
    rw [hmul]
    exact ⟨by linarith [nat_div_real_lt (cwnd.val * 17) 20 (by decide)],
      nat_div_real_le (cwnd.val * 17) 20 (by decide),
      fun hnot => absurd hcond hnot⟩
  · have hb : (fc && decide (cwnd < w_max)) = false := by
      cases fc
      · rfl
      · simp only [Bool.true_and, decide_eq_false_iff_not]
        intro hlt
        exact hcond ⟨rfl, hlt⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    have hcondR : ¬ (fc = true ∧ (cwnd.val : ℝ) < (w_max.val : ℝ)) := by
      rintro ⟨hfc, hltR⟩
      exact hcond ⟨hfc, Nat.cast_lt.mp hltR⟩
    rw [ite_eq_right hcondR, ← ok_inj h]
    exact ⟨by linarith, le_refl _, fun _ => rfl⟩

/-! ## 6. `cubic_ssthresh` (RFC 9438 §4.6 Fig. 5) -/

/-- RFC 9438 §4.6 Figure 5: `congestion.cubic_ssthresh` refines exact real
`TcpProtoSpec.Cubic.cubicSsthresh` within `1` byte and enforces the `2 * SMSS` floor. -/
theorem cubic_ssthresh_rfc (flight mss out : U64)
    (h : congestion.cubic_ssthresh flight mss = ok out) :
    TcpProtoSpec.Cubic.cubicSsthresh flight.val mss.val - 1 < (out.val : ℝ) ∧
    (out.val : ℝ) ≤ TcpProtoSpec.Cubic.cubicSsthresh flight.val mss.val ∧
    2 * mss.val ≤ out.val := by
  unfold congestion.cubic_ssthresh at h
  unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaCubic
  simp only [lift, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  have hi1v : i1.val = flight.val * 7 := by
    rw [mul_ok_val hi1, cast_u64_to_u128_val]; rfl
  have hi2v : i2.val = (flight.val * 7) / 10 := by
    rw [(div_ok_val hi2).2, hi1v]; rfl
  have hfl_lt : flight.val < 2 ^ 64 := u64_val_lt flight
  have hscaled : (UScalar.cast .U64 i2).val = (flight.val * 7) / 10 := by
    rw [cast_u128_to_u64_val i2 (by omega), hi2v]
  have hi3v : i3.val = 2 * mss.val := by
    rw [mul_ok_val hi3]; rfl
  have hout : out.val = max ((flight.val * 7) / 10) (2 * mss.val) := by
    rw [max64_val h, hscaled, hi3v]
  have hmul : (flight.val : ℝ) * ((7 : ℝ) / 10) = ((flight.val * 7 : Nat) : ℝ) / 10 := by
    push_cast; ring
  have h2m : (2 : ℝ) * (mss.val : ℝ) = ((2 * mss.val : Nat) : ℝ) := by push_cast; ring
  rw [hout, hmul, h2m]
  have hb := floor_max_nat_bounds (m := 2 * mss.val)
    (by linarith [nat_div_real_lt (flight.val * 7) 10 (by decide)])
    (nat_div_real_le (flight.val * 7) 10 (by decide))
  exact ⟨hb.1, hb.2, Nat.le_max_right _ _⟩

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
    rw [max64_val hi4, hraw]
  have hi5v : i5.val = 2 * c.mss.val := by rw [mul_ok_val hi5]; rfl
  have hi6v : i6.val = max ((flight.val * 7) / 10) (2 * c.mss.val) := by
    rw [max64_val hi6, hraw, hi5v]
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
  unfold congestion.cubic_idle_restart at h
  unfold TcpProtoSpec.Cubic.IdleRestartOk
  split at h
  · rename_i hgt
    have hgt' : idle.val > rto.val := hgt
    have hgtR : (idle.val : ℝ) / 1000 > (rto.val : ℝ) / 1000 := by
      have : (rto.val : ℝ) < (idle.val : ℝ) := Nat.cast_lt.mpr hgt'
      linarith
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    have hiwR := initial_window_real hi
    have hminR : (i1.val : ℝ) =
        min (c.cwnd.val : ℝ) (TcpProtoSpec.Cubic.initialWindowBytes c.mss.val) := by
      rw [min64_val hi1, Nat.cast_min, hiwR, min_comm]
    refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩, fun hle => by omega⟩
    rw [ite_eq_left hgtR]
    exact ⟨hminR, fun _ => Or.inl rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rename_i hng
    have hle' : idle.val ≤ rto.val := by
      have : ¬ (idle.val > rto.val) := hng
      omega
    have hnotgtR : ¬ ((idle.val : ℝ) / 1000 > (rto.val : ℝ) / 1000) := by
      have : (idle.val : ℝ) ≤ (rto.val : ℝ) := Nat.cast_le.mpr hle'
      linarith
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    refine ⟨?_, fun hgt => by omega, fun _ => ⟨rfl, rfl⟩⟩
    rw [ite_eq_right hnotgtR]
    exact ⟨rfl, rfl, rfl⟩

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
  unfold congestion.cubic_update_est at h
  by_cases hcz : cwnd.val = 0
  · have hcz' : cwnd = 0#u64 := UScalar.eq_of_val_eq (by simpa using hcz)
    simp only [hcz', ↓reduceIte] at h
    exact ⟨fun _ => (ok_inj h).symm, fun hpos => by omega⟩
  · have hcnz' : cwnd ≠ 0#u64 := fun hz => hcz (by rw [hz]; rfl)
    simp only [hcnz', ↓reduceIte] at h
    obtain ⟨alpha_num, halpha, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨den, hden, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    obtain ⟨num, hnum, h⟩ := bind_ok_inv h
    obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
    obtain ⟨i8, hi8, h⟩ := bind_ok_inv h
    obtain ⟨i9, hi9, h⟩ := bind_ok_inv h
    obtain ⟨i10, hi10, h⟩ := bind_ok_inv h
    have hcb_eq : cb' = { cb with w_est := i9, est_rem := UScalar.cast .U64 i10 } :=
      (ok_inj h).symm
    subst hcb_eq
    have halpha_val : alpha_num.val =
        if cb.w_est.val ≥ cb.cwnd_prior.val then 17 else 9 := by
      split at halpha
      · rename_i hlt
        rw [← ok_inj halpha]
        have : ¬ (cb.w_est.val ≥ cb.cwnd_prior.val) := by
          have : cb.w_est.val < cb.cwnd_prior.val := hlt; omega
        rw [ite_eq_right this]; rfl
      · rename_i hge
        rw [← ok_inj halpha]
        have : cb.w_est.val ≥ cb.cwnd_prior.val := by
          have : ¬ (cb.w_est.val < cb.cwnd_prior.val) := hge; omega
        rw [ite_eq_left this]; rfl
    have hden_val : den.val = 17 * cwnd.val := by
      rw [mul_ok_val hden, cast_u64_to_u128_val]; rfl
    have hi3_val : i3.val = alpha_num.val * acked.val := by
      rw [mul_ok_val hi3, cast_u64_to_u128_val]
    have hi5_val : i5.val = alpha_num.val * acked.val * mss.val := by
      rw [mul_ok_val hi5, hi3_val, cast_u64_to_u128_val]
    have hnum_val : num.val = alpha_num.val * acked.val * mss.val + cb.est_rem.val := by
      rw [add_ok_val hnum, cast_u64_to_u128_val, hi5_val, Nat.add_comm]
    have hi6_val : i6.val = num.val / den.val := (div_ok_val hi6).2
    have hi10_val : i10.val = num.val % den.val := (rem_ok_val hi10).2
    have hmw_val : maxWindow = 1073725440 := by unfold maxWindow; decide
    have halpha_le : alpha_num.val ≤ 17 := by rw [halpha_val]; split <;> omega
    have hprod_le : acked.val * mss.val ≤ 1073725440 * 1073725440 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnum_le : num.val ≤ 17 * (1073725440 * 1073725440) + 18446744073709551615 := by
      have hrem_le : cb.est_rem.val < 2 ^ 64 := u64_val_lt cb.est_rem
      have h1 : alpha_num.val * acked.val * mss.val = alpha_num.val * (acked.val * mss.val) :=
        Nat.mul_assoc _ _ _
      have h2 : alpha_num.val * (acked.val * mss.val) ≤ 17 * (1073725440 * 1073725440) :=
        Nat.mul_le_mul halpha_le hprod_le
      omega
    have hden_ge : 17 ≤ den.val := by omega
    have hi6_lt : i6.val < 2 ^ 64 := by
      have h1 : num.val / den.val ≤ num.val / 17 := Nat.div_le_div_left hden_ge (by decide)
      have h2 : num.val / 17 ≤ (17 * (1073725440 * 1073725440) + 18446744073709551615) / 17 :=
        Nat.div_le_div_right hnum_le
      omega
    have hi10_lt : i10.val < 2 ^ 64 := by
      have h1 : num.val % den.val < den.val := Nat.mod_lt _ (by omega)
      omega
    have hinc_val : (UScalar.cast .U64 i6).val = num.val / den.val := by
      rw [cast_u128_to_u64_val i6 hi6_lt, hi6_val]
    have hrem_val : (UScalar.cast .U64 i10).val = num.val % den.val := by
      rw [cast_u128_to_u64_val i10 hi10_lt, hi10_val]
    have hi8_val : i8.val = maxWindow := largest_window_val hi8
    have hmw_le : maxWindow ≤ 18446744073709551615 := by rw [hmw_val]; decide
    have hi9_val : i9.val = min (cb.w_est.val + num.val / den.val) maxWindow := by
      rw [min64_val hi9, sat_add_u64_val, hinc_val, hi8_val]
      omega
    refine ⟨fun hz => absurd hz hcz, fun hpos => ?_⟩
    dsimp only
    have hden_pos : 0 < den.val := by omega
    have hcwndR_pos : (0 : ℝ) < (cwnd.val : ℝ) := Nat.cast_pos.mpr hpos
    have hcwndR_ne : (cwnd.val : ℝ) ≠ 0 := ne_of_gt hcwndR_pos
    have halphaR : ((alpha_num.val : ℝ) / 17) =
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
        (cb.w_est.val : ℝ) + (num.val : ℝ) / (den.val : ℝ) := by
      unfold TcpProtoSpec.Cubic.wEstStep
      rw [← halphaR, hnum_val, hden_val]
      push_cast
      field_simp [hcwndR_ne]
      ring
    have hL_cast : ((maxWindow : Nat) : ℝ) = (65535 * 2 ^ 14 : ℝ) := by
      unfold maxWindow; norm_num
    have hsum_lo :
        (cb.w_est.val : ℝ) + (num.val : ℝ) / (den.val : ℝ) - 1 <
          ((cb.w_est.val + num.val / den.val : Nat) : ℝ) := by
      push_cast
      linarith [nat_div_real_lt num.val den.val hden_pos]
    have hsum_hi :
        ((cb.w_est.val + num.val / den.val : Nat) : ℝ) ≤
          (cb.w_est.val : ℝ) + (num.val : ℝ) / (den.val : ℝ) := by
      push_cast
      linarith [nat_div_real_le num.val den.val hden_pos]
    have hmin_bounds := floor_min_nat_bounds (m := maxWindow) hsum_lo hsum_hi
    rw [hL_cast] at hmin_bounds
    have hrem_lt : (UScalar.cast .U64 i10).val < 17 * cwnd.val := by
      rw [hrem_val, ← hden_val]
      exact Nat.mod_lt _ hden_pos
    have hcons :
        TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val +
            (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) ≤ (65535 * 2 ^ 14 : ℝ) →
        (i9.val : ℝ) + ((UScalar.cast .U64 i10).val : ℝ) / (17 * (cwnd.val : ℝ)) =
          TcpProtoSpec.Cubic.wEstStep cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val +
            (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) := by
      intro hnosat
      rw [hexact_eq] at hnosat ⊢
      have hle_mwR : ((cb.w_est.val + num.val / den.val : Nat) : ℝ) ≤ ((maxWindow : Nat) : ℝ) := by
        rw [hL_cast]; exact le_trans hsum_hi hnosat
      have hle_mw : cb.w_est.val + num.val / den.val ≤ maxWindow := Nat.cast_le.mp hle_mwR
      have hi9_eq : i9.val = cb.w_est.val + num.val / den.val := by rw [hi9_val]; omega
      rw [hi9_eq, hrem_val]
      have h17c : (17 : ℝ) * (cwnd.val : ℝ) = (den.val : ℝ) := by rw [hden_val]; push_cast; ring
      rw [h17c]
      push_cast
      linarith [nat_div_add_mod_real num.val den.val hden_pos]
    refine ⟨hrem_lt, ?_, ?_, hcons, ?_⟩
    · rw [hi9_val, hexact_eq]; exact hmin_bounds.1
    · rw [hi9_val, hexact_eq]; exact hmin_bounds.2
    · intro hrem0 hle
      have h0 : (cb.est_rem.val : ℝ) / (17 * (cwnd.val : ℝ)) = 0 := by rw [hrem0]; simp
      have hcons0 := hcons (by linarith)
      rw [h0, add_zero] at hcons0
      exact ⟨hcwndR_pos, hcons0⟩

/-! ## 13. `cubic_new_ack` (RFC 9438 §§4.2–4.5, 4.10, 5.8) -/

private theorem cubic_update_est_fields (cb cb_out : congestion.Cubic) (cwnd mss acked : U64)
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb_out) :
    cb_out.w_max = cb.w_max ∧ cb_out.cwnd_epoch = cb.cwnd_epoch ∧ cb_out.k_ms = cb.k_ms ∧
    cb_out.t_epoch = cb.t_epoch ∧ cb_out.epoch_active = cb.epoch_active ∧
    cb_out.cwnd_cnt = cb.cwnd_cnt := by
  unfold congestion.cubic_update_est at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cubic_ca_delta_pos_step (c c' : congestion.Congestion) (cb_out cb' : congestion.Cubic)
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
    rw [min64_val hinc, cast_u128_to_u64_val i11 hi11_lt, hi11v]
  have hi15v : i15.val = min (c.cwnd.val + inc.val) maxWindow := by
    rw [min64_val hi15, sat_add_u64_val, largest_window_val hi14]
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

private theorem cubic_new_ack_nonfast (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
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
      cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val ≤ c.ssthresh.val →
      c'.cwnd.val = min (c.cwnd.val + min acked.val c.mss.val) (65535 * 2 ^ 14) ∧
      (c.cwnd.val + min acked.val c.mss.val ≤ 65535 * 2 ^ 14 →
        TcpProtoSpec.Cubic.SlowStartOk c.cwnd.val c.ssthresh.val c.mss.val acked.val c'.cwnd.val) ∧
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
    have haz : acked.val = 0 := by rw [hack0]; rfl
    refine ⟨rfl, rfl, fun hf => absurd hf hnf,
      fun _ hpos => by omega, fun _ hpos => by omega, fun _ hpos => by omega⟩
  · simp only [hack0, ↓reduceIte] at h
    by_cases happ : app_limited = true
    · simp only [happ, ↓reduceIte] at h
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
      subst hc'; subst hcb'
      refine ⟨rfl, rfl, fun hf => absurd hf hnf,
        fun _ _ _ => ⟨rfl, ⟨rfl, fun _ => Or.inl rfl⟩, rfl⟩,
        fun _ _ hfa => by rw [happ] at hfa; exact absurd hfa (by decide),
        fun _ _ hfa => by rw [happ] at hfa; exact absurd hfa (by decide)⟩
    · have happf : app_limited = false := by cases app_limited <;> simp_all
      simp only [happf, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hss : c.cwnd ≤ c.ssthresh
      · simp only [hss, ↓reduceIte] at h
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
        obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
        obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
        subst hc'; subst hcb'
        have hmw_def : maxWindow = 65535 * 2 ^ 14 := rfl
        have hmw_le : maxWindow ≤ 18446744073709551615 := by unfold maxWindow; decide
        have hi3_val : i3.val =
            min (c.cwnd.val + min acked.val c.mss.val) (65535 * 2 ^ 14) := by
          rw [min64_val hi3, sat_add_u64_val, min64_val hi, largest_window_val hi2, hmw_def]
          omega
        have hle : c.cwnd.val ≤ c.ssthresh.val := hss
        refine ⟨rfl, rfl, fun hf => absurd hf hnf,
          fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
          fun _ _ _ _ => ⟨hi3_val, fun hnosat => ?_, rfl⟩,
          fun _ _ _ hgt => by omega⟩
        unfold TcpProtoSpec.Cubic.SlowStartOk
        intro _
        have heq : i3.val = c.cwnd.val + min acked.val c.mss.val := by rw [hi3_val]; omega
        rw [heq, Nat.cast_add, Nat.cast_min]
      · simp only [hss, ↓reduceIte] at h
        have hgt_ss : c.cwnd.val > c.ssthresh.val := by
          have : ¬ (c.cwnd.val ≤ c.ssthresh.val) := hss; omega
        have hcwnd_pos : 0 < c.cwnd.val := by omega
        obtain ⟨⟨i, i1, i2, i3, i4, b1, i5, i6⟩, hinit, h⟩ := bind_ok_inv h
        obtain ⟨t_ms, ht_ms, h⟩ := bind_ok_inv h
        obtain ⟨cb_out, hcb_out, h⟩ := bind_ok_inv h
        obtain ⟨w_now, hw_now, h⟩ := bind_ok_inv h
        have hinit_props :
            b1 = true ∧
            i2.val = (if cb.epoch_active then cb.w_est.val else c.cwnd.val) ∧
            i5.val = (if cb.epoch_active then cb.cwnd_cnt.val else 0) ∧
            i6.val = (if cb.epoch_active then cb.est_rem.val else 0) ∧
            (cb.epoch_active = false →
              i4 = now ∧ i1 = c.cwnd ∧
              (cb.w_max.val ≤ c.cwnd.val → i = c.cwnd ∧ i3.val = 0) ∧
              (c.cwnd.val < cb.w_max.val →
                i = cb.w_max ∧
                (0 < c.mss.val →
                  (i3.val : ℝ) / 1000 ≤ TcpProtoSpec.Cubic.cubicK i.val i1.val c.mss.val ∧
                  ((2500000000 * (i.val - i1.val)) / c.mss.val ≤ 2 ^ 64 - 1 →
                    TcpProtoSpec.Cubic.cubicK i.val i1.val c.mss.val <
                      (i3.val : ℝ) / 1000 + 1 / 1000)))) := by
          cases hact : cb.epoch_active
          · simp only [hact, Bool.false_eq_true, ↓reduceIte] at hinit
            obtain ⟨⟨i7, i8⟩, h78, hinit⟩ := bind_ok_inv hinit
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
            refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_, ?_⟩⟩
            · intro hle_w
              have hle_u : cb.w_max ≤ c.cwnd := hle_w
              simp only [hle_u, ↓reduceIte] at h78
              obtain ⟨e7', e8'⟩ := Prod.mk.inj (ok_inj h78)
              subst e7'; subst e8'
              exact ⟨rfl, rfl⟩
            · intro hlt_w
              have hnotle_u : ¬ (cb.w_max ≤ c.cwnd) := by
                intro hle; have : cb.w_max.val ≤ c.cwnd.val := hle; omega
              simp only [hnotle_u, ↓reduceIte] at h78
              obtain ⟨i9, hi9, h78⟩ := bind_ok_inv h78
              obtain ⟨e7', e8'⟩ := Prod.mk.inj (ok_inj h78)
              subst e7'; subst e8'
              refine ⟨rfl, fun hmp => ?_⟩
              exact (cubic_k_ms_rfc cb.w_max c.cwnd c.mss i9 hi9).2.2 hlt_w hmp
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
            exact ⟨rfl, rfl, rfl, rfl, fun hf => by cases hf⟩
        obtain ⟨hb1, hi2_eq, hi5_eq, hi6_eq, hinit_false⟩ := hinit_props
        obtain ⟨hcb_wm, hcb_ce, hcb_k, hcb_te, hcb_act, hcb_cnt⟩ :=
          cubic_update_est_fields _ cb_out c.cwnd c.mss acked hcb_out
        have hwest := (cubic_update_est_rfc
          { cb with w_max := i, cwnd_epoch := i1, w_est := i2, k_ms := i3,
                    t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 }
          cb_out c.cwnd c.mss acked hcb_out hcwnd hmss hacked).2 hcwnd_pos
        dsimp only at hwest
        rw [hi2_eq, hi6_eq] at hwest
        obtain ⟨hrem_lt, hwest_lo, hwest_hi, hwest_cons, -⟩ := hwest
        have ht_ms_eq : t_ms = core.num.U64.saturating_sub now cb_out.t_epoch := by
          rw [hcb_te]; exact sub0_eq ht_ms
        have ht_ms_val : t_ms.val = now.val - cb_out.t_epoch.val := by
          rw [hcb_te]; exact sub0_val ht_ms
        have hw_now' : congestion.cubic_w cb_out.w_max cb_out.k_ms c.mss
            (core.num.U64.saturating_sub now cb_out.t_epoch) = ok w_now := by
          rwa [← ht_ms_eq]
        by_cases hreno : w_now < cb_out.w_est
        · simp only [hreno, ↓reduceIte] at h
          obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
          obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
          subst hc'; subst hcb'
          have hreno' : w_now.val < cb_out.w_est.val := hreno
          have hi7R : (i7.val : ℝ) = max (c.cwnd.val : ℝ) (cb_out.w_est.val : ℝ) := by
            rw [max64_val hi7, Nat.cast_max]
          refine ⟨rfl, rfl, fun hf => absurd hf hnf,
            fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
            fun _ _ _ hle => by omega,
            fun _ _ _ _ => ?_⟩
          dsimp only
          refine ⟨by rw [hcb_act, hb1], ?_, hrem_lt, hwest_lo, hwest_hi, hwest_cons,
            w_now, hw_now', ?_, fun hnot => absurd hreno' hnot⟩
          · intro hactf
            obtain ⟨ht1, hce1, hle_case, hlt_case⟩ := hinit_false hactf
            rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
            exact ⟨ht1, hce1, hle_case, hlt_case⟩
          · intro _
            refine ⟨hi7R, by rw [hcb_cnt, hi5_eq], fun hltR => ?_⟩
            exact ⟨Nat.cast_pos.mpr hcwnd_pos, hltR, hi7R⟩
        · simp only [hreno, ↓reduceIte] at h
          have hnot_reno : ¬ (w_now.val < cb_out.w_est.val) := hreno
          obtain ⟨target, htarget, h⟩ := bind_ok_inv h
          obtain ⟨delta, hdelta, h⟩ := bind_ok_inv h
          have ht_add : t_ms.val + rtt_ms.val ≤ 2 ^ 64 - 1 := by omega
          obtain ⟨ht_loR, ht_hi32, -, ht_err⟩ :=
            cubic_target_rfc c.cwnd cb_out.w_max cb_out.k_ms c.mss t_ms rtt_ms target htarget hcwnd ht_add
          have htarget' : congestion.cubic_target c.cwnd cb_out.w_max cb_out.k_ms c.mss
              (core.num.U64.saturating_sub now cb_out.t_epoch) rtt_ms = ok target := by
            rwa [← ht_ms_eq]
          have hdelta_val : delta.val = target.val - c.cwnd.val := sub0_val hdelta
          have hcwnd_le_target : c.cwnd.val ≤ target.val := Nat.cast_le.mp ht_loR
          have hcwnd_pos' : c.cwnd > 0#u64 := hcwnd_pos
          by_cases hdpos : delta > 0#u64
          · simp only [hdpos, hcwnd_pos', decide_true, Bool.and_self, ↓reduceIte, lift, bind_ok] at h
            obtain ⟨hrec, hdup, hfwm, hfce, hfwe, hfk, hfte, hfact, hfrem, hcons, hge_c, hle_m⟩ :=
              cubic_ca_delta_pos_step c c' cb_out cb' target delta h
                hcwnd hmss hcwnd_pos hcwnd_le_target ht_hi32 hdelta_val hdpos
            refine ⟨hrec, hdup, fun hf => absurd hf hnf,
              fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
              fun _ _ _ hle => by omega,
              fun _ _ _ _ => ?_⟩
            dsimp only
            rw [hfwm, hfce, hfwe, hfk, hfte, hfact, hfrem]
            refine ⟨by rw [hcb_act, hb1], ?_, hrem_lt, hwest_lo, hwest_hi, hwest_cons,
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
          · have hd0 : delta.val = 0 := by
              have : ¬ (delta.val > 0) := hdpos; omega
            simp only [hdpos, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
            subst hc'; subst hcb'
            have ht_eq_c : target.val = c.cwnd.val := by omega
            refine ⟨rfl, rfl, fun hf => absurd hf hnf,
              fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
              fun _ _ _ hle => by omega,
              fun _ _ _ _ => ?_⟩
            dsimp only
            refine ⟨by rw [hcb_act, hb1], ?_, hrem_lt, hwest_lo, hwest_hi, hwest_cons,
              w_now, hw_now', fun hlt => absurd hlt hnot_reno, fun _ => ?_⟩
            · intro hactf
              obtain ⟨ht1, hce1, hle_case, hlt_case⟩ := hinit_false hactf
              rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
              exact ⟨ht1, hce1, hle_case, hlt_case⟩
            · refine ⟨target, htarget', ht_loR, ht_hi32, ?_, ?_, le_refl _, by omega⟩
              · intro hwm hd1 hd2
                have hte := ht_err hwm (by omega) (by omega)
                dsimp only at hte
                rwa [ht_ms_val] at hte
              · intro hcnt_lt _
                refine ⟨?_, by rw [hcb_cnt, hi5_eq]; exact hcnt_lt⟩
                unfold TcpProtoSpec.Cubic.caIncrement
                rw [ht_eq_c, hcb_cnt, hi5_eq]
                ring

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
      rw [max64_val hw]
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
        rw [min64_val windowRun, largest_window_val capRun, sat_add_u64_val]
        have capFits : (65535 * 2 ^ 14 : Nat) ≤ 2 ^ 64 - 1 := by decide
        change c.cwnd.val ≤ min (min (2 ^ 64 - 1) (c.cwnd.val + inc.val)) (65535 * 2 ^ 14)
        omega
      · simp only [grow, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at run
        rw [← (Prod.mk.inj (ok_inj run)).1]
  · simp only [↓reduceIte] at run
    rw [← (Prod.mk.inj (ok_inj run)).1]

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
  unfold congestion.cubic_update_est at h
  have hcz : ¬ cwnd.val = 0 := by omega
  have hcnz' : cwnd ≠ 0#u64 := fun hz => hcz (by rw [hz]; rfl)
  simp only [hcnz', ↓reduceIte] at h
  obtain ⟨alpha_num, halpha, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨den, hden, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨num, hnum, h⟩ := bind_ok_inv h
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  obtain ⟨i8, -, h⟩ := bind_ok_inv h
  obtain ⟨i9, hi9, h⟩ := bind_ok_inv h
  obtain ⟨i10, hi10, h⟩ := bind_ok_inv h
  have hcb_eq : cb' = { cb with w_est := i9, est_rem := UScalar.cast .U64 i10 } :=
    (ok_inj h).symm
  subst hcb_eq
  have halpha_le : alpha_num.val ≤ 17 := by
    split at halpha
    · rw [← ok_inj halpha]
      have e : (9#u128).val = 9 := rfl
      omega
    · rw [← ok_inj halpha]
      have e : (17#u128).val = 17 := rfl
      omega
  have hden_val : den.val = 17 * cwnd.val := by
    rw [mul_ok_val hden, cast_u64_to_u128_val]; rfl
  have hi3_val : i3.val = alpha_num.val * acked.val := by
    rw [mul_ok_val hi3, cast_u64_to_u128_val]
  have hi5_val : i5.val = alpha_num.val * acked.val * mss.val := by
    rw [mul_ok_val hi5, hi3_val, cast_u64_to_u128_val]
  have hnum_val : num.val = alpha_num.val * acked.val * mss.val + cb.est_rem.val := by
    rw [add_ok_val hnum, cast_u64_to_u128_val, hi5_val, Nat.add_comm]
  have hi6_val : i6.val = num.val / den.val := (div_ok_val hi6).2
  have hi10_val : i10.val = num.val % den.val := (rem_ok_val hi10).2
  have hden_pos : 0 < den.val := by omega
  have hinc_le : (UScalar.cast .U64 i6).val ≤ num.val / den.val := by
    rw [UScalar.cast_val_eq, ← hi6_val]; exact Nat.mod_le _ _
  have hrem_le : (UScalar.cast .U64 i10).val ≤ num.val % den.val := by
    rw [UScalar.cast_val_eq, ← hi10_val]; exact Nat.mod_le _ _
  have hi9_le : i9.val ≤ cb.w_est.val + (UScalar.cast .U64 i6).val := by
    rw [min64_val hi9, sat_add_u64_val]; omega
  have hdiv : num.val / den.val ≤ (acked.val * mss.val + cwnd.val - 1) / cwnd.val := by
    rw [hnum_val, hden_val, Nat.add_comm (alpha_num.val * acked.val * mss.val)]
    exact est_inc_le_ceil hpos hrem halpha_le
  have hmod := Nat.mod_lt num.val hden_pos
  refine ⟨?_, ?_⟩
  · show i9.val ≤ _
    omega
  · show (UScalar.cast .U64 i10).val < 17 * cwnd.val
    omega

/-- A target above the current window is at most `cwnd + cwnd / 2`. -/
theorem cubic_target_increase_le_half (cwnd w_max k_ms mss t_ms rtt_ms target : U64)
    (h : congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok target)
    (hgrow : cwnd.val < target.val) : target.val ≤ cwnd.val + cwnd.val / 2 := by
  unfold congestion.cubic_target at h
  simp only [lift, bind_ok] at h
  obtain ⟨w_next, -, h⟩ := bind_ok_inv h
  obtain ⟨half, hhalf, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨upper, hupper, h⟩ := bind_ok_inv h
  have hhv : half.val = cwnd.val / 2 := by
    rw [(div_ok_val hhalf).2]; rfl
  have hup : upper.val ≤ cwnd.val + cwnd.val / 2 := by
    rw [min64_val hupper, sat_add_u64_val, hhv]; omega
  split at h
  · rw [← ok_inj h] at hgrow
    exact False.elim (Nat.lt_irrefl _ hgrow)
  · split at h
    · rw [← ok_inj h]
      exact hup
    · rename_i hle
      rw [← ok_inj h]
      have hn : ¬ upper.val < w_next.val := hle
      omega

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
    have hwv := max64_val hw7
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
        rw [min64_val hinc]
        omega
      have hhalf' : num.val / c.cwnd.val ≤ (c.mss.val + 1) / 2 := by
        rw [hnumv]
        exact ca_inc_le_half hcnt (by omega)
      have hcw64 : c.cwnd.val ≤ 18446744073709551615 := by
        have := u64_val_lt c.cwnd
        omega
      have hmw : maxWindow = 65535 * 2 ^ 14 := rfl
      have hw1 : window.val ≤ c.cwnd.val + inc.val := by
        rw [min64_val windowRun, sat_add_u64_val]
        omega
      have hw2 : c.cwnd.val ≤ window.val := by
        rw [min64_val windowRun, largest_window_val capRun, sat_add_u64_val, hmw]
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
        rw [min64_val hi3, sat_add_u64_val, min64_val hi]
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

/-- RFC 9438 §§4.2–4.5, 4.10, and 5.8: `congestion.cubic_new_ack` refines the
real-arithmetic RFC 9438 specification across all phases:
- fast recovery exit (`cwnd := ssthresh`, `epoch_active := false`);
- application-limited ACKs (`AppLimitedCwndOk` and `AppLimitedOk`, `epoch_active := false`);
- slow start (`SlowStartOk` on the non-saturating range, `epoch_active := false`);
- congestion avoidance: epoch initialization (exact `K = 0` when `W_max ≤ cwnd`,
  1 ms error bound against `cubicK` when `cwnd < W_max`), `W_est` update
  (zero-drift conservation & `< 1` byte bound against `wEstStep`), Reno-friendly
  region (`RenoFriendlyOk`), and concave/convex region (strict `< 1` byte
  `targetWindow` refinement and zero-drift `caIncrement` accumulator). -/
theorem cubic_new_ack_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked ack rtt_ms now : U64) (app_limited : Bool)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb'))
    (hcwnd : c.cwnd.val ≤ 65535 * 2 ^ 14)
    (hmss : c.mss.val ≤ 65535 * 2 ^ 14)
    (hacked : acked.val ≤ 65535 * 2 ^ 14)
    (ht : now.val + rtt_ms.val ≤ 2 ^ 64 - 1) :
    ((c.recovery ≠ congestion.Recovery.Fast ∨ c.recover.val < ack.val) →
      c'.recovery = congestion.Recovery.None) ∧
    c'.duplicate_acks.val = 0 ∧
    (c.recovery = congestion.Recovery.Fast →
      (c.recover.val < ack.val → c'.cwnd = c.ssthresh) ∧ cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = true →
      TcpProtoSpec.Cubic.AppLimitedCwndOk c.cwnd.val c'.cwnd.val ∧
      TcpProtoSpec.Cubic.AppLimitedOk c.cwnd.val ((cb.t_epoch.val : ℝ) / 1000) 0
        cb.epoch_active c'.cwnd.val ((cb'.t_epoch.val : ℝ) / 1000) cb'.epoch_active ∧
      cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val ≤ c.ssthresh.val →
      c'.cwnd.val = min (c.cwnd.val + min acked.val c.mss.val) (65535 * 2 ^ 14) ∧
      (c.cwnd.val + min acked.val c.mss.val ≤ 65535 * 2 ^ 14 →
        TcpProtoSpec.Cubic.SlowStartOk c.cwnd.val c.ssthresh.val c.mss.val acked.val c'.cwnd.val) ∧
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
  by_cases hfast : c.recovery = congestion.Recovery.Fast
  · unfold congestion.cubic_new_ack at h
    simp only [hfast, bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    unfold congestion.recovery_ack at hc2
    split at hc2
    · rename_i hgt
      rw [← ok_inj hc2]
      exact ⟨fun _ => rfl, rfl, fun _ => ⟨fun _ => rfl, rfl⟩,
        fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf⟩
    · rename_i hng
      have hng' : ¬ c.recover.val < ack.val := hng
      obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · -- with SACK (RFC 6675)
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        rw [← ok_inj hc2]
        refine ⟨fun hor => ?_, rfl, fun _ => ⟨fun hl => absurd hl hng', rfl⟩,
          fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf⟩
        rcases hor with hnf | hl
        · exact absurd hfast hnf
        · exact absurd hl hng'
      · -- without SACK (RFC 6582)
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        obtain ⟨_, _, hc2⟩ := bind_ok_inv hc2
        rw [← ok_inj hc2]
        refine ⟨fun hor => ?_, rfl, fun _ => ⟨fun hl => absurd hl hng', rfl⟩,
          fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf, fun hnf => absurd hfast hnf⟩
        rcases hor with hnf | hl
        · exact absurd hfast hnf
        · exact absurd hl hng'
  · obtain ⟨r1, r2, -, r4⟩ := cubic_new_ack_nonfast c c' cb cb' acked ack rtt_ms now app_limited
      h hfast hcwnd hmss hacked ht
    exact ⟨fun _ => r1, r2, fun hf => absurd hf hfast, r4⟩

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
        rw [min64_val hi3, sat_add_u64_val, min64_val hi, largest_window_val hi2, hmw_def]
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
      rw [min64_val hi3, sat_add_u64_val, largest_window_val hi2, hmw_def]; omega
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
          rw [min64_val hi4, sat_add_u64_val, hi1v, largest_window_val hi3', hmw_def]; omega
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
#print axioms cubic_k_ms_rfc
#print axioms cubic_w_rfc
#print axioms cubic_target_rfc
#print axioms cubic_w_max_update_rfc
#print axioms cubic_ssthresh_rfc
#print axioms cubic_on_loss_rfc
#print axioms cubic_on_ece_rfc
#print axioms cubic_timeout_rfc
#print axioms cubic_hystart_exit_rfc
#print axioms cubic_idle_restart_rfc
#print axioms cubic_update_est_rfc
#print axioms cubic_new_ack_rfc
#print axioms cubic_duplicate_ack_rfc

end TcpLayerCubic
