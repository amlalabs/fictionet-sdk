import FictionetLayerTcp
import TcpProtoSpec.Cubic

/-! # RFC 9438 CUBIC congestion control against `rfc/tcp` (`TcpProtoSpec.Cubic`)

Formal verification of the pure-integer fixed-point RFC 9438 CUBIC
implementation in `layers/tcp/src/congestion.rs` directly against
`TcpProtoSpec.Cubic`:

* `icbrt_spec`: exact integer floor cube root (`r^3 ≤ n < (r + 1)^3`) for
  every `U64` input.
* `cubic_k_ms_rfc`: RFC 9438 §4.2 Fig. 2 `K` in milliseconds (`KOk`).
* `cubic_w_rfc`: RFC 9438 §4.2 Fig. 1 `W_cubic(t)` (`WCubicOk`).
* `cubic_target_rfc`: RFC 9438 §4.2 clamped target window (`TargetOk`).
* `cubic_w_max_update_rfc`: RFC 9438 §4.7 fast convergence (`FastConvergenceOk`).
* `cubic_ssthresh_rfc`: RFC 9438 §4.6 Fig. 5 `ssthresh` (`cubicSsthresh`).
* `cubic_on_loss_rfc`: RFC 9438 §§4.6–4.7 loss decrease (`LossDecreaseOk`).
* `cubic_on_ece_rfc`: RFC 9438 §4.6 Fig. 5 ECN-Echo decrease (`EceDecreaseOk`).
* `cubic_timeout_rfc`: RFC 9438 §4.8 timeout (`TimeoutOk`).
* `cubic_hystart_exit_rfc`: RFC 9438 §4.10 HyStart++ exit (`HyStartExitOk`).
* `cubic_idle_restart_rfc`: RFC 9438 §§4.2, 5.8 idle restart (`IdleRestartOk`
  plus epoch reset).
* `cubic_update_est_rfc`: RFC 9438 §4.3 Fig. 4 `W_est` step (`WEstStepOk`).
* `cubic_new_ack_rfc`: RFC 9438 §§4.2–4.5, 4.10, 5.8 new ACK update
  (`AppLimitedOk`, `SlowStartOk`, `KOk`, `WEstStepOk`, `CaStepOk` in
  Reno-friendly region, and byte-level concave/convex increment).
* `cubic_duplicate_ack_rfc`: RFC 9438 §§4.2, 4.6 duplicate ACK handling and
  3rd-dup-ACK fast retransmit / fast recovery with `LossDecreaseOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerCubic

/-! ## State abstraction notation (expands inline; zero local defs in theorem types) -/

local notation "cb⟦" c ", " cb "⟧" =>
  ({ cwnd := (congestion.Congestion.cwnd c).val,
     ssthresh := (congestion.Congestion.ssthresh c).val,
     mss := (congestion.Congestion.mss c).val,
     wMax := (congestion.Cubic.w_max cb).val,
     cwndPrior := (congestion.Cubic.cwnd_prior cb).val,
     cwndEpoch := (congestion.Cubic.cwnd_epoch cb).val,
     wEst := (congestion.Cubic.w_est cb).val,
     kMs := (congestion.Cubic.k_ms cb).val,
     tEpoch := (congestion.Cubic.t_epoch cb).val,
     epochActive := congestion.Cubic.epoch_active cb,
     fastConvergence := congestion.Cubic.fast_convergence cb,
     inTimeout := match congestion.Congestion.recovery c with
       | .Timeout => true
       | _ => false } : TcpProtoSpec.Cubic.State)

/-! ## Private arithmetic and monad helpers -/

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

private theorem sub0_val {a b c : U64} (h : seq.sub0 a b = ok c) :
    c.val = a.val - b.val := by
  unfold seq.sub0 at h
  rw [← ok_inj h]
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have ha := a.hBounds
  simp only [UScalarTy.numBits] at ha ⊢
  omega

private theorem u64_max_val : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_u64_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min 18446744073709551615 (a.val + b.val) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val]

private theorem u64_max_const_val : core.num.U64.MAX.val = 2 ^ 64 - 1 := by
  decide

private theorem largest_window_val {w : U64} (h : congestion.LARGEST_WINDOW = ok w) :
    w.val = TcpProtoSpec.Cubic.maxWindow := by
  unfold congestion.LARGEST_WINDOW at h
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (65535#u64) 14#i32 (UScalar.size .U64)
      (by decide) (by decide) rfl)
  rw [hz] at h
  rw [← ok_inj h, hzv]
  have hsz : UScalar.size .U64 = 18446744073709551616 := by
    rw [UScalar.size_def]; simp [UScalarTy.numBits]
  rw [hsz]
  unfold TcpProtoSpec.Cubic.maxWindow
  decide

private theorem cubic_delta_max_val :
    congestion.CUBIC_DELTA_MAX_MS.val = TcpProtoSpec.Cubic.deltaMaxMs := by
  unfold congestion.CUBIC_DELTA_MAX_MS TcpProtoSpec.Cubic.deltaMaxMs
  rfl

private theorem initial_window_val {mss iw : U64}
    (h : congestion.initial_window mss = ok iw) :
    iw.val = TcpProtoSpec.Cubic.initialWindow mss.val := by
  unfold congestion.initial_window at h
  unfold TcpProtoSpec.Cubic.initialWindow
  split at h
  · rename_i h1
    have h1' : mss.val > 2190 := h1
    simp only [h1', ↓reduceIte]
    exact mul_ok_val h
  · rename_i h1
    have h1' : ¬ (mss.val > 2190) := h1
    simp only [h1', ↓reduceIte]
    split at h
    · rename_i h2
      have h2' : mss.val > 1095 := h2
      simp only [h2', ↓reduceIte]
      exact mul_ok_val h
    · rename_i h2
      have h2' : ¬ (mss.val > 1095) := h2
      simp only [h2', ↓reduceIte]
      exact mul_ok_val h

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

/-! ## 1. `icbrt` (exact integer floor cube root) -/

private theorem icbrt_loop_spec (n : U64) :
    ∀ (k : Nat) (lo hi : U64),
      hi.val - lo.val ≤ k →
      lo.val < hi.val →
      hi.val ≤ 2642246 →
      lo.val * lo.val * lo.val ≤ n.val →
      n.val < hi.val * hi.val * hi.val →
      ∃ r, congestion.icbrt_loop n lo hi = ok r ∧ TcpProtoSpec.Cubic.IsCbrtFloor n.val r.val := by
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
with `r^3 ≤ n < (r + 1)^3`. -/
theorem icbrt_spec (n : U64) :
    ∃ r, congestion.icbrt n = ok r ∧ TcpProtoSpec.Cubic.IsCbrtFloor n.val r.val := by
  unfold congestion.icbrt
  have hn : n.val < 2 ^ 64 := u64_val_lt n
  exact icbrt_loop_spec n 2642246 0#u64 2642246#u64
    (by decide) (by decide) (by decide)
    (by change 0 * 0 * 0 ≤ n.val; omega)
    (by
      have h2642246 : (2642246#u64 : U64).val = 2642246 := rfl
      rw [h2642246]
      omega)

/-! ## 2. `cubic_k_ms` (RFC 9438 §4.2 Fig. 2) -/

/-- RFC 9438 §4.2 Figure 2: `congestion.cubic_k_ms` satisfies `TcpProtoSpec.Cubic.KOk`. -/
theorem cubic_k_ms_rfc (w_max cwnd_epoch mss k : U64)
    (h : congestion.cubic_k_ms w_max cwnd_epoch mss = ok k) :
    TcpProtoSpec.Cubic.KOk w_max.val cwnd_epoch.val mss.val k.val := by
  unfold congestion.cubic_k_ms at h
  unfold TcpProtoSpec.Cubic.KOk
  by_cases hcond : w_max.val ≤ cwnd_epoch.val ∨ mss.val = 0
  · have hb : ((decide (w_max ≤ cwnd_epoch) || decide (mss = 0#u64)) = true) := by
      rcases hcond with hle | hz
      · have : w_max ≤ cwnd_epoch := hle
        simp [this]
      · have : mss = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz)
        simp [this]
    simp only [hb, ↓reduceIte] at h
    simp only [hcond, ↓reduceIte]
    rw [← ok_inj h]
    rfl
  · have hmss : mss.val ≠ 0 := by omega
    have hnotle : ¬ (w_max ≤ cwnd_epoch) := by
      intro hle; exact hcond (Or.inl hle)
    have hnotz : mss ≠ 0#u64 := by
      intro hz; exact hmss (by rw [hz]; rfl)
    simp only [hnotle, hnotz, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
    simp only [hcond, ↓reduceIte]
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
    have hc_max : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
      rw [cast_u64_to_u128_val, u64_max_const_val]
    have hcap_val : capped.val = min arg.val (2 ^ 64 - 1) := by
      split at hcap
      · rename_i hgt_max
        rw [← ok_inj hcap, u64_max_const_val]
        have : arg.val > 2 ^ 64 - 1 := by
          have : arg.val > (UScalar.cast .U128 core.num.U64.MAX).val := hgt_max
          omega
        omega
      · rename_i hle_max
        rw [← ok_inj hcap]
        have hle' : arg.val ≤ 2 ^ 64 - 1 := by
          have : ¬ (arg.val > (UScalar.cast .U128 core.num.U64.MAX).val) := hle_max
          omega
        rw [cast_u128_to_u64_val arg (by omega)]
        omega
    obtain ⟨r, hr, hfloor⟩ := icbrt_spec capped
    rw [hr] at h
    rw [← ok_inj h, ← harg_val, ← hcap_val]
    exact hfloor

/-! ## 3. `cubic_w` (RFC 9438 §4.2 Fig. 1) -/

/-- RFC 9438 §4.2 Figure 1: `congestion.cubic_w` satisfies `TcpProtoSpec.Cubic.WCubicOk`. -/
theorem cubic_w_rfc (w_max k_ms mss t_ms out : U64)
    (h : congestion.cubic_w w_max k_ms mss t_ms = ok out) :
    TcpProtoSpec.Cubic.WCubicOk w_max.val k_ms.val mss.val t_ms.val out.val := by
  unfold congestion.cubic_w at h
  unfold TcpProtoSpec.Cubic.WCubicOk TcpProtoSpec.Cubic.wCubic TcpProtoSpec.Cubic.cubicDeltaBytes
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
      simp only [hge', ↓reduceIte]
      exact (sub_ok_val hdelta).2
    · rename_i hlt
      have hlt' : ¬ (t_ms.val ≥ k_ms.val) := hlt
      simp only [hlt', ↓reduceIte]
      exact (sub_ok_val hdelta).2
  have hi_val : i.val = min delta.val TcpProtoSpec.Cubic.deltaMaxMs := by
    rw [min64_val hi, cubic_delta_max_val]
  have hd_val : (UScalar.cast .U128 i).val = i.val := cast_u64_to_u128_val i
  have hi1_val : i1.val = i.val * i.val := by rw [mul_ok_val hi1, hd_val]
  have hd3_val : d3.val = i.val * i.val * i.val := by rw [mul_ok_val hd3, hi1_val, hd_val]
  have hi2_val : i2.val = 4 * (i.val * i.val * i.val) := by
    rw [mul_ok_val hi2, hd3_val]; rfl
  have hi4_val : i4.val = 4 * (i.val * i.val * i.val) * mss.val := by
    rw [mul_ok_val hi4, hi2_val, cast_u64_to_u128_val]
  have hbu_val : bytes_u128.val =
      (TcpProtoSpec.Cubic.cNum * i.val * i.val * i.val * mss.val) /
        (TcpProtoSpec.Cubic.cDen * 1000000000) := by
    rw [(div_ok_val hbu).2, hi4_val]
    unfold TcpProtoSpec.Cubic.cNum TcpProtoSpec.Cubic.cDen
    have hmul : 4 * (i.val * i.val * i.val) = 4 * i.val * i.val * i.val := by
      simp only [Nat.mul_assoc]
    rw [hmul]
    rfl
  have hi5_val : i5.val = TcpProtoSpec.Cubic.maxWindow := largest_window_val hi5
  have hbytes_val : bytes.val = min bytes_u128.val TcpProtoSpec.Cubic.maxWindow := by
    split at hbytes
    · rename_i hgt
      rw [← ok_inj hbytes, hi5_val]
      have : bytes_u128.val > i5.val := by
        have hgt' : bytes_u128.val > (UScalar.cast .U128 i5).val := hgt
        rwa [cast_u64_to_u128_val] at hgt'
      omega
    · rename_i hle
      rw [← ok_inj hbytes]
      have hle' : bytes_u128.val ≤ TcpProtoSpec.Cubic.maxWindow := by
        have : ¬ (bytes_u128.val > (UScalar.cast .U128 i5).val) := hle
        rw [cast_u64_to_u128_val, hi5_val] at this
        omega
      have hmw_lt : TcpProtoSpec.Cubic.maxWindow < 2 ^ 64 := by
        unfold TcpProtoSpec.Cubic.maxWindow; decide
      rw [cast_u128_to_u64_val bytes_u128 (by omega)]
      omega
  have hbytes_eq : bytes.val =
      min ((TcpProtoSpec.Cubic.cNum *
            min (if t_ms.val ≥ k_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val)
              TcpProtoSpec.Cubic.deltaMaxMs *
            min (if t_ms.val ≥ k_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val)
              TcpProtoSpec.Cubic.deltaMaxMs *
            min (if t_ms.val ≥ k_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val)
              TcpProtoSpec.Cubic.deltaMaxMs *
            mss.val) /
          (TcpProtoSpec.Cubic.cDen * 1000000000))
        TcpProtoSpec.Cubic.maxWindow := by
    rw [hbytes_val, hbu_val, hi_val, hdelta_val]
  split at h
  · rename_i hlt
    have hlt' : t_ms.val < k_ms.val := hlt
    simp only [hlt', ↓reduceIte]
    rw [sub0_val h, hbytes_eq]
  · rename_i hge
    have hge' : ¬ (t_ms.val < k_ms.val) := hge
    simp only [hge', ↓reduceIte]
    rw [min64_val h, sat_add_u64_val, hi5_val, hbytes_eq]
    have hmw_le : TcpProtoSpec.Cubic.maxWindow ≤ 18446744073709551615 := by
      unfold TcpProtoSpec.Cubic.maxWindow; decide
    omega

/-! ## 4. `cubic_target` (RFC 9438 §4.2) -/

/-- RFC 9438 §4.2: `congestion.cubic_target` satisfies `TcpProtoSpec.Cubic.TargetOk`. -/
theorem cubic_target_rfc (cwnd w_max k_ms mss t_ms rtt_ms target : U64)
    (h : congestion.cubic_target cwnd w_max k_ms mss t_ms rtt_ms = ok target)
    (hcwnd : cwnd.val ≤ TcpProtoSpec.Cubic.maxWindow)
    (ht : t_ms.val + rtt_ms.val ≤ 2 ^ 64 - 1) :
    TcpProtoSpec.Cubic.TargetOk cwnd.val w_max.val k_ms.val mss.val t_ms.val rtt_ms.val
      target.val := by
  unfold congestion.cubic_target at h
  simp only [lift, bind_ok] at h
  obtain ⟨w_next, hw, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨upper, hupper, h⟩ := bind_ok_inv h
  have ht_val : (core.num.U64.saturating_add t_ms rtt_ms).val = t_ms.val + rtt_ms.val := by
    rw [sat_add_u64_val]; omega
  have hw_val : w_next.val =
      TcpProtoSpec.Cubic.wCubic w_max.val k_ms.val mss.val (t_ms.val + rtt_ms.val) := by
    have := cubic_w_rfc w_max k_ms mss (core.num.U64.saturating_add t_ms rtt_ms) w_next hw
    unfold TcpProtoSpec.Cubic.WCubicOk at this
    rwa [ht_val] at this
  have hi1_val : i1.val = cwnd.val / 2 := by
    rw [(div_ok_val hi1).2]; rfl
  have hi3_val : i3.val = TcpProtoSpec.Cubic.maxWindow := largest_window_val hi3
  have hmw_le : TcpProtoSpec.Cubic.maxWindow ≤ 18446744073709551615 := by
    unfold TcpProtoSpec.Cubic.maxWindow; decide
  have hupper_val : upper.val = min (cwnd.val + cwnd.val / 2) TcpProtoSpec.Cubic.maxWindow := by
    rw [min64_val hupper, sat_add_u64_val, hi1_val, hi3_val]
    omega
  have hcwnd_le_upper : cwnd.val ≤ upper.val := by omega
  unfold TcpProtoSpec.Cubic.TargetOk TcpProtoSpec.Cubic.targetWindow
  split at h
  · rename_i hlt
    rw [← ok_inj h]
    have hlt' : w_next.val < cwnd.val := hlt
    rw [← hw_val]
    simp only [hlt', ↓reduceIte]
    exact ⟨trivial, Nat.le_refl _, by omega⟩
  · rename_i hge
    have hge' : ¬ (w_next.val < cwnd.val) := hge
    rw [← hw_val]
    simp only [hge', ↓reduceIte]
    split at h
    · rename_i hgt
      rw [← ok_inj h]
      have hgt' : w_next.val > upper.val := hgt
      rw [← hupper_val]
      simp only [hgt', ↓reduceIte]
      exact ⟨trivial, hcwnd_le_upper, Nat.le_refl _⟩
    · rename_i hle
      rw [← ok_inj h]
      have hle' : ¬ (w_next.val > upper.val) := hle
      rw [← hupper_val]
      simp only [hle', ↓reduceIte]
      exact ⟨trivial, by omega, by omega⟩

/-! ## 5. `cubic_w_max_update` (RFC 9438 §4.7) -/

/-- RFC 9438 §4.7: `congestion.cubic_w_max_update` satisfies `TcpProtoSpec.Cubic.FastConvergenceOk`. -/
theorem cubic_w_max_update_rfc (cwnd w_max : U64) (fc : Bool) (out : U64)
    (h : congestion.cubic_w_max_update cwnd w_max fc = ok out) :
    TcpProtoSpec.Cubic.FastConvergenceOk cwnd.val w_max.val fc out.val := by
  unfold congestion.cubic_w_max_update at h
  unfold TcpProtoSpec.Cubic.FastConvergenceOk TcpProtoSpec.Cubic.fastConvNum
    TcpProtoSpec.Cubic.fastConvDen
  by_cases hcond : fc = true ∧ cwnd.val < w_max.val
  · have hlt : cwnd < w_max := hcond.2
    simp only [hcond.1, hlt, decide_true, Bool.and_self, ↓reduceIte] at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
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
  · have hb : (fc && decide (cwnd < w_max)) = false := by
      cases fc
      · rfl
      · simp only [Bool.true_and, decide_eq_false_iff_not]
        intro hlt
        exact hcond ⟨rfl, hlt⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    rw [← ok_inj h]

/-! ## 6. `cubic_ssthresh` (RFC 9438 §4.6 Fig. 5) -/

/-- RFC 9438 §4.6 Figure 5: `congestion.cubic_ssthresh` equals
`TcpProtoSpec.Cubic.cubicSsthresh`. -/
theorem cubic_ssthresh_rfc (flight mss out : U64)
    (h : congestion.cubic_ssthresh flight mss = ok out) :
    out.val = TcpProtoSpec.Cubic.cubicSsthresh flight.val mss.val := by
  unfold congestion.cubic_ssthresh at h
  unfold TcpProtoSpec.Cubic.cubicSsthresh TcpProtoSpec.Cubic.betaNum TcpProtoSpec.Cubic.betaDen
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
  rw [max64_val h, hscaled, hi3v]

/-! ## 7. `cubic_on_loss` (RFC 9438 §§4.6, 4.7) -/

/-- RFC 9438 §§4.6 and 4.7: `congestion.cubic_on_loss` satisfies
`TcpProtoSpec.Cubic.LossDecreaseOk`. -/
theorem cubic_on_loss_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight : U64)
    (h : congestion.cubic_on_loss c cb flight = ok (c', cb')) :
    TcpProtoSpec.Cubic.LossDecreaseOk cb⟦c, cb⟧ flight.val cb⟦c', cb'⟧ := by
  unfold congestion.cubic_on_loss at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨th, hth, h⟩ := bind_ok_inv h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  have hfc := cubic_w_max_update_rfc c.cwnd cb.w_max cb.fast_convergence i hi
  have hthv := cubic_ssthresh_rfc flight c.mss th hth
  have hge : th.val ≥ 2 * c.mss.val := by
    rw [hthv]
    unfold TcpProtoSpec.Cubic.cubicSsthresh
    exact Nat.le_max_right _ _
  exact ⟨hfc, rfl, hthv, rfl, hge, hge, rfl⟩

/-! ## 8. `cubic_on_ece` (RFC 9438 §4.6 Fig. 5) -/

/-- RFC 9438 §4.6 Figure 5: `congestion.cubic_on_ece` satisfies
`TcpProtoSpec.Cubic.EceDecreaseOk`. -/
theorem cubic_on_ece_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight : U64)
    (h : congestion.cubic_on_ece c cb flight = ok (c', cb')) :
    TcpProtoSpec.Cubic.EceDecreaseOk cb⟦c, cb⟧ flight.val cb⟦c', cb'⟧ := by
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
  have hfc := cubic_w_max_update_rfc c.cwnd cb.w_max cb.fast_convergence i hi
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
  have hi6v : i6.val = TcpProtoSpec.Cubic.cubicSsthresh flight.val c.mss.val := by
    rw [max64_val hi6, hraw, hi5v]
    rfl
  exact ⟨hfc, rfl, hi4v, hi6v, by rw [hi4v]; exact Nat.le_max_right _ _,
    by rw [hi6v]; unfold TcpProtoSpec.Cubic.cubicSsthresh; exact Nat.le_max_right _ _, rfl⟩

/-! ## 9. `cubic_timeout` (RFC 9438 §4.8) -/

/-- RFC 9438 §4.8: `congestion.cubic_timeout` satisfies `TcpProtoSpec.Cubic.TimeoutOk`. -/
theorem cubic_timeout_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight : U64)
    (h : congestion.cubic_timeout c cb flight = ok (c', cb')) :
    TcpProtoSpec.Cubic.TimeoutOk cb⟦c, cb⟧ flight.val cb⟦c', cb'⟧ := by
  unfold congestion.cubic_timeout at h
  unfold TcpProtoSpec.Cubic.TimeoutOk
  cases hr : c.recovery with
  | Timeout =>
    simp only [hr, bind_ok, ↓reduceIte] at h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | None | Fast =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    have hiv := cubic_ssthresh_rfc flight c.mss i hi
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hiv⟩

/-! ## 10. `cubic_hystart_exit` (RFC 9438 §4.10) -/

/-- RFC 9438 §4.10: `congestion.cubic_hystart_exit` satisfies
`TcpProtoSpec.Cubic.HyStartExitOk`. -/
theorem cubic_hystart_exit_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (now : U64)
    (h : congestion.cubic_hystart_exit c cb now = ok (c', cb')) :
    TcpProtoSpec.Cubic.HyStartExitOk cb⟦c, cb⟧ now.val cb⟦c', cb'⟧ := by
  unfold congestion.cubic_hystart_exit at h
  obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
  subst hc'; subst hcb'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 11. `cubic_idle_restart` (RFC 9438 §§4.2, 5.8) -/

/-- RFC 9438 §§4.2 and 5.8 (with RFC 5681 §4.1): after an idle period exceeding
`rto`, `congestion.cubic_idle_restart` clamps `cwnd` to `min(cwnd, IW(mss))`
and clears `epoch_active` (excluding the idle period from the next epoch's `t`);
otherwise state is unchanged. Satisfies `TcpProtoSpec.Cubic.IdleRestartOk`
whenever `cb.epoch_active = false` or `idle ≤ rto`. -/
theorem cubic_idle_restart_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (idle rto : U64)
    (h : congestion.cubic_idle_restart c cb idle rto = ok (c', cb')) :
    (idle.val > rto.val →
      c'.cwnd.val = min c.cwnd.val (TcpProtoSpec.Cubic.initialWindow c.mss.val) ∧
      cb'.epoch_active = false ∧
      cb'.cwnd_cnt.val = 0 ∧
      cb'.est_rem.val = 0) ∧
    (idle.val ≤ rto.val → c' = c ∧ cb' = cb) ∧
    (cb.epoch_active = false →
      TcpProtoSpec.Cubic.IdleRestartOk c.cwnd.val c.mss.val cb.t_epoch.val
        idle.val rto.val cb.epoch_active c'.cwnd.val cb'.t_epoch.val) := by
  unfold congestion.cubic_idle_restart at h
  unfold TcpProtoSpec.Cubic.IdleRestartOk
  split at h
  · rename_i hgt
    have hgt' : idle.val > rto.val := hgt
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    have hiw := initial_window_val hi
    have hmin : i1.val = min c.cwnd.val (TcpProtoSpec.Cubic.initialWindow c.mss.val) := by
      rw [min64_val hi1, hiw]; omega
    refine ⟨fun _ => ⟨hmin, rfl, rfl, rfl⟩, fun hle => by omega, fun hact => ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hgt'), hact]
    exact ⟨hmin, rfl⟩
  · rename_i hng
    have hle' : idle.val ≤ rto.val := by
      have : ¬ (idle.val > rto.val) := hng
      omega
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    have hnotgt : ¬ (idle.val > rto.val) := by omega
    refine ⟨fun hgt => by omega, fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotgt)]
    exact ⟨rfl, rfl⟩

/-! ## 12. `cubic_update_est` (RFC 9438 §4.3 Fig. 4) -/

/-- RFC 9438 §4.3 Figure 4: `congestion.cubic_update_est` satisfies
`TcpProtoSpec.Cubic.WEstStepOk`. -/
theorem cubic_update_est_rfc (cb cb' : congestion.Cubic) (cwnd mss acked : U64)
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb')
    (hcwnd : cwnd.val ≤ TcpProtoSpec.Cubic.maxWindow)
    (hmss : mss.val ≤ TcpProtoSpec.Cubic.maxWindow)
    (hacked : acked.val ≤ TcpProtoSpec.Cubic.maxWindow) :
    TcpProtoSpec.Cubic.WEstStepOk cb.w_est.val cb.cwnd_prior.val cwnd.val mss.val acked.val
      cb.est_rem.val cb'.w_est.val cb'.est_rem.val := by
  unfold congestion.cubic_update_est at h
  unfold TcpProtoSpec.Cubic.WEstStepOk TcpProtoSpec.Cubic.alphaScaled
    TcpProtoSpec.Cubic.alphaNum TcpProtoSpec.Cubic.alphaDen
  by_cases hcz : cwnd.val = 0
  · have hcz' : cwnd = 0#u64 := UScalar.eq_of_val_eq (by simpa using hcz)
    simp only [hcz', ↓reduceIte] at h
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcz), ← ok_inj h]
    exact ⟨rfl, rfl⟩
  · have hcnz' : cwnd ≠ 0#u64 := fun hz => hcz (by rw [hz]; rfl)
    simp only [hcnz', ↓reduceIte] at h
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcz)]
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
    rw [← ok_inj h]
    have halpha_val : alpha_num.val =
        if cb.w_est.val ≥ cb.cwnd_prior.val then 17 else 9 := by
      split at halpha
      · rename_i hlt
        rw [← ok_inj halpha]
        have : ¬ (cb.w_est.val ≥ cb.cwnd_prior.val) := by
          have : cb.w_est.val < cb.cwnd_prior.val := hlt; omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false this)]; rfl
      · rename_i hge
        rw [← ok_inj halpha]
        have : cb.w_est.val ≥ cb.cwnd_prior.val := by
          have : ¬ (cb.w_est.val < cb.cwnd_prior.val) := hge; omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true this)]; rfl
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
    have hmw_val : TcpProtoSpec.Cubic.maxWindow = 1073725440 := by
      unfold TcpProtoSpec.Cubic.maxWindow; decide
    have halpha_le : alpha_num.val ≤ 17 := by
      rw [halpha_val]; split <;> omega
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
    have hi8_val : i8.val = TcpProtoSpec.Cubic.maxWindow := largest_window_val hi8
    have hmw_le : TcpProtoSpec.Cubic.maxWindow ≤ 18446744073709551615 := by
      rw [hmw_val]; decide
    have hi9_val : i9.val = min (cb.w_est.val + num.val / den.val) TcpProtoSpec.Cubic.maxWindow := by
      rw [min64_val hi9, sat_add_u64_val, hinc_val, hi8_val]
      omega
    constructor
    · rw [hi9_val, hnum_val, hden_val, halpha_val]
    · rw [hrem_val, hnum_val, hden_val, halpha_val]

/-! ## 13. `cubic_new_ack` (RFC 9438 §§4.2–4.5, 4.10, 5.8) -/

/-- RFC 9438 §§4.2–4.5, 4.10, and 5.8: `congestion.cubic_new_ack` covers:
- fast recovery exit (`cwnd := ssthresh`, `epoch_active := false`);
- application-limited ACKs (`AppLimitedOk`, `epoch_active := false`);
- slow start (`SlowStartOk`, `epoch_active := false`);
- congestion avoidance: epoch initialization (`KOk`), `W_est` update
  (`WEstStepOk`), Reno-friendly region (`CaStepOk`), and concave/convex
  region (byte-level `(target - cwnd) * mss / cwnd` clamped to `[0, mss]`
  and `maxWindow`). -/
theorem cubic_new_ack_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (acked rtt_ms now : U64) (app_limited : Bool)
    (h : congestion.cubic_new_ack c cb acked rtt_ms now app_limited = ok (c', cb'))
    (hcwnd : c.cwnd.val ≤ TcpProtoSpec.Cubic.maxWindow)
    (hmss : c.mss.val ≤ TcpProtoSpec.Cubic.maxWindow)
    (hacked : acked.val ≤ TcpProtoSpec.Cubic.maxWindow)
    (ht : now.val + rtt_ms.val ≤ 2 ^ 64 - 1) :
    c'.recovery = congestion.Recovery.None ∧
    c'.duplicate_acks.val = 0 ∧
    (c.recovery = congestion.Recovery.Fast →
      c'.cwnd = c.ssthresh ∧ cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = true →
      TcpProtoSpec.Cubic.AppLimitedOk c.cwnd.val c'.cwnd.val ∧ cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val ≤ c.ssthresh.val →
      TcpProtoSpec.Cubic.SlowStartOk c.cwnd.val c.ssthresh.val c.mss.val acked.val c'.cwnd.val ∧
      cb'.epoch_active = false) ∧
    (c.recovery ≠ congestion.Recovery.Fast → acked.val > 0 → app_limited = false →
      c.cwnd.val > c.ssthresh.val →
      cb'.epoch_active = true ∧
      (cb.epoch_active = false →
        cb'.t_epoch = now ∧
        cb'.cwnd_epoch = c.cwnd ∧
        TcpProtoSpec.Cubic.KOk cb'.w_max.val cb'.cwnd_epoch.val c.mss.val cb'.k_ms.val) ∧
      TcpProtoSpec.Cubic.WEstStepOk
        (if cb.epoch_active then cb.w_est.val else c.cwnd.val)
        cb.cwnd_prior.val c.cwnd.val c.mss.val acked.val
        (if cb.epoch_active then cb.est_rem.val else 0)
        cb'.w_est.val cb'.est_rem.val ∧
      (TcpProtoSpec.Cubic.wCubic cb'.w_max.val cb'.k_ms.val c.mss.val (now.val - cb'.t_epoch.val) <
          cb'.w_est.val →
        TcpProtoSpec.Cubic.CaStepOk c.cwnd.val cb'.w_max.val cb'.k_ms.val c.mss.val
          (now.val - cb'.t_epoch.val) rtt_ms.val cb'.w_est.val
          (if cb.epoch_active then cb.cwnd_cnt.val else 0)
          c'.cwnd.val cb'.cwnd_cnt.val) ∧
      (¬ (TcpProtoSpec.Cubic.wCubic cb'.w_max.val cb'.k_ms.val c.mss.val (now.val - cb'.t_epoch.val) <
          cb'.w_est.val) →
        let tMs := now.val - cb'.t_epoch.val
        let target := TcpProtoSpec.Cubic.targetWindow c.cwnd.val cb'.w_max.val cb'.k_ms.val
          c.mss.val tMs rtt_ms.val
        let delta := target - c.cwnd.val
        let cnt0 := if cb.epoch_active then cb.cwnd_cnt.val else 0
        if delta > 0 then
          let num := cnt0 + delta * c.mss.val
          let inc := min (num / c.cwnd.val) c.mss.val
          c'.cwnd.val = min (c.cwnd.val + inc) TcpProtoSpec.Cubic.maxWindow ∧
          cb'.cwnd_cnt.val = num % c.cwnd.val
        else
          c'.cwnd.val = c.cwnd.val ∧
          cb'.cwnd_cnt.val = cnt0)) := by
  unfold congestion.cubic_new_ack at h
  cases hr : c.recovery with
  | Fast =>
    simp only [hr, bind_ok, ↓reduceIte] at h
    obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
    subst hc'; subst hcb'
    refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩,
      fun hnf => absurd rfl hnf, fun hnf => absurd rfl hnf, fun hnf => absurd rfl hnf⟩
  | None | Timeout =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hack0 : acked = 0#u64
    · simp only [hack0, ↓reduceIte] at h
      obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
      subst hc'; subst hcb'
      have haz : acked.val = 0 := by rw [hack0]; rfl
      refine ⟨rfl, rfl, (fun hf => nomatch hf),
        fun _ hpos => by omega, fun _ hpos => by omega, fun _ hpos => by omega⟩
    · simp only [hack0, ↓reduceIte] at h
      by_cases happ : app_limited = true
      · simp only [happ, ↓reduceIte] at h
        obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
        subst hc'; subst hcb'
        refine ⟨rfl, rfl, (fun hf => nomatch hf),
          fun _ _ _ => ⟨rfl, rfl⟩,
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
          have hmw_le : TcpProtoSpec.Cubic.maxWindow ≤ 18446744073709551615 := by
            unfold TcpProtoSpec.Cubic.maxWindow; decide
          have hi3_val : i3.val =
              min (c.cwnd.val + min acked.val c.mss.val) TcpProtoSpec.Cubic.maxWindow := by
            rw [min64_val hi3, sat_add_u64_val, min64_val hi, largest_window_val hi2]
            omega
          have hle : c.cwnd.val ≤ c.ssthresh.val := hss
          refine ⟨rfl, rfl, (fun hf => nomatch hf),
            fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
            fun _ _ _ _ => ⟨fun _ => hi3_val, rfl⟩,
            fun _ _ _ hgt => by omega⟩
        · simp only [hss, ↓reduceIte] at h
          have hgt_ss : c.cwnd.val > c.ssthresh.val := by
            have : ¬ (c.cwnd.val ≤ c.ssthresh.val) := hss; omega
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
                TcpProtoSpec.Cubic.KOk i.val i1.val c.mss.val i3.val) := by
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
              refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ?_⟩⟩
              split at h78
              · rename_i hwm
                obtain ⟨e7', e8'⟩ := Prod.mk.inj (ok_inj h78)
                subst e7'; subst e8'
                unfold TcpProtoSpec.Cubic.KOk
                simp
              · rename_i hwm
                obtain ⟨i9, hi9, h78⟩ := bind_ok_inv h78
                obtain ⟨e7', e8'⟩ := Prod.mk.inj (ok_inj h78)
                subst e7'; subst e8'
                exact cubic_k_ms_rfc cb.w_max c.cwnd c.mss i9 hi9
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
          have hcb_fields :
              cb_out.w_max = i ∧ cb_out.cwnd_epoch = i1 ∧ cb_out.k_ms = i3 ∧
              cb_out.t_epoch = i4 ∧ cb_out.epoch_active = b1 ∧ cb_out.cwnd_cnt = i5 := by
            have hcu := hcb_out
            unfold congestion.cubic_update_est at hcu
            split at hcu
            · rw [← ok_inj hcu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              simp only [lift, bind_ok] at hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              obtain ⟨_, _, hcu⟩ := bind_ok_inv hcu
              rw [← ok_inj hcu]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨hcb_wm, hcb_ce, hcb_k, hcb_te, hcb_act, hcb_cnt⟩ := hcb_fields
          have hwest := cubic_update_est_rfc
            { cb with w_max := i, cwnd_epoch := i1, w_est := i2, k_ms := i3,
                      t_epoch := i4, epoch_active := b1, cwnd_cnt := i5, est_rem := i6 }
            cb_out c.cwnd c.mss acked hcb_out hcwnd hmss hacked
          simp only at hwest
          rw [hi2_eq, hi6_eq] at hwest
          have ht_ms_val : t_ms.val = now.val - i4.val := sub0_val ht_ms
          have hw_now_val : w_now.val =
              TcpProtoSpec.Cubic.wCubic cb_out.w_max.val cb_out.k_ms.val c.mss.val
                (now.val - cb_out.t_epoch.val) := by
            have := cubic_w_rfc cb_out.w_max cb_out.k_ms c.mss t_ms w_now hw_now
            unfold TcpProtoSpec.Cubic.WCubicOk at this
            rw [this, ht_ms_val, hcb_te]
          by_cases hreno : w_now < cb_out.w_est
          · simp only [hreno, ↓reduceIte] at h
            obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
            obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
            subst hc'; subst hcb'
            have hreno' : TcpProtoSpec.Cubic.wCubic cb_out.w_max.val cb_out.k_ms.val c.mss.val
                (now.val - cb_out.t_epoch.val) < cb_out.w_est.val := by
              rw [← hw_now_val]; exact hreno
            have hi7_val : i7.val =
                if cb_out.w_est.val > c.cwnd.val then cb_out.w_est.val else c.cwnd.val := by
              rw [max64_val hi7]
              by_cases hgt' : cb_out.w_est.val > c.cwnd.val
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt')]; omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt')]; omega
            refine ⟨rfl, rfl, (fun hf => nomatch hf),
              fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
              fun _ _ _ hle => by omega,
              fun _ _ _ _ => ⟨by rw [hcb_act, hb1], ?_, hwest, ?_, fun hnot => absurd hreno' hnot⟩⟩
            · intro hactf
              obtain ⟨ht1, hce1, hk1⟩ := hinit_false hactf
              rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
              exact ⟨ht1, hce1, hk1⟩
            · intro _
              unfold TcpProtoSpec.Cubic.CaStepOk
              dsimp only
              rw [ite_eq_left_of_eq_true _ _ (eq_true hreno')]
              exact ⟨hi7_val, by rw [hcb_cnt, hi5_eq]⟩
          · simp only [hreno, ↓reduceIte] at h
            have hnot_reno : ¬ (TcpProtoSpec.Cubic.wCubic cb_out.w_max.val cb_out.k_ms.val c.mss.val
                (now.val - cb_out.t_epoch.val) < cb_out.w_est.val) := by
              rw [← hw_now_val]; exact hreno
            obtain ⟨target, htarget, h⟩ := bind_ok_inv h
            obtain ⟨delta, hdelta, h⟩ := bind_ok_inv h
            have ht_add : t_ms.val + rtt_ms.val ≤ 2 ^ 64 - 1 := by omega
            have htarget_ok := cubic_target_rfc c.cwnd cb_out.w_max cb_out.k_ms c.mss t_ms rtt_ms
              target htarget hcwnd ht_add
            have htarget_val : target.val =
                TcpProtoSpec.Cubic.targetWindow c.cwnd.val cb_out.w_max.val cb_out.k_ms.val
                  c.mss.val (now.val - cb_out.t_epoch.val) rtt_ms.val := by
              rw [htarget_ok.1, ht_ms_val, hcb_te]
            have hdelta_val : delta.val = target.val - c.cwnd.val := sub0_val hdelta
            have hcwnd_pos : c.cwnd.val > 0 := by omega
            have hcwnd_pos' : c.cwnd > 0#u64 := hcwnd_pos
            by_cases hdpos : delta > 0#u64
            · simp only [hdpos, hcwnd_pos', decide_true, Bool.and_self, ↓reduceIte] at h
              simp only [lift, bind_ok] at h
              obtain ⟨i10, hi10, h⟩ := bind_ok_inv h
              obtain ⟨num, hnum, h⟩ := bind_ok_inv h
              obtain ⟨i11, hi11, h⟩ := bind_ok_inv h
              obtain ⟨inc, hinc, h⟩ := bind_ok_inv h
              obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
              obtain ⟨i15, hi15, h⟩ := bind_ok_inv h
              obtain ⟨i16, hi16, h⟩ := bind_ok_inv h
              obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
              subst hc'; subst hcb'
              have hdpos' : delta.val > 0 := hdpos
              have hi10v : i10.val = delta.val * c.mss.val := by
                rw [mul_ok_val hi10, cast_u64_to_u128_val, cast_u64_to_u128_val]
              have hnumv : num.val = cb_out.cwnd_cnt.val + delta.val * c.mss.val := by
                rw [add_ok_val hnum, cast_u64_to_u128_val, hi10v]
              have hi11v : i11.val = num.val / c.cwnd.val := by
                rw [(div_ok_val hi11).2, cast_u64_to_u128_val]
              have hi16v : i16.val = num.val % c.cwnd.val := by
                rw [(rem_ok_val hi16).2, cast_u64_to_u128_val]
              have htarget_le : target.val ≤ c.cwnd.val + c.cwnd.val / 2 := by
                have := htarget_ok.2.2; omega
              have hdelta_le : delta.val ≤ c.cwnd.val / 2 := by omega
              have hcwnd_ge2 : 2 ≤ c.cwnd.val := by omega
              have hmw_val : TcpProtoSpec.Cubic.maxWindow = 1073725440 := by
                unfold TcpProtoSpec.Cubic.maxWindow; decide
              have hcnt_le : cb_out.cwnd_cnt.val ≤ 18446744073709551615 := by
                have := u64_val_lt cb_out.cwnd_cnt; omega
              have hdm_le : delta.val * c.mss.val ≤ (c.cwnd.val / 2) * 1073725440 :=
                Nat.mul_le_mul hdelta_le (by omega)
              have hdm_div : (delta.val * c.mss.val) / c.cwnd.val ≤ 1073725440 := by
                have h1 : delta.val * c.mss.val ≤ c.cwnd.val * 1073725440 := by
                  have h2 : c.cwnd.val / 2 ≤ c.cwnd.val := Nat.div_le_self _ _
                  exact Nat.le_trans hdm_le (Nat.mul_le_mul_right _ h2)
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
              have hmw_le : TcpProtoSpec.Cubic.maxWindow ≤ 18446744073709551615 := by
                rw [hmw_val]; decide
              have hi15v : i15.val = min (c.cwnd.val + inc.val) TcpProtoSpec.Cubic.maxWindow := by
                rw [min64_val hi15, sat_add_u64_val, largest_window_val hi14]
                omega
              have hi17v : (UScalar.cast .U64 i16).val = num.val % c.cwnd.val := by
                rw [cast_u128_to_u64_val i16 hi16_lt, hi16v]
              refine ⟨rfl, rfl, (fun hf => nomatch hf),
                fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
                fun _ _ _ hle => by omega,
                fun _ _ _ _ => ⟨by rw [hcb_act, hb1], ?_, hwest,
                  fun hlt => absurd hlt hnot_reno, fun _ => ?_⟩⟩
              · intro hactf
                obtain ⟨ht1, hce1, hk1⟩ := hinit_false hactf
                rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
                exact ⟨ht1, hce1, hk1⟩
              · dsimp only
                rw [← htarget_val, ← hdelta_val, ite_eq_left_of_eq_true _ _ (eq_true hdpos')]
                rw [hi15v, hincv, hi17v, hnumv, hcb_cnt, hi5_eq]
                exact ⟨rfl, rfl⟩
            · have hd0 : delta.val = 0 := by
                have : ¬ (delta.val > 0) := hdpos; omega
              simp only [hdpos, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨hc', hcb'⟩ := Prod.mk.inj (ok_inj h)
              subst hc'; subst hcb'
              refine ⟨rfl, rfl, (fun hf => nomatch hf),
                fun _ _ ht' => by rw [happf] at ht'; exact absurd ht' (by decide),
                fun _ _ _ hle => by omega,
                fun _ _ _ _ => ⟨by rw [hcb_act, hb1], ?_, hwest,
                  fun hlt => absurd hlt hnot_reno, fun _ => ?_⟩⟩
              · intro hactf
                obtain ⟨ht1, hce1, hk1⟩ := hinit_false hactf
                rw [hcb_te, hcb_ce, hcb_wm, hcb_k]
                exact ⟨ht1, hce1, hk1⟩
              · dsimp only
                rw [← htarget_val, ← hdelta_val, hd0,
                  ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl 0))]
                exact ⟨rfl, by rw [hcb_cnt, hi5_eq]⟩

/-! ## 14. `cubic_duplicate_ack` (RFC 9438 §§4.2, 4.6) -/

/-- RFC 9438 §§4.2 and 4.6: `congestion.cubic_duplicate_ack` handles duplicate
ACKs in CUBIC. On the 3rd duplicate ACK (outside fast recovery), it triggers
`conn.Resend.First`, enters `congestion.Recovery.Fast`, applies
`LossDecreaseOk` to the base reduced state, and inflates `cwnd` to
`min(ssthresh + 3 * SMSS, maxWindow)`. -/
theorem cubic_duplicate_ack_rfc (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight : U64) (r : conn.Resend)
    (h : congestion.cubic_duplicate_ack c cb flight = ok (c', cb', r)) :
    (c.recovery ≠ congestion.Recovery.Fast → c.duplicate_acks.val + 1 = 3 →
      r = conn.Resend.First ∧
      c'.recovery = congestion.Recovery.Fast ∧
      c'.duplicate_acks.val = 3 ∧
      c'.cwnd.val = min (c'.ssthresh.val + 3 * c.mss.val) TcpProtoSpec.Cubic.maxWindow ∧
      TcpProtoSpec.Cubic.LossDecreaseOk cb⟦c, cb⟧ flight.val
        cb⟦{ c' with cwnd := c'.ssthresh }, cb'⟧) ∧
    (c.recovery = congestion.Recovery.Fast →
      r = conn.Resend.No ∧
      c'.recovery = congestion.Recovery.Fast ∧
      c'.cwnd.val = min (c.cwnd.val + c.mss.val) TcpProtoSpec.Cubic.maxWindow ∧
      cb' = cb) ∧
    (c.recovery ≠ congestion.Recovery.Fast → c.duplicate_acks.val + 1 ≠ 3 →
      r = conn.Resend.No ∧
      c'.cwnd = c.cwnd ∧ c'.ssthresh = c.ssthresh ∧ c'.recovery = c.recovery ∧ cb' = cb) := by
  unfold congestion.cubic_duplicate_ack at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  have hiv : i.val = c.duplicate_acks.val + 1 := add_ok_val hi
  have hmw_le : TcpProtoSpec.Cubic.maxWindow ≤ 18446744073709551615 := by
    unfold TcpProtoSpec.Cubic.maxWindow; decide
  cases hr : c.recovery with
  | Fast =>
    simp only [hr, bind_ok, ↓reduceIte] at h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨hc', hrest⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hcb', hr'⟩ := Prod.mk.inj hrest
    subst hc'; subst hcb'; subst hr'
    have hi3v : i3.val = min (c.cwnd.val + c.mss.val) TcpProtoSpec.Cubic.maxWindow := by
      rw [min64_val hi3, sat_add_u64_val, largest_window_val hi2]; omega
    refine ⟨fun hnf => absurd rfl hnf,
      fun _ => ⟨rfl, rfl, hi3v, rfl⟩,
      fun hnf => absurd rfl hnf⟩
  | None | Timeout =>
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hi3 : i = 3#u64
    · simp only [hi3, ↓reduceIte] at h
      obtain ⟨⟨reduced, cb_out⟩, hloss, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain ⟨i3', hi3', h⟩ := bind_ok_inv h
      obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
      obtain ⟨hc', hrest⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨hcb', hr'⟩ := Prod.mk.inj hrest
      subst hc'; subst hcb'; subst hr'
      have h3v : i.val = 3 := by rw [hi3]; rfl
      have hloss_ok := cubic_on_loss_rfc _ reduced cb cb_out flight hloss
      have hred_fields :
          reduced.duplicate_acks = 3#u64 ∧ reduced.cwnd = reduced.ssthresh := by
        unfold congestion.cubic_on_loss at hloss
        obtain ⟨_, _, hloss⟩ := bind_ok_inv hloss
        obtain ⟨_, _, hloss⟩ := bind_ok_inv hloss
        obtain ⟨h1, _⟩ := Prod.mk.inj (ok_inj hloss)
        rw [← h1]
        exact ⟨rfl, rfl⟩
      have hi1v : i1.val = 3 * c.mss.val := by rw [mul_ok_val hi1]; rfl
      have hi4v : i4.val =
          min (reduced.ssthresh.val + 3 * c.mss.val) TcpProtoSpec.Cubic.maxWindow := by
        rw [min64_val hi4, sat_add_u64_val, hi1v, largest_window_val hi3']; omega
      refine ⟨fun _ _ => ⟨rfl, rfl, by rw [hred_fields.1]; rfl, hi4v, ?_⟩,
        (fun hf => nomatch hf), fun _ hne => absurd (by omega) hne⟩
      unfold TcpProtoSpec.Cubic.LossDecreaseOk at hloss_ok ⊢
      dsimp only at hloss_ok ⊢
      rw [hred_fields.2] at hloss_ok
      exact hloss_ok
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
        fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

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
