import FictionetLayerTcp
import Library
import TcpLayer.Effect.Congestion.Constants

/-! # `congestion::cubic_w`, the one place proofs read it

`cubic_w` evaluates RFC 9438 section 4.2 Figure 1's cubic curve
`W_cubic(t) = W_max ± C * |t - K|³` in octets, clamping `|t - K|` to
`CUBIC_DELTA_MAX_MS` (`2_000_000` ms) and the byte offset and upward sum to
`LARGEST_WINDOW` (`1_073_725_440`).

`cubic_w_effect` states a run as `CubicWRun`. It is the only proof that unfolds
`congestion.cubic_w`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- Absolute time difference `|t_ms - k_ms|` as a `U64`. -/
def timeDiff (t_ms k_ms : U64) : U64 :=
  UScalar.ofNatCore (if k_ms.val ≤ t_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val) (by
    have ht := t_ms.hBounds
    have hk := k_ms.hBounds
    simp at *
    split_ifs <;> omega)

/-- Numeric value of `timeDiff`. -/
theorem timeDiff_val (t_ms k_ms : U64) :
    (timeDiff t_ms k_ms).val =
      if k_ms.val ≤ t_ms.val then t_ms.val - k_ms.val else k_ms.val - t_ms.val := rfl

/-- The cubic byte offset `min(4 * d³ * mss / 10_000_000_000, LARGEST_WINDOW)`. -/
def cubicOffsetBytes (d mss : Nat) : U64 :=
  UScalar.ofNatCore (min (4 * (d * d * d) * mss / 10000000000) 1073725440) (by
    simp)

/-- Numeric value of `cubicOffsetBytes`. -/
theorem cubicOffsetBytes_val (d mss : Nat) :
    (cubicOffsetBytes d mss).val =
      min (4 * (d * d * d) * mss / 10000000000) 1073725440 := rfl

/-- What a run of `congestion::cubic_w` answered. -/
inductive CubicWRun (w_max k_ms mss t_ms : U64) : U64 → Prop
  /-- Concave region (`t_ms < k_ms`): subtracts the cubic offset from `w_max`. -/
  | beforeK {d out : U64}
      (before : t_ms.val < k_ms.val)
      (clamped : seq.min64 (timeDiff t_ms k_ms) 2000000#u64 = ok d)
      (cubeFits : 4 * (d.val * d.val * d.val) ≤ U128.max)
      (prodFits : 4 * (d.val * d.val * d.val) * mss.val ≤ U128.max)
      (sub : seq.sub0 w_max (cubicOffsetBytes d.val mss.val) = ok out) :
      CubicWRun w_max k_ms mss t_ms out
  /-- Convex region (`k_ms ≤ t_ms`): adds the cubic offset to `w_max`, capped at `LARGEST_WINDOW`. -/
  | atOrAfterK {d out : U64}
      (after : k_ms.val ≤ t_ms.val)
      (clamped : seq.min64 (timeDiff t_ms k_ms) 2000000#u64 = ok d)
      (cubeFits : 4 * (d.val * d.val * d.val) ≤ U128.max)
      (prodFits : 4 * (d.val * d.val * d.val) * mss.val ≤ U128.max)
      (capped : seq.min64
        (core.num.U64.saturating_add w_max (cubicOffsetBytes d.val mss.val))
        1073725440#u64 = ok out) :
      CubicWRun w_max k_ms mss t_ms out

/-- The effect lemma of `congestion::cubic_w`, the only proof that unfolds it. -/
theorem cubic_w_effect (w_max k_ms mss t_ms out : U64) :
    congestion.cubic_w w_max k_ms mss t_ms = ok out ↔
      CubicWRun w_max k_ms mss t_ms out := by
  unfold congestion.cubic_w
  rw [congestion.CUBIC_DELTA_MAX_MS_eq]
  have hdelta :
      (if t_ms ≥ k_ms then t_ms - k_ms else k_ms - t_ms) = ok (timeDiff t_ms k_ms) := by
    by_cases hge : k_ms.val ≤ t_ms.val
    · have hge' : t_ms ≥ k_ms := hge
      simp only [hge', ↓reduceIte]
      obtain ⟨z, hz, hzv⟩ := Library.sub_ok t_ms k_ms hge
      have hEq : z = timeDiff t_ms k_ms :=
        UScalar.eq_of_val_eq (by rw [hzv, timeDiff_val]; simp [hge])
      rw [← hEq]; exact hz
    · have hge' : ¬ (t_ms ≥ k_ms) := hge
      simp only [hge', ↓reduceIte]
      obtain ⟨z, hz, hzv⟩ := Library.sub_ok k_ms t_ms (by omega)
      have hEq : z = timeDiff t_ms k_ms :=
        UScalar.eq_of_val_eq (by rw [hzv, timeDiff_val]; simp [hge])
      rw [← hEq]; exact hz
  rw [hdelta, bind_ok]
  constructor
  · intro h
    obtain ⟨d, hd, h1⟩ := Library.bind_ok_inv h
    simp only [lift, bind_ok] at h1
    obtain ⟨i1, hi1, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨d3, hd3, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨i2, hi2, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨i4, hi4, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨bu, hbu, h6⟩ := Library.bind_ok_inv h5
    rw [congestion.LARGEST_WINDOW_eq, bind_ok] at h6
    have hi1v : i1.val = d.val * d.val := by
      rw [Library.mul_val hi1, Library.cast_u64_u128_val]
    have hd3v : d3.val = d.val * d.val * d.val := by
      rw [Library.mul_val hd3, hi1v, Library.cast_u64_u128_val]
    have hi2v : i2.val = 4 * (d.val * d.val * d.val) := by
      rw [Library.mul_val hi2, hd3v]; rfl
    have hi4v : i4.val = 4 * (d.val * d.val * d.val) * mss.val := by
      rw [Library.mul_val hi4, hi2v, Library.cast_u64_u128_val]
    have hcubeFits : 4 * (d.val * d.val * d.val) ≤ U128.max := by
      rw [← hi2v]; have := i2.hBounds; simp [U128.max, U128.numBits] at *; omega
    have hprodFits : 4 * (d.val * d.val * d.val) * mss.val ≤ U128.max := by
      rw [← hi4v]; have := i4.hBounds; simp [U128.max, U128.numBits] at *; omega
    obtain ⟨bu', hbu', hbu'v⟩ := UScalar.div_spec i4 (y := 10000000000#u128) (by decide)
    have hbuEq : bu = bu' := Library.ok_inj (hbu.symm.trans hbu')
    have hbuv : bu.val = 4 * (d.val * d.val * d.val) * mss.val / 10000000000 := by
      rw [hbuEq, hbu'v, hi4v]; rfl
    have hbytesEq :
        (if bu > UScalar.cast .U128 1073725440#u64
          then ok 1073725440#u64
          else ok (UScalar.cast .U64 bu)) = ok (cubicOffsetBytes d.val mss.val) := by
      have hcastLW : (UScalar.cast .U128 1073725440#u64).val = 1073725440 := by
        rw [Library.cast_u64_u128_val]; rfl
      by_cases hgt : 1073725440 < bu.val
      · have hgt' : bu > UScalar.cast .U128 1073725440#u64 := by
          show (UScalar.cast .U128 1073725440#u64).val < bu.val; rw [hcastLW]; exact hgt
        simp only [hgt', ↓reduceIte]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        rw [cubicOffsetBytes_val, ← hbuv]
        change 1073725440 = min bu.val 1073725440
        omega
      · have hgt' : ¬ (bu > UScalar.cast .U128 1073725440#u64) := by
          show ¬ ((UScalar.cast .U128 1073725440#u64).val < bu.val); rw [hcastLW]; exact hgt
        simp only [hgt', ↓reduceIte]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, cubicOffsetBytes_val, ← hbuv]
        simp
        omega
    rw [hbytesEq, bind_ok] at h6
    by_cases hlt : t_ms.val < k_ms.val
    · have hlt' : t_ms < k_ms := hlt
      simp only [hlt', ↓reduceIte] at h6
      exact .beforeK hlt hd hcubeFits hprodFits h6
    · have hlt' : ¬ (t_ms < k_ms) := hlt
      simp only [hlt', ↓reduceIte] at h6
      exact .atOrAfterK (by omega) hd hcubeFits hprodFits h6
  · intro run
    have hstep : ∀ (d : U64),
        4 * (d.val * d.val * d.val) ≤ U128.max →
        4 * (d.val * d.val * d.val) * mss.val ≤ U128.max →
        (do
          let d1 ← lift (UScalar.cast .U128 d)
          let i1 ← d1 * d1
          let d3 ← i1 * d1
          let i2 ← 4#u128 * d3
          let i3 ← lift (UScalar.cast .U128 mss)
          let i4 ← i2 * i3
          let bytes_u128 ← i4 / 10000000000#u128
          let i5 ← congestion.LARGEST_WINDOW
          let i6 ← lift (UScalar.cast .U128 i5)
          if bytes_u128 > i6 then ok i5 else ok (UScalar.cast .U64 bytes_u128)) =
          ok (cubicOffsetBytes d.val mss.val) := by
      intro d hcubeFits hprodFits
      simp only [lift, bind_ok]
      have hd2 : (UScalar.cast .U128 d).val * (UScalar.cast .U128 d).val ≤ UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, Library.u128_max_eq]
        have := d.hBounds
        simp [U128.max, U128.numBits] at *
        have : d.val * d.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' this this
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := UScalar.cast .U128 d) (y := UScalar.cast .U128 d) hd2)
      rw [hi1, bind_ok]
      have hi1_val : i1.val = d.val * d.val := by rw [hi1v, Library.cast_u64_u128_val]
      have hd3 : i1.val * (UScalar.cast .U128 d).val ≤ UScalar.max .U128 := by
        rw [hi1_val, Library.cast_u64_u128_val, Library.u128_max_eq]; omega
      obtain ⟨d3, hd3_eq, hd3v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i1) (y := UScalar.cast .U128 d) hd3)
      rw [hd3_eq, bind_ok]
      have hd3_val : d3.val = d.val * d.val * d.val := by rw [hd3v, hi1_val, Library.cast_u64_u128_val]
      have h4d3 : (4#u128 : U128).val * d3.val ≤ UScalar.max .U128 := by
        rw [hd3_val, Library.u128_max_eq]; exact hcubeFits
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := 4#u128) (y := d3) h4d3)
      rw [hi2, bind_ok]
      have hi2_val : i2.val = 4 * (d.val * d.val * d.val) := by rw [hi2v, hd3_val]; rfl
      have hmprod : i2.val * (UScalar.cast .U128 mss).val ≤ UScalar.max .U128 := by
        rw [hi2_val, Library.cast_u64_u128_val, Library.u128_max_eq]; exact hprodFits
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i2) (y := UScalar.cast .U128 mss) hmprod)
      rw [hi4, bind_ok]
      have hi4_val : i4.val = 4 * (d.val * d.val * d.val) * mss.val := by
        rw [hi4v, hi2_val, Library.cast_u64_u128_val]
      obtain ⟨bu, hbu, hbuv⟩ := UScalar.div_spec i4 (y := 10000000000#u128) (by decide)
      rw [hbu, bind_ok, congestion.LARGEST_WINDOW_eq, bind_ok]
      have hbu_val : bu.val = 4 * (d.val * d.val * d.val) * mss.val / 10000000000 := by
        rw [hbuv, hi4_val]; rfl
      have hcastLW : (UScalar.cast .U128 1073725440#u64).val = 1073725440 := by
        rw [Library.cast_u64_u128_val]; rfl
      by_cases hgt : 1073725440 < bu.val
      · have hgt' : bu > UScalar.cast .U128 1073725440#u64 := by
          show (UScalar.cast .U128 1073725440#u64).val < bu.val; rw [hcastLW]; exact hgt
        simp only [hgt', ↓reduceIte]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        rw [cubicOffsetBytes_val, ← hbu_val]
        change 1073725440 = min bu.val 1073725440
        omega
      · have hgt' : ¬ (bu > UScalar.cast .U128 1073725440#u64) := by
          show ¬ ((UScalar.cast .U128 1073725440#u64).val < bu.val); rw [hcastLW]; exact hgt
        simp only [hgt', ↓reduceIte]
        apply congrArg ok
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq, cubicOffsetBytes_val, ← hbu_val]
        simp
        omega
    cases run with
    | beforeK before clamped cubeFits prodFits sub =>
      rename_i d
      rw [clamped, bind_ok]
      have hbody := hstep d cubeFits prodFits
      simp only [lift, bind_ok] at hbody ⊢
      have hd2 : (UScalar.cast .U128 d).val * (UScalar.cast .U128 d).val ≤ UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, Library.u128_max_eq]
        have := d.hBounds
        simp [U128.max, U128.numBits] at *
        have : d.val * d.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' this this
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := UScalar.cast .U128 d) (y := UScalar.cast .U128 d) hd2)
      have hi1_val : i1.val = d.val * d.val := by rw [hi1v, Library.cast_u64_u128_val]
      obtain ⟨d3, hd3_eq, hd3v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i1) (y := UScalar.cast .U128 d) (by rw [hi1_val, Library.cast_u64_u128_val, Library.u128_max_eq]; omega))
      have hd3_val : d3.val = d.val * d.val * d.val := by rw [hd3v, hi1_val, Library.cast_u64_u128_val]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := 4#u128) (y := d3) (by rw [hd3_val, Library.u128_max_eq]; exact cubeFits))
      have hi2_val : i2.val = 4 * (d.val * d.val * d.val) := by rw [hi2v, hd3_val]; rfl
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i2) (y := UScalar.cast .U128 mss) (by rw [hi2_val, Library.cast_u64_u128_val, Library.u128_max_eq]; exact prodFits))
      obtain ⟨bu, hbu, _⟩ := UScalar.div_spec i4 (y := 10000000000#u128) (by decide)
      rw [hi1, bind_ok, hd3_eq, bind_ok, hi2, bind_ok, hi4, bind_ok, hbu, bind_ok,
        congestion.LARGEST_WINDOW_eq, bind_ok] at hbody ⊢
      rw [hbody, bind_ok]
      have hlt' : t_ms < k_ms := before
      simp only [hlt', ↓reduceIte]
      exact sub
    | atOrAfterK after clamped cubeFits prodFits capped =>
      rename_i d
      rw [clamped, bind_ok]
      have hbody := hstep d cubeFits prodFits
      simp only [lift, bind_ok] at hbody ⊢
      have hd2 : (UScalar.cast .U128 d).val * (UScalar.cast .U128 d).val ≤ UScalar.max .U128 := by
        rw [Library.cast_u64_u128_val, Library.u128_max_eq]
        have := d.hBounds
        simp [U128.max, U128.numBits] at *
        have : d.val * d.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' this this
        omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := UScalar.cast .U128 d) (y := UScalar.cast .U128 d) hd2)
      have hi1_val : i1.val = d.val * d.val := by rw [hi1v, Library.cast_u64_u128_val]
      obtain ⟨d3, hd3_eq, hd3v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i1) (y := UScalar.cast .U128 d) (by rw [hi1_val, Library.cast_u64_u128_val, Library.u128_max_eq]; omega))
      have hd3_val : d3.val = d.val * d.val * d.val := by rw [hd3v, hi1_val, Library.cast_u64_u128_val]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := 4#u128) (y := d3) (by rw [hd3_val, Library.u128_max_eq]; exact cubeFits))
      have hi2_val : i2.val = 4 * (d.val * d.val * d.val) := by rw [hi2v, hd3_val]; rfl
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
        (UScalar.mul_spec (x := i2) (y := UScalar.cast .U128 mss) (by rw [hi2_val, Library.cast_u64_u128_val, Library.u128_max_eq]; exact prodFits))
      obtain ⟨bu, hbu, _⟩ := UScalar.div_spec i4 (y := 10000000000#u128) (by decide)
      rw [hi1, bind_ok, hd3_eq, bind_ok, hi2, bind_ok, hi4, bind_ok, hbu, bind_ok,
        congestion.LARGEST_WINDOW_eq, bind_ok] at hbody ⊢
      rw [hbody, bind_ok]
      have hlt' : ¬ (t_ms < k_ms) := by show ¬ (t_ms.val < k_ms.val); omega
      simp only [hlt', ↓reduceIte]
      exact capped

end TcpEffect.Congestion
