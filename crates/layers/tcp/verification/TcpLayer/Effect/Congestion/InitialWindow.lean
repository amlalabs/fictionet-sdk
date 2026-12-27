import FictionetLayerTcp
import Library

/-! # `congestion::initial_window`, the one place proofs read it

`initial_window` computes the RFC 5681 section 3.1 initial congestion window
for `mss`: `2 * mss` above 2190 octets, `3 * mss` above 1095, else `4 * mss`.

`initial_window_effect` states a run as `InitialWindowRun`. It is the only
proof that unfolds `congestion.initial_window`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::initial_window` answered. -/
inductive InitialWindowRun (mss : U64) : U64 → Prop
  /-- Large SMSS (`mss > 2190`): two segments. -/
  | large {r : U64} (gt : 2190 < mss.val) (value : r.val = 2 * mss.val) :
      InitialWindowRun mss r
  /-- Medium SMSS (`1095 < mss ≤ 2190`): three segments. -/
  | medium {r : U64} (le : mss.val ≤ 2190) (gt : 1095 < mss.val) (value : r.val = 3 * mss.val) :
      InitialWindowRun mss r
  /-- Small SMSS (`mss ≤ 1095`): four segments. -/
  | small {r : U64} (le : mss.val ≤ 1095) (value : r.val = 4 * mss.val) :
      InitialWindowRun mss r

/-- The effect lemma of `congestion::initial_window`, the only proof that unfolds it. -/
theorem initial_window_effect (mss r : U64) :
    congestion.initial_window mss = ok r ↔ InitialWindowRun mss r := by
  unfold congestion.initial_window
  constructor
  · intro h
    by_cases h1 : 2190 < mss.val
    · have h1' : mss > 2190#u64 := h1
      simp only [h1', ↓reduceIte] at h
      exact .large h1 ((Library.mul_iff 2#u64 mss r).mp h)
    · have h1' : ¬ (mss > 2190#u64) := h1
      simp only [h1', ↓reduceIte] at h
      by_cases h2 : 1095 < mss.val
      · have h2' : mss > 1095#u64 := h2
        simp only [h2', ↓reduceIte] at h
        exact .medium (by omega) h2 ((Library.mul_iff 3#u64 mss r).mp h)
      · have h2' : ¬ (mss > 1095#u64) := h2
        simp only [h2', ↓reduceIte] at h
        exact .small (by omega) ((Library.mul_iff 4#u64 mss r).mp h)
  · intro run
    cases run with
    | large gt value =>
      have h1' : mss > 2190#u64 := gt
      simp only [h1', ↓reduceIte]
      exact (Library.mul_iff 2#u64 mss r).mpr value
    | medium le gt value =>
      have h1' : ¬ (mss > 2190#u64) := by show ¬ (2190 < mss.val); omega
      have h2' : mss > 1095#u64 := gt
      simp only [h1', h2', ↓reduceIte]
      exact (Library.mul_iff 3#u64 mss r).mpr value
    | small le value =>
      have h1' : ¬ (mss > 2190#u64) := by show ¬ (2190 < mss.val); omega
      have h2' : ¬ (mss > 1095#u64) := by show ¬ (1095 < mss.val); omega
      simp only [h1', h2', ↓reduceIte]
      exact (Library.mul_iff 4#u64 mss r).mpr value

/-- Numeric value of `initial_window` whenever it succeeds. -/
theorem initial_window_val {mss r : U64} (h : congestion.initial_window mss = ok r) :
    r.val = (if 2190 < mss.val then 2 else if 1095 < mss.val then 3 else 4) * mss.val := by
  cases (initial_window_effect mss r).mp h with
  | large gt value => simp [gt, value]
  | medium le gt value => simp [show ¬ (2190 < mss.val) by omega, gt, value]
  | small le value =>
    simp [show ¬ (2190 < mss.val) by omega, show ¬ (1095 < mss.val) by omega, value]

/-- `initial_window` succeeds whenever `2 * mss` fits in `U64`. -/
theorem initial_window_ok (mss : U64) (h : 2 * mss.val ≤ U64.max) :
    ∃ r, congestion.initial_window mss = ok r ∧ InitialWindowRun mss r := by
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  by_cases h1 : 2190 < mss.val
  · let r : U64 := UScalar.ofNatCore (2 * mss.val) (by simp; omega)
    exact ⟨r, (initial_window_effect mss r).mpr (.large h1 rfl), .large h1 rfl⟩
  · by_cases h2 : 1095 < mss.val
    · let r : U64 := UScalar.ofNatCore (3 * mss.val) (by simp; omega)
      exact ⟨r, (initial_window_effect mss r).mpr (.medium (by omega) h2 rfl),
        .medium (by omega) h2 rfl⟩
    · let r : U64 := UScalar.ofNatCore (4 * mss.val) (by simp; omega)
      exact ⟨r, (initial_window_effect mss r).mpr (.small (by omega) rfl),
        .small (by omega) rfl⟩

end TcpEffect.Congestion
