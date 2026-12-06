import FictionetLayerTcp

/-! # `congestion::initial_window_segments`, the one place proofs read it

`initial_window_segments` returns the RFC 5681 section 3.1 initial window
segment count for `mss`: 2 above 2190 octets, 3 above 1095, else 4.

`initial_window_segments_eq` states it as `initialWindowSegments`. It is the
only proof that unfolds `congestion.initial_window_segments`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- The RFC 5681 initial window segment count for `mss`. -/
def initialWindowSegments (mss : U64) : U64 :=
  if 2190 < mss.val then 2#u64
  else if 1095 < mss.val then 3#u64
  else 4#u64

/-- The effect lemma of `congestion::initial_window_segments`, the only proof that unfolds it. -/
theorem initial_window_segments_eq (mss : U64) :
    congestion.initial_window_segments mss = ok (initialWindowSegments mss) := by
  unfold congestion.initial_window_segments initialWindowSegments
  by_cases h1 : 2190 < mss.val
  · have h1' : mss > 2190#u64 := h1
    simp [h1, h1']
  · have h1' : ¬ (mss > 2190#u64) := h1
    by_cases h2 : 1095 < mss.val
    · have h2' : mss > 1095#u64 := h2
      simp [h1, h1', h2, h2']
    · have h2' : ¬ (mss > 1095#u64) := h2
      simp [h1, h1', h2, h2']

/-- Numeric value of `initialWindowSegments`. -/
theorem initialWindowSegments_val (mss : U64) :
    (initialWindowSegments mss).val =
      if 2190 < mss.val then 2 else if 1095 < mss.val then 3 else 4 := by
  unfold initialWindowSegments
  split_ifs <;> rfl

/-- `initialWindowSegments` is always between 2 and 4. -/
theorem initialWindowSegments_bounds (mss : U64) :
    2 ≤ (initialWindowSegments mss).val ∧ (initialWindowSegments mss).val ≤ 4 := by
  rw [initialWindowSegments_val]
  split_ifs <;> omega

end TcpEffect.Congestion
