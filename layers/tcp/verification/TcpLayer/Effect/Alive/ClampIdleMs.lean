import FictionetLayerTcp
import TcpLayer.Effect.Alive.Constants

/-! # `alive::clamp_idle_ms`, the one place proofs read it

`clamp_idle_ms` keeps `FAR` (off) unchanged, raises `0` to `1`, and caps any
larger finite interval at `MAX_IDLE_MS` (`clampIdleMs`). `clamp_idle_ms_eq` is
the only proof that unfolds `alive.clamp_idle_ms`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The clamped idle timer interval: `FAR` stays `FAR`, `0` becomes `1`,
and any finite value above `maxIdleMs` is capped at `maxIdleMs`. -/
def clampIdleMs (ms : U64) : U64 :=
  if ms = seq.FAR then seq.FAR
  else if ms = 0#u64 then 1#u64
  else if ms > maxIdleMs then maxIdleMs
  else ms

/-- The effect lemma of `alive::clamp_idle_ms`. -/
theorem clamp_idle_ms_eq (ms : U64) : alive.clamp_idle_ms ms = ok (clampIdleMs ms) := by
  unfold alive.clamp_idle_ms clampIdleMs
  by_cases hfar : ms = seq.FAR
  · simp only [hfar, ↓reduceIte]
  · simp only [hfar, ↓reduceIte]
    by_cases hzero : ms = 0#u64
    · simp only [hzero, ↓reduceIte]
    · simp only [hzero, ↓reduceIte, max_idle_ms_eq, bind_ok]
      split <;> rfl

/-- `FAR` (off) stays `FAR`. -/
theorem clampIdleMs_far : clampIdleMs seq.FAR = seq.FAR := by
  unfold clampIdleMs
  simp only [↓reduceIte]

/-- Any finite interval clamps to `1` when zero and `min ms (U64.max / 4)` otherwise. -/
theorem clampIdleMs_ne_far {ms : U64} (hne : ms ≠ seq.FAR) :
    (clampIdleMs ms).val = if ms.val = 0 then 1 else min ms.val (U64.max / 4) := by
  unfold clampIdleMs
  simp only [hne, ↓reduceIte]
  by_cases hzero : ms = 0#u64
  · subst hzero
    simp
  · have hnz : ms.val ≠ 0 := fun h => hzero (UScalar.eq_of_val_eq h)
    simp only [hzero, hnz, ↓reduceIte]
    by_cases hgt : ms > maxIdleMs
    · simp only [hgt, ↓reduceIte, maxIdleMs_val]
      have hlt : maxIdleMs.val < ms.val := by scalar_tac
      rw [maxIdleMs_val] at hlt
      omega
    · simp only [hgt, ↓reduceIte]
      have hle : ms.val ≤ maxIdleMs.val := by scalar_tac
      rw [maxIdleMs_val] at hle
      omega

end TcpEffect
