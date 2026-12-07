import FictionetLayerTcp
import TcpLayer.Effect.Seq.Constants

/-! # `seq::clock_at`, the one place proofs read it

`clock_at now` answers the time a call at `now` runs at (`clockAt`): `now`,
or `FAR - 1` for a `now` of `FAR` (`u64::MAX`), so the host clock never
equals `FAR`. `clock_at_eq` is the only proof that unfolds `seq.clock_at`.

The names stay in `TcpLayerStepClock`, where `Tcp::step_clock`'s effect file
and its readers have always read them.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerStepClock

/-- The time `seq::clock_at` answers for a call at `now`. -/
def clockAt (now : U64) : U64 :=
  if now.val < U64.max then now else 18446744073709551614#u64

/-- The effect lemma of `seq::clock_at`. -/
theorem clock_at_eq (now : U64) : seq.clock_at now = ok (clockAt now) := by
  unfold seq.clock_at clockAt
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  by_cases h : now.val < U64.max
  · have h' : now < seq.FAR := by
      show now.val < seq.FAR.val; rw [hfar]; rw [hmax] at h; exact h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ now < seq.FAR := by
      show ¬ now.val < seq.FAR.val; rw [hfar]; rw [hmax] at h; exact h
    simp only [h', h, ↓reduceIte]
    have hs : seq.FAR = 18446744073709551615#u64 :=
      by rw [seq.FAR_eq]; rfl
    rw [hs]; rfl

theorem clockAt_of_lt (now : U64) (h : now.val < U64.max) : clockAt now = now := by
  unfold clockAt; simp only [h, ↓reduceIte]

end TcpLayerStepClock
