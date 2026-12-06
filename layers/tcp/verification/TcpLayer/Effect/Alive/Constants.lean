import FictionetLayerTcp
import TcpLayer.Effect.Seq.Constants

/-! # The constant of `alive.rs`: `MAX_IDLE_MS`, the one place proofs read it

`MAX_IDLE_MS` is one quarter of `FAR` (`U64.max / 4`, `4611686018427387903`).
`max_idle_ms_eq` is the only proof that unfolds `alive.MAX_IDLE_MS`;
`maxIdleMs_val` states its value in terms of `U64.max`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The largest finite idle timer interval: one quarter of `FAR`. -/
def maxIdleMs : U64 := 4611686018427387903#u64

/-- The effect lemma of `alive::MAX_IDLE_MS`. -/
theorem max_idle_ms_eq : alive.MAX_IDLE_MS = ok maxIdleMs := by
  unfold alive.MAX_IDLE_MS maxIdleMs
  obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (x := seq.FAR) (y := 4#u64) (by decide)
  have hval : m.val = (4611686018427387903#u64 : U64).val := by
    rw [hmv, seq.FAR_val]
    rfl
  rw [UScalar.eq_of_val_eq hval] at hm
  exact hm

/-- `maxIdleMs` as a number: `U64.max / 4`. -/
theorem maxIdleMs_val : maxIdleMs.val = U64.max / 4 := by
  rw [← seq.FAR_val_max, seq.FAR_val]
  rfl

end TcpEffect
