import FictionetLayerTcp

/-! # `Tcp::step_clock`, read through one equation

Proofs read the host clock step through `step_clock_eq` instead of unfolding
`Tcp.step_clock`, so a change to how the step reads `now` (the clock guard,
`seq::clock_at`) changes this equation and its proof, not every step proof.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerStepClock

theorem step_clock_eq {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s now =
      (if now > s.clock then ok (now, { s with clock := now }) else ok (s.clock, s)) := by
  unfold Tcp.step_clock; rfl

end TcpLayerStepClock
