import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

/-! # Stepping the clock never raises the retry burst

`step_clock` writes only the clock, and only forward (`stepped`). A later
clock lowers `burst` outright; an unmoved one leaves the host as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerStepClock (stepped)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem retryBurst_stepped_le (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    retryBurst mem (stepped s now) ≤ retryBurst mem s := by
  unfold stepped
  split
  · rename_i later
    exact (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem later)).le
  · exact le_refl _

end TcpLayerTopTimersBurst
