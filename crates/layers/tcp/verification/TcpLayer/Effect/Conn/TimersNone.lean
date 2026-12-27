module

public import FictionetLayerTcp.Groups.conn_Timers_NONE
import all FictionetLayerTcp.Groups.conn_Timers_NONE

/-! # `Timers::NONE`, the one place proofs read it

No timer running.

`NONE_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Timers.NONE`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Timers::NONE`. -/
theorem conn.Timers.NONE_eq
   :
  conn.Timers.NONE = (
  {
    retransmit := seq.FAR,
    persist := seq.FAR,
    time_wait := seq.FAR,
    ack := seq.FAR,
    idle := seq.FAR,
    wake := seq.FAR
  }) := by
  unfold conn.Timers.NONE; rfl

/-- `Timers::NONE` wakes at the earliest of its timers. -/
theorem conn.Timers.NONE_wake :
    conn.Timers.NONE.wake.val =
      min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val
          (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val))) := by
  simp [conn.Timers.NONE_eq]

end fictionet_layer_tcp

end
