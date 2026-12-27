module

public import FictionetLayerTcp.Groups.conn_RecvCold_EMPTY
import all FictionetLayerTcp.Groups.conn_RecvCold_EMPTY

/-! # `RecvCold::EMPTY`, the one place proofs read it

Empty cold receive state.

`EMPTY_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.RecvCold.EMPTY`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `RecvCold::EMPTY`. -/
theorem conn.RecvCold.EMPTY_eq
   :
  conn.RecvCold.EMPTY = (
  let a := Array.repeat 4#usize 0#u64
  {
    consumed := seq.CYCLE,
    urgent_signaled := false,
    early_last := 0#usize,
    ts_recent_at := 0#u64,
    sack_recent := a,
    sack_recent_len := 0#usize,
    early_fin := seq.FAR,
    invalid_ack_at := seq.FAR
  }) := by
  unfold conn.RecvCold.EMPTY; rfl

end fictionet_layer_tcp

end
