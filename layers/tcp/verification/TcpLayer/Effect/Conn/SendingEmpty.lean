module

public import FictionetLayerTcp.Groups.conn_Sending_EMPTY
import all FictionetLayerTcp.Groups.conn_Sending_EMPTY

/-! # `Sending::EMPTY`, the one place proofs read it

`EMPTY_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Sending.EMPTY`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Sending::EMPTY`. -/
theorem conn.Sending.EMPTY_eq
   :
  conn.Sending.EMPTY = (
  {
    iss := seq.CYCLE,
    una := seq.CYCLE,
    next := seq.CYCLE,
    max := seq.CYCLE,
    window := 0#u64,
    wl1 := seq.CYCLE,
    wl2 := seq.CYCLE,
    max_window := 0#u64,
    taken := 0#u64,
    edge := seq.CYCLE,
    fin := conn.Fin.None
  }) := by
  unfold conn.Sending.EMPTY; rfl

end fictionet_layer_tcp

end
