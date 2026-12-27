module

public import FictionetLayerTcp.Groups.conn_Receiving_EMPTY
import all FictionetLayerTcp.Groups.conn_Receiving_EMPTY

/-! # `Receiving::EMPTY`, the one place proofs read it

`EMPTY_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Receiving.EMPTY`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Receiving::EMPTY`. -/
theorem conn.Receiving.EMPTY_eq
   :
  conn.Receiving.EMPTY = (
  {
    next := seq.CYCLE,
    edge := seq.CYCLE,
    irs := seq.CYCLE,
    urgent := seq.CYCLE,
    unacknowledged := 0#u8,
    fin := false
  }) := by
  unfold conn.Receiving.EMPTY; rfl

end fictionet_layer_tcp

end
