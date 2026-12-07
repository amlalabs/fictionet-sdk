module

public import FictionetLayerTcp.Groups.conn_NO_ENDS

/-! # `NO_ENDS`, the one place proofs read it

The ends of a closed row: none.

`NO_ENDS_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.NO_ENDS`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `NO_ENDS`. -/
theorem conn.NO_ENDS_eq
   :
  conn.NO_ENDS = (
  {
    network := (fictionet_proto_tcp.segment.Network.V4 0#u32 0#u32),
    local_port := 0#u16,
    remote_port := 0#u16
  }) := by
  unfold conn.NO_ENDS; rfl

end fictionet_layer_tcp

end
