import FictionetLayerTcp.Groups.output_Built_NONE

/-! # `Built::NONE`, the one place proofs read it

`Built::NONE` is the empty built segment a host keeps before it builds one:
zero sequence, zero payload length, zero flags, zero header length, and zero
window.

`built_none_eq` states its literal fields. This is the only file that unfolds
`output.Built.NONE`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The effect lemma of `Built::NONE`, the only proof that unfolds it. -/
theorem built_none_eq :
    output.Built.NONE =
      { plan := { seq := 0#u64, text := 0#u64, flags := 0#u8 },
        header := 0#usize,
        window := 0#u16 } := by
  unfold output.Built.NONE
  rfl

end TcpEffect
