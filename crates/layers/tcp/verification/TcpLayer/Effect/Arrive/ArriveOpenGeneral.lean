import FictionetLayerTcp

/-! # `Conn::arrive_open_general`, the one place proofs read it

`arrive_open_general` runs the general path of an arrival on an open row,
`arrive_open_general_with`, with no SACK blocks and no CE mark.
`arrive_open_general_eq` states it and is the only proof that unfolds
`arrive.Conn.arrive_open_general`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::arrive_open_general`: `arrive_open_general_with`
with no SACK blocks and no CE mark. -/
theorem arrive_open_general_eq (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) :
    arrive.Conn.arrive_open_general iR iM eR eM row seg bytes =
      arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false := by
  unfold arrive.Conn.arrive_open_general
  rfl

end TcpEffect
