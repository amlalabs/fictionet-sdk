import FictionetLayerTcp.Groups.arrive_Conn_arrive_ack

/-! # `Conn::arrive_ack`, the one place proofs read it

`arrive_ack` runs the ACK-handling path `arrive_ack_with` with no SACK blocks.
`arrive_ack_eq` states it and is the only proof that unfolds
`arrive.Conn.arrive_ack`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::arrive_ack`: `arrive_ack_with` with no SACK
blocks. -/
theorem arrive_ack_eq (row : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.arrive_ack iR iM eR eM row seg =
      arrive.Conn.arrive_ack_with iR iM eR eM row seg
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 := by
  unfold arrive.Conn.arrive_ack
  rfl

end TcpEffect
