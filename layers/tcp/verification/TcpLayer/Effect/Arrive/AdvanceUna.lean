import FictionetLayerTcp.Groups.arrive_Conn_advance_una

/-! # `Conn::advance_una`, the one place proofs read it

`advance_una` advances `SND.UNA` to `ack`, clearing `recovery_exit` and running
`advance_una_inner` with `ece_block` set to `false`. `advance_una_eq` states it
and is the only proof that unfolds `arrive.Conn.advance_una`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The effect lemma of `Conn::advance_una`: clears `recovery_exit` and
delegates to `advance_una_inner` with `ece_block := false`. -/
theorem advance_una_eq (self : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) :
    arrive.Conn.advance_una iR iM eR eM self ack stamps =
      arrive.Conn.advance_una_inner iR iM eR eM
        { self with recovery_exit := none } ack stamps false := by
  unfold arrive.Conn.advance_una
  rfl

end TcpEffect
