module

public import FictionetLayerTcp.Groups.conn_Conn_set_tos
import all FictionetLayerTcp.Groups.conn_Conn_set_tos

/-! # `Conn::set_tos`, the one place proofs read it

Sets the per-connection Diffserv / TOS octet (RFC 9293 section 3.9.1.9,
MUST-48), masking the low two ECN bits (RFC 3168).

`set_tos_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.set_tos`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_tos`. -/
theorem conn.Conn.set_tos_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (tos : Std.U8) :
  conn.Conn.set_tos coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self tos = (do
  let i ← lift (tos &&& 252#u8)
  conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst
    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
    coreconvertAsMutESliceRunInst
    { self with settings := { self.settings with tos := i } }) := by
  unfold conn.Conn.set_tos; rfl

end fictionet_layer_tcp

end
