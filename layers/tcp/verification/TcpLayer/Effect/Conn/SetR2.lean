module

public import FictionetLayerTcp.Groups.conn_Conn_set_r2
import all FictionetLayerTcp.Groups.conn_Conn_set_r2

/-! # `Conn::set_r2`, the one place proofs read it

Sets the R2 retransmission threshold in milliseconds (`FAR` for infinity;
RFC 9293 section 3.8.3, MUST-21).

`set_r2_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.set_r2`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_r2`. -/
theorem conn.Conn.set_r2_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (ms : Std.U64) :
  conn.Conn.set_r2 coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ms = (do
  ok { self with settings := { self.settings with r2_ms := ms } }) := by
  unfold conn.Conn.set_r2; rfl

end fictionet_layer_tcp

end
