module

public import FictionetLayerTcp.Groups.conn_Conn_tx_tsval

/-! # `Conn::tx_tsval`, the one place proofs read it

The sender's current 32-bit timestamp clock value (RFC 7323 §§4.1, 7.1):
host clock in ms plus the per-connection offset, modulo 2^32.

`tx_tsval_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.tx_tsval`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::tx_tsval`. -/
theorem conn.Conn.tx_tsval_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.tx_tsval coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ← seq.wire self.now
  ok (core.num.U32.wrapping_add i self.incarnation.send_cold.ts_offset)) := by
  unfold conn.Conn.tx_tsval; rfl

end fictionet_layer_tcp

end
