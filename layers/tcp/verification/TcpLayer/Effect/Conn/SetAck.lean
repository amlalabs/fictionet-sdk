module

public import FictionetLayerTcp.Groups.conn_Conn_set_ack
import all FictionetLayerTcp.Groups.conn_Conn_set_ack

/-! # `Conn::set_ack`, the one place proofs read it

Sets the delayed-ACK deadline.

`set_ack_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.set_ack`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_ack`. -/
theorem conn.Conn.set_ack_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) («at» : Std.U64) :
  conn.Conn.set_ack coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» = (do
  let t ← conn.Timers.settle { self.incarnation.timers with ack := «at» }
  ok { self with incarnation := { self.incarnation with timers := t } }) := by
  unfold conn.Conn.set_ack; rfl

end fictionet_layer_tcp

end
