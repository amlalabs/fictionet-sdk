module

public import FictionetLayerTcp.Groups.conn_Conn_set_retransmit
import all FictionetLayerTcp.Groups.conn_Conn_set_retransmit

/-! # `Conn::set_retransmit`, the one place proofs read it

Sets the retransmission deadline.

`set_retransmit_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.set_retransmit`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_retransmit`. -/
theorem conn.Conn.set_retransmit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) («at» : Std.U64) :
  conn.Conn.set_retransmit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» = (do
  let t ←
    conn.Timers.settle { self.incarnation.timers with retransmit := «at» }
  ok { self with incarnation := { self.incarnation with timers := t } }) := by
  unfold conn.Conn.set_retransmit; rfl

end fictionet_layer_tcp

end
