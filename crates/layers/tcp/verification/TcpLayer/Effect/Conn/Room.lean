module

public import FictionetLayerTcp.Groups.ring_Ring_room
public import FictionetLayerTcp.Groups.conn_Conn_room
import all FictionetLayerTcp.Groups.conn_Conn_room

/-! # `Conn::room`, the one place proofs read it

The window this end offers now, before scaling: the free room of the receive
buffer.

`room_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.room`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::room`. -/
theorem conn.Conn.room_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.room coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ←
    ring.Ring.room coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      self.recv_buffer
  ok (UScalar.cast .U64 i)) := by
  unfold conn.Conn.room; rfl

end fictionet_layer_tcp

end
