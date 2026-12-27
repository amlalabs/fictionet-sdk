module

public import FictionetLayerTcp.Groups.conn_Conn_receive_window
import all FictionetLayerTcp.Groups.conn_Conn_receive_window

/-! # `Conn::receive_window`, the one place proofs read it

RCV.WND: the window last offered, less what came since.

`receive_window_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.receive_window`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::receive_window`. -/
theorem conn.Conn.receive_window_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.receive_window coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  seq.sub0 self.incarnation.recv.edge self.incarnation.recv.next) := by
  unfold conn.Conn.receive_window; rfl

end fictionet_layer_tcp

end
