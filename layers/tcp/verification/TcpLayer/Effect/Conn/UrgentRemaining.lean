module

public import FictionetLayerTcp.Groups.conn_Conn_urgent_remaining
import all FictionetLayerTcp.Groups.conn_Conn_urgent_remaining

/-! # `Conn::urgent_remaining`, the one place proofs read it

Urgent octets remaining to be read by the application (RFC 9293 section
3.8.5, MUST-33).

`urgent_remaining_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.urgent_remaining`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::urgent_remaining`. -/
theorem conn.Conn.urgent_remaining_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.urgent_remaining coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  seq.sub0 self.incarnation.recv.urgent self.incarnation.recv_cold.consumed) := by
  unfold conn.Conn.urgent_remaining; rfl

end fictionet_layer_tcp

end
