module

public import FictionetLayerTcp.Groups.conn_Conn_unsent
import all FictionetLayerTcp.Groups.conn_Conn_unsent

/-! # `Conn::unsent`, the one place proofs read it

The octets held but not yet sent once (SND.NXT up to the end of the buffer).

`unsent_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Conn.unsent`; every other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::unsent`. -/
theorem conn.Conn.unsent_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.unsent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let sent ← seq.sub0 self.incarnation.send.next self.incarnation.send.una
  let i ← lift (UScalar.cast .U64 self.send_buffer.len)
  seq.sub0 i sent) := by
  unfold conn.Conn.unsent; rfl

end fictionet_layer_tcp

end
