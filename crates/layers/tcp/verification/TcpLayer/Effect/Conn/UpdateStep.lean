module

public import FictionetLayerTcp.Groups.ring_Ring_capacity
public import FictionetLayerTcp.Groups.conn_Conn_update_step
import all FictionetLayerTcp.Groups.conn_Conn_update_step

/-! # `Conn::update_step`, the one place proofs read it

The least the right edge of the offered window moves by (RFC 9293 section
3.8.6.2.2): min(Fr * RCV.BUFF, Eff.snd.MSS), with Fr = 1/2 and this end's
own Eff.snd.MSS ("the receiver must use its own Eff.snd.MSS").

`update_step_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.update_step`; every other proof rewrites
with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::update_step`. -/
theorem conn.Conn.update_step_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.update_step coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ←
    ring.Ring.capacity coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst self.recv_buffer
  let i1 ← core.num.Usize.div_ceil i 2#usize
  let i2 ← lift (UScalar.cast .U64 i1)
  seq.min64 i2 self.incarnation.agreed.send_mss) := by
  unfold conn.Conn.update_step; rfl

end fictionet_layer_tcp

end
