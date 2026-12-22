module

public import FictionetLayerTcp.Groups.conn_Conn_reset_tsval
import all FictionetLayerTcp.Groups.conn_Conn_reset_tsval

/-! # `Conn::reset_tsval`, the one place proofs read it

The `TSval` sent in a reset when this row uses Timestamps.

`reset_tsval_eq` states what the translation computes, exactly. It is the
only proof that unfolds `conn.Conn.reset_tsval`; every other proof rewrites
with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::reset_tsval`. -/
theorem conn.Conn.reset_tsval_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.reset_tsval coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let (s, b) ←
    match self.incarnation.agreed.stamps with
    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
    | conn.Stamps.On => ok (conn.Stamps.On, true)
  if b
  then
    conn.Conn.tx_tsval coreconvertAsRefBSliceU8Inst
      coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst
      {
        self
          with
          incarnation :=
            {
              self.incarnation
                with
                agreed := { self.incarnation.agreed with stamps := s }
            }
      }
  else ok 0#u32) := by
  unfold conn.Conn.reset_tsval; rfl

end fictionet_layer_tcp

end
