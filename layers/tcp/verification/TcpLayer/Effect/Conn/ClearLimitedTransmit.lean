module

public import FictionetLayerTcp.Groups.conn_Conn_clear_limited_transmit
import all FictionetLayerTcp.Groups.conn_Conn_clear_limited_transmit

/-! # `Conn::clear_limited_transmit`, the one place proofs read it

`clear_limited_transmit_eq` states what the translation computes, exactly.
It is the only proof that unfolds `conn.Conn.clear_limited_transmit`; every
other proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::clear_limited_transmit`. -/
theorem conn.Conn.clear_limited_transmit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.clear_limited_transmit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let i ← lift (self.incarnation.cold_mask &&& conn.COLD_LIMITED)
  if i != 0#u8
  then
    let i1 ← lift (~~~ conn.COLD_LIMITED)
    let i2 ← lift (self.incarnation.cold_mask &&& i1)
    ok
      {
        self
          with
          incarnation :=
            {
              self.incarnation
                with
                cold_mask := i2,
                send_cold :=
                  {
                    self.incarnation.send_cold
                      with
                      limited_sent := 0#u64, limited_credit := 0#u8
                  }
            }
      }
  else ok self) := by
  unfold conn.Conn.clear_limited_transmit; rfl

end fictionet_layer_tcp

end
