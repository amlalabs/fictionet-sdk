module

public import FictionetLayerTcp.Groups.conn_Conn_take_negative_advice

/-! # `Conn::take_negative_advice`, the one place proofs read it

Takes any pending negative advice to IP (RFC 9293 section 3.8.3 (b)).

`take_negative_advice_eq` states what the translation computes, exactly. It
is the only proof that unfolds `conn.Conn.take_negative_advice`; every other
proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::take_negative_advice`. -/
theorem conn.Conn.take_negative_advice_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.take_negative_advice coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  ok (self.incarnation.retrans.negative_advice_owed,
    {
      self
        with
        incarnation :=
          {
            self.incarnation
              with
              retrans :=
                { self.incarnation.retrans with negative_advice_owed := false }
          }
    })) := by
  unfold conn.Conn.take_negative_advice; rfl

end fictionet_layer_tcp

end
