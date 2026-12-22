module

public import FictionetLayerTcp.Groups.conn_Conn_end_limited_credit
import all FictionetLayerTcp.Groups.conn_Conn_end_limited_credit

/-! # `Conn::end_limited_credit`, the one place proofs read it

Limited Transmit sends on the first two duplicate ACKs only (RFC 3042): a
later one ends the credit. The octets it sent stay out of the flight size
until recovery starts or an ACK advances (RFC 5681 section 3.2 step 2).

`end_limited_credit_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.end_limited_credit`; every other
proof rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::end_limited_credit`. -/
theorem conn.Conn.end_limited_credit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.end_limited_credit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  ok
    {
      self
        with
        incarnation :=
          {
            self.incarnation
              with
              send_cold :=
                { self.incarnation.send_cold with limited_credit := 0#u8 }
          }
    }) := by
  unfold conn.Conn.end_limited_credit; rfl

end fictionet_layer_tcp

end
