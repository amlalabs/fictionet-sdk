module

public import FictionetLayerTcp.Groups.conn_Conn_unsent
import all FictionetLayerTcp.Groups.conn_Conn_unsent
public import TcpLayer.Effect.Seq.Sub0

/-! # `Conn::unsent`, the one place TCP's proofs read it

The octets held but not yet sent once (SND.NXT up to the end of the buffer).

`unsent_eq`: the call always answers, with the octets of the send buffer past
SND.NXT; `unsent_val` is that as a number. No other proof of the TCP layer unfolds
`conn.Conn.unsent`; proofs of the stack still do.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace TcpEffect
open fictionet_layer_tcp

/-- The answer of `Conn::unsent` as a number: the octets of the send buffer past SND.NXT. -/
theorem unsent_val {B E : Type _} (row : conn.Conn B E) :
    (core.num.U64.saturating_sub (UScalar.cast .U64 row.send_buffer.len)
        (core.num.U64.saturating_sub row.incarnation.send.next row.incarnation.send.una)).val =
      row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) := by
  rw [Library.u64_saturating_sub_val, Library.u64_saturating_sub_val, Library.cast_usize_u64_val]

end TcpEffect

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::unsent`. -/
theorem conn.Conn.unsent_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.unsent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self =
    ok (core.num.U64.saturating_sub (UScalar.cast .U64 self.send_buffer.len)
      (core.num.U64.saturating_sub self.incarnation.send.next self.incarnation.send.una)) := by
  unfold conn.Conn.unsent; simp only [TcpEffect.sub0_eq, bind_ok, lift]

end fictionet_layer_tcp

end
