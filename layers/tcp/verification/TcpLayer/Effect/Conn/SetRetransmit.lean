module

public import FictionetLayerTcp.Groups.conn_Conn_set_retransmit
import all FictionetLayerTcp.Groups.conn_Conn_set_retransmit
public import TcpLayer.Effect.Conn.TimersSettle

/-! # `Conn::set_retransmit`, the one place proofs read it

Sets the retransmission deadline.

`set_retransmit_eq`: the call always answers, `retransmit` is the given time, `wake` is the
earliest timer again, and nothing else changes. No other proof unfolds
`conn.Conn.set_retransmit`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::set_retransmit`. -/
theorem conn.Conn.set_retransmit_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) («at» : Std.U64) :
  conn.Conn.set_retransmit coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self «at» =
    ok { self with incarnation.timers :=
      { self.incarnation.timers with
        retransmit := «at», wake := TcpEffect.wakeOf { self.incarnation.timers with retransmit := «at» } } } := by
  unfold conn.Conn.set_retransmit; rw [TcpEffect.settle_eq, bind_ok]

end fictionet_layer_tcp

end
