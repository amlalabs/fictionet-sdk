import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage
import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.RowKept.Arrive.AdvanceUnaCold
import TcpLayer.Effect.RowKept.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.RowKept.Arrive.RecoveryAck
import TcpLayer.Effect.RowKept.Arrive.SampleFromAck
import TcpLayer.Effect.RowKept.Conn.SetRetransmit
import TcpLayer.Effect.RowKept.Ring.Clear
import TcpLayer.Effect.RowKept.Ring.Consume

/-! # `arrive::Conn::advance_una_inner` keeps its row (`RowKept`)

A run of `arrive.Conn.advance_una_inner` on the row `self` answers a row `r` with
`RowKept r self`, read through `advance_una_inner_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.advance_una_inner»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {ack : Std.U64}
    {stamps : Option (Std.U32 × Std.U32)}
    {ece_block : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.advance_una_inner coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack stamps ece_block = ok r)
      (new : self.incarnation.send.una < ack) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  have una : r.incarnation.send.una = ack := (TcpLayerArrive.advance_una_inner_frame _ _ _ _ _ _ _ _ _ h).2.2
  have kept : RowKept coreconvertAsMutESliceRunInst { seat with acks := True } r self := by
    kept_read _root_.TcpEffect.advance_una_inner_effect
  exact kept.of_acks fun _ => .inl (una ▸ new)

end TcpRowKept
