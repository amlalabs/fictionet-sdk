import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.RowKept.Arrive.AdvanceUnaInner

/-! # `arrive::Conn::advance_una` keeps its row (`RowKept`)

A run of `arrive.Conn.advance_una` on the row `self` answers a row `r` with
`RowKept r self`, read through `advance_una_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.advance_una»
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
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.advance_una coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self ack stamps = ok r) (new : self.incarnation.send.una < ack) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.advance_una_eq

end TcpRowKept
