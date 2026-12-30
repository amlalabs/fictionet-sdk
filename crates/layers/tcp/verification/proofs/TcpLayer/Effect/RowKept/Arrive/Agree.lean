import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::agree` keeps its row (`RowKept`)

A run of `arrive.Conn.agree` on the row `self` answers a row `r` with
`RowKept r self`, read through `agree_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.agree»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {mss : Option Std.U16}
    {window_scale : Option Std.U8}
    {stamps : Option (Std.U32 × Std.U32)}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {offered_shift : Std.U8}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.agree coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale stamps sack_permitted offered_shift = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.agree_effect

end TcpRowKept
