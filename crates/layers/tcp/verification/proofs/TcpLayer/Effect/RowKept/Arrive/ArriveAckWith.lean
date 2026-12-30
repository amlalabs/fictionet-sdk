import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.RowKept.Arrive.AcceptAck
import TcpLayer.Effect.RowKept.Arrive.AckOfSyn
import TcpLayer.Effect.RowKept.Conn.InvalidAckPaced

/-! # `arrive::Conn::arrive_ack_with` keeps its row (`RowKept`)

A run of `arrive.Conn.arrive_ack_with` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_ack_with_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.arrive_ack_with»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {x0 : arrive.Step}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_ack_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg sack sack_len = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.arrive_ack_with_effect

end TcpRowKept
