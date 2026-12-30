import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.RowKept.Arrive.ArriveOpen
import TcpLayer.Effect.RowKept.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.RowKept.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.RowKept.Arrive.CrossingSynAck

/-! # `arrive::Conn::arrive_open_with` keeps its row (`RowKept`)

A run of `arrive.Conn.arrive_open_with` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_open_with_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive.Conn.arrive_open_with»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {ce : Bool}
    {tw_offers : Bool}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self decoded seg bytes ce tw_offers = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.TcpEffect.arrive_open_with_effect

end TcpRowKept
