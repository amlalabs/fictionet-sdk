import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.RowKept.Arrive.ArriveOpenWith
import TcpLayer.Effect.RowKept.Arrive.ArriveSynSent
import TcpLayer.Effect.RowKept.Lib.Listen
import TcpLayer.Effect.RowKept.Lib.ListenWithMtu
import TcpLayer.Effect.RowKept.Output.Tick
import TcpLayer.Effect.RowKept.Lib.SeatSynIss

/-! # `arrive_row_with_mtu` keeps its row (`RowKept`)

A run of `arrive_row_with_mtu` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_row_with_mtu_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.arrive_row_with_mtu»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize} {micros : Std.U64}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {network : fictionet_proto_tcp.segment.Network}
    {source_port : Std.U16}
    {destination_port : Std.U16}
    {ce : Bool}
    {tw_offers : Bool}
    {now : Std.U64}
    {mtu : Std.U32}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive_row_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key micros decoded seg bytes network source_port destination_port ce tw_offers now mtu = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst (Seat.clock key micros now).taking r self := by
  kept_read _root_.TcpEffect.arrive_row_with_mtu_eq

end TcpRowKept
