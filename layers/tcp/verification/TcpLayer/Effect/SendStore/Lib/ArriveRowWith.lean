import TcpLayer.Effect.SendStore.Walk
import TcpLayer.Effect.Tcp.ArriveRowWith
import TcpLayer.Effect.SendStore.Lib.ArriveRowWithMtu

/-! # `arrive_row_with` keeps the send buffer's storage

A run of `arrive_row_with` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `arrive_row_with_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive_row_with»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {network : fictionet_proto_tcp.segment.Network}
    {source_port : Std.U16}
    {destination_port : Std.U16}
    {ce : Bool}
    {tw_offers : Bool}
    {now : Std.U64}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive_row_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self key decoded seg bytes network source_port destination_port ce tw_offers now = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  store_read _root_.TcpEffect.arrive_row_with_eq

end TcpSendStore
