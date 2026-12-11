import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.arrive_Conn_advance_una
import TcpLayer.Effect.SendStore.Arrive.ArriveOpen
import TcpLayer.Effect.SendStore.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.SendStore.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.SendStore.Arrive.CrossingSynAck

/-! # `arrive::Conn::arrive_open_with` keeps the send buffer's storage

A run of `arrive.Conn.arrive_open_with` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.arrive_open_with»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {ce : Bool}
    {tw_offers : Bool}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self decoded seg bytes ce tw_offers = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.arrive_open_with at h
  store_walk

end TcpSendStore
