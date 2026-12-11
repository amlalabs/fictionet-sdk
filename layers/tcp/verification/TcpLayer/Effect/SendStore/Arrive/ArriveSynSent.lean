import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.arrive_Conn_echoes_unsent
import TcpLayer.Effect.SendStore.Alive.Heard
import TcpLayer.Effect.SendStore.Arrive.Agree
import TcpLayer.Effect.SendStore.Arrive.ArriveText
import TcpLayer.Effect.SendStore.Arrive.OfferWindow
import TcpLayer.Effect.SendStore.Arrive.Reset
import TcpLayer.Effect.SendStore.Arrive.SynAcked
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `arrive::Conn::arrive_syn_sent` keeps the send buffer's storage

A run of `arrive.Conn.arrive_syn_sent` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.arrive_syn_sent»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {mss : Option Std.U16}
    {window_scale : Option Std.U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg}
    {bytes : Slice Std.U8}
    {shift : Std.U8}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_syn_sent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg bytes shift = ok (x0, r)) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.arrive_syn_sent at h
  store_walk

end TcpSendStore
