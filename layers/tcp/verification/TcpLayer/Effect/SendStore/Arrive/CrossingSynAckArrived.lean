import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.arrive_Conn_crossing_syn_ack_arrived

/-! # `arrive::Conn::crossing_syn_ack_arrived` keeps the send buffer's storage

A run of `arrive.Conn.crossing_syn_ack_arrived` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.crossing_syn_ack_arrived»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.crossing_syn_ack_arrived coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.crossing_syn_ack_arrived at h
  store_walk

end TcpSendStore
