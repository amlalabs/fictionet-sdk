import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.congestion_MIN_RTT_THRESH
import TcpLayer.Effect.SendStore.Alive.ArmIdle
import TcpLayer.Effect.SendStore.Arrive.SampleFromAck
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask
import TcpLayer.Effect.SendStore.Conn.SetRetransmit

/-! # `arrive::Conn::syn_acked` keeps the send buffer's storage

A run of `arrive.Conn.syn_acked` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.syn_acked»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {seg : arrive.Seg}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.syn_acked coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self seg = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.syn_acked at h
  store_walk

end TcpSendStore
