import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.congestion_MIN_RTT_THRESH

/-! # `arrive::Conn::observe_rtt` keeps the send buffer's storage

A run of `arrive.Conn.observe_rtt` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.arrive.Conn.observe_rtt»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {observation : fictionet_core.rtt.TcpSample}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.observe_rtt coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self observation = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.arrive.Conn.observe_rtt at h
  store_walk

end TcpSendStore
