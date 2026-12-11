import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.alive_Conn_start_keeping
import TcpLayer.Effect.SendStore.Alive.ArmIdle
import TcpLayer.Effect.SendStore.Alive.SettleIdle
import TcpLayer.Effect.SendStore.Alive.StartKeeping

/-! # `alive::Conn::set_keep_alive` keeps the send buffer's storage

A run of `alive.Conn.set_keep_alive` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.alive.Conn.set_keep_alive»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {interval_ms : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.alive.Conn.set_keep_alive coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self interval_ms = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.alive.Conn.set_keep_alive at h
  store_walk

end TcpSendStore
