import TcpLayer.Effect.Conn.SetTos
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask

/-! # `conn::Conn::set_tos` keeps the send buffer's storage

A run of `conn.Conn.set_tos` on the row `self` answers a row whose send buffer has the
storage of `self`'s, read through `conn.Conn.set_tos_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.conn.Conn.set_tos»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {tos : Std.U8}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_tos coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self tos = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  rw [_root_.fictionet_layer_tcp.conn.Conn.set_tos_eq] at h
  obtain ⟨_, refresh, cleared⟩ := Library.bind_ok_inv h
  have kept := «fictionet_layer_tcp.conn.Conn.refresh_cold_mask» refresh
  cases Result.ok_injective cleared
  obtain ⟨_, _, frame⟩ := TcpEffect.clearDeferredRow_frame _
  rw [frame]
  exact kept

end TcpSendStore
