import TcpLayer.Effect.Conn.ResetTos
import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.QueueActiveReset

/-! # `user::Conn::queue_active_reset` keeps its row (`RowKept`)

A run of `user.Conn.queue_active_reset` on the row `self` answers a row `r` with
`RowKept r self`, read through `queue_active_reset_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopHandshakeSynRecvArmRstItem (tos_mask_mod4)

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.queue_active_reset»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.queue_active_reset coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  rw [_root_.TcpEffect.queue_active_reset_eq] at h
  obtain ⟨_, octet, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj octet
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact ⟨rfl, .same rfl rfl, fun plain => { plain with reset := ⟨tos_mask_mod4 _, plain.lives⟩ }, rfl, .same rfl⟩
  · cases Library.ok_inj h
    exact ⟨rfl, .same rfl rfl, fun plain => { plain with reset := ⟨tos_mask_mod4 _, plain.lives⟩ }, rfl, .same rfl⟩

end TcpRowKept
