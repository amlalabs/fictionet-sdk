import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.RowKept.Arrive.CloseRow
import TcpLayer.Effect.RowKept.Ring.Clear
import TcpLayer.Effect.RowKept.User.QueueActiveReset

/-! # `user::Conn::abort` keeps its row (`RowKept`)

A run of `user.Conn.abort` on the row `self` answers a row `r` with
`RowKept r self`, read through `abort_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- The reset an abort queues leaves the settings. -/
private theorem payload_settings {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)} {row : conn.Conn B E}
    {agreed send settings reset} (run : TcpEffect.abortPayload iR iM eR eM row = ok (agreed, send, settings, reset)) :
    settings = row.settings := by
  unfold TcpEffect.abortPayload at run
  split at run
  · obtain ⟨_, queue, run⟩ := Library.bind_ok_inv run
    rw [TcpEffect.queue_active_reset_eq] at queue
    obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
    obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
    obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
    split at queue
    · obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
      cases Library.ok_inj queue; cases Library.ok_inj run; rfl
    · cases Library.ok_inj queue; cases Library.ok_inj run; rfl
  · cases Library.ok_inj run; rfl

theorem «fictionet_layer_tcp.user.Conn.abort»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {x0 : core.result.Result Unit user.CallError}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.abort coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok (x0, r)) :
    RowKept r self := by
  refine ⟨by kept_read _root_.TcpEffect.abort_effect, ?_⟩
  cases (_root_.TcpEffect.abort_effect _ _ _ _ _ _).mp h with
  | refused _ => exact .same rfl rfl
  | aborted _ payload close _ _ _ =>
    exact .trans (.same rfl rfl)
      ((«fictionet_layer_tcp.arrive.Conn.close_row» close).mark.trans (.same rfl rfl (by rw [← payload_settings payload]; rfl)))

end TcpRowKept
