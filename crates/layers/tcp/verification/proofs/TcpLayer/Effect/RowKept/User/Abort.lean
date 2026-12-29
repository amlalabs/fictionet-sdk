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

/-- The reset an abort queues leaves the type of service octet. -/
private theorem kept_settings {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)} {row queued : conn.Conn B E}
    (queue : user.Conn.queue_active_reset iR iM eR eM row = ok queued) : queued.settings.tos = row.settings.tos := by
  rw [TcpEffect.queue_active_reset_eq] at queue
  iterate 3 obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
  split at queue
  · obtain ⟨_, -, queue⟩ := Library.bind_ok_inv queue
    cases Library.ok_inj queue; rfl
  · cases Library.ok_inj queue; rfl

/-- The row with the reset an abort queues. -/
private theorem prepared_kept {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)} {row : conn.Conn B E}
    {agreed send settings reset} (run : TcpEffect.abortPayload iR iM eR eM row = ok (agreed, send, settings, reset)) :
    RowKept eM (TcpEffect.abortPrepared row agreed send settings reset) row := by
  unfold TcpEffect.abortPayload at run
  split at run
  · obtain ⟨_, queue, run⟩ := Library.bind_ok_inv run
    have kept := «fictionet_layer_tcp.user.Conn.queue_active_reset» queue
    cases Library.ok_inj run
    have tos := kept_settings queue
    exact ⟨rfl, .same rfl rfl tos, fun plain =>
      have plain' := kept.plain plain
      ⟨plain'.offers, plain.enabled, plain'.agreed, plain'.lives, plain'.reset⟩, rfl⟩
  · cases Library.ok_inj run; exact .same rfl rfl rfl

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
    RowKept coreconvertAsMutESliceRunInst r self := by
  cases (_root_.TcpEffect.abort_effect _ _ _ _ _ _).mp h with
  | refused _ => exact .same rfl rfl rfl
  | aborted _ payload _ _ _ _ => have := prepared_kept payload; kept_facts; kept_close

end TcpRowKept
