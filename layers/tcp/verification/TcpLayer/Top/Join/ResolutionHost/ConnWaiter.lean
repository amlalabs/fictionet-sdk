import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.User.QueueActiveReset
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.ConsumeCold
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.User.Release

/-! # The row calls of the host API keep the row's waiter

`TcpEffect.waiter` is a row's generation and its IPv6 resolution marker
(`incarnation.wait_v6`). SEND, RECEIVE, CLOSE, release and ABORT change
neither: native code writes the marker only in `waiting_for_v6`,
`unsent_chosen` and `resolution_failed_v6`, and the generation only at an
OPEN (`layers/tcp/src/user.rs`, `lib.rs`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem refresh_cold_mask_keeps_waiter {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : waiter out = waiter row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  rfl

theorem close_row_keeps_waiter {row out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM row = ok out) : waiter out = waiter row := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  rfl

theorem queue_active_reset_keeps_waiter {row out : conn.Conn B E}
    (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) : waiter out = waiter row := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    rfl
  · obtain rfl := Library.ok_inj run
    rfl

theorem send_written_urgent_keeps_waiter {row : conn.Conn B E} {count : Usize} {urgent : Bool}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) :
    waiter answer.2 = waiter row := by
  have shaped := (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run
  cases shaped
  case takenUrgent =>
    rename_i refresh
    exact (refresh_cold_mask_keeps_waiter refresh).trans rfl
  all_goals exact rfl

theorem consume_cold_keeps_waiter {row out : conn.Conn B E}
    (run : user.Conn.consume_cold iR iM eR eM row = ok out) : waiter out = waiter row := by
  have shaped := (consume_cold_effect iR iM eR eM row out).mp run
  cases shaped
  case past =>
    rename_i refresh
    exact (refresh_cold_mask_keeps_waiter refresh).trans rfl
  case before => exact rfl

theorem consume_keeps_waiter {row out : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume iR iM eR eM row count = ok out) : waiter out = waiter row := by
  have shaped := (conn_consume_effect iR iM eR eM row count out).mp run
  cases shaped with
  | consumed _ remember _ _ update =>
    have remembered : ∀ {trimmed : ring.Ring B} {next : conn.Conn B E},
        consumeRemember iR iM eR eM row trimmed = ok next → waiter next = waiter row := by
      intro trimmed next run
      unfold consumeRemember at run
      simp only [lift, bind_ok] at run
      split at run
      · exact (consume_cold_keeps_waiter run).trans rfl
      · obtain rfl := Library.ok_inj run
        rfl
    have kept := remembered remember
    unfold consumeWindowUpdate at update
    obtain ⟨⟨_, synchronized⟩, _, update⟩ := Library.bind_ok_inv update
    simp only [uncurry_apply_pair] at update
    rw [← kept]
    repeat' (first
      | (obtain rfl := Library.ok_inj update; rfl)
      | (split at update)
      | (obtain ⟨_, _, update⟩ := Library.bind_ok_inv update))

private theorem close_prepared_keeps_waiter {row out : conn.Conn B E}
    (run : closePrepared iR iM eR eM row = ok out) : waiter out = waiter row := by
  unfold closePrepared at run
  split at run
  · exact close_row_keeps_waiter run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    dsimp only at run
    exact (close_row_keeps_waiter run).trans rfl
  · obtain ⟨_, idle, run⟩ := Library.bind_ok_inv run
    split at run
    · rw [arm_idle_eq] at run
      obtain rfl := Library.ok_inj run
      rfl
    · obtain rfl := Library.ok_inj run
      rfl
  · obtain rfl := Library.ok_inj run
    rfl

theorem close_keeps_waiter {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.close iR iM eR eM row = ok answer) : waiter answer.2 = waiter row := by
  have shaped := (close_effect iR iM eR eM row answer).mp run
  cases shaped with
  | refused => exact rfl
  | closed _ prepared _ =>
    have kept := close_prepared_keeps_waiter prepared
    unfold closeMarked
    split <;> exact kept

theorem release_application_keeps_waiter {row out : conn.Conn B E} {now : U64}
    (run : user.Conn.release_application iR iM eR eM row now = ok out) : waiter out = waiter row := by
  rw [release_application_eq] at run
  split at run
  · obtain rfl := Library.ok_inj run
    rfl
  · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, closed⟩, close, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    have kept : waiter closed = waiter { row with now := clock } := close_keeps_waiter close
    have released : waiter (releasedRow closed) = waiter closed := by
      unfold releasedRow armedFinWait2
      dsimp only
      repeat' split
      all_goals rfl
    exact released.trans kept

theorem abort_keeps_waiter {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.abort iR iM eR eM row = ok answer) : waiter answer.2 = waiter row := by
  have shaped := (abort_effect iR iM eR eM row answer).mp run
  cases shaped with
  | refused => exact rfl
  | aborted _ payload close _ _ _ =>
    have closed := close_row_keeps_waiter close
    exact closed

end TcpEffect
