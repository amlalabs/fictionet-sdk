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

`TcpEffect.waiter` is a row's generation, its IPv6 resolution marker
(`incarnation.wait_v6`) and whether its application released it. SEND, RECEIVE,
CLOSE and ABORT change none of them: native code writes the marker only in
`waiting_for_v6`, `unsent_chosen` and `resolution_failed_v6`, and the generation
only at an OPEN (`layers/tcp/src/user.rs`, `lib.rs`). A release only marks the row
released. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem refresh_cold_mask_keeps_waiter {row out : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok out) : Keeps out row := by
  obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  obtain rfl := Library.ok_inj (run.symm.trans shaped)
  keeps_row

theorem close_row_keeps_waiter {row out : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM row = ok out) : Keeps out row := by
  rw [close_row_eq] at run
  obtain rfl := Library.ok_inj run
  keeps_row

theorem queue_active_reset_keeps_waiter {row out : conn.Conn B E}
    (run : user.Conn.queue_active_reset iR iM eR eM row = ok out) : Keeps out row := by
  rw [queue_active_reset_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    keeps_row
  · obtain rfl := Library.ok_inj run
    keeps_row

theorem send_written_urgent_keeps_waiter {row : conn.Conn B E} {count : Usize} {urgent : Bool}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) :
    Keeps answer.2 row := by
  have shaped := (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run
  cases shaped
  case takenUrgent =>
    rename_i refresh
    exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
  all_goals keeps_row

theorem consume_cold_keeps_waiter {row out : conn.Conn B E}
    (run : user.Conn.consume_cold iR iM eR eM row = ok out) : Keeps out row := by
  have shaped := (consume_cold_effect iR iM eR eM row out).mp run
  cases shaped
  case past =>
    rename_i refresh
    exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
  case before => keeps_row

theorem consume_keeps_waiter {row out : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume iR iM eR eM row count = ok out) : Keeps out row := by
  have shaped := (conn_consume_effect iR iM eR eM row count out).mp run
  cases shaped with
  | @consumed _ remembered _ _ _ _ remember _ _ update =>
    have keptTrim : ∀ {trimmed : ring.Ring B} {next : conn.Conn B E},
        consumeRemember iR iM eR eM row trimmed = ok next → Keeps next row := by
      intro trimmed next run
      unfold consumeRemember at run
      simp only [lift, bind_ok] at run
      split at run
      · exact (consume_cold_keeps_waiter run).trans (.refl _)
      · obtain rfl := Library.ok_inj run
        keeps_row
    have kept := keptTrim remember
    unfold consumeWindowUpdate at update
    obtain ⟨⟨now, synchronized⟩, chosen, update⟩ := Library.bind_ok_inv update
    have same : remembered.incarnation.state = now := by
      cases found : remembered.incarnation.state <;> rw [found] at chosen <;>
        exact (Library.ok_pair_inj chosen).1
    subst now
    simp only [uncurry_apply_pair] at update
    refine HolderKept.trans ?_ kept
    repeat' (first
      | (obtain rfl := Library.ok_inj update; keeps_row)
      | (split at update)
      | (obtain ⟨_, _, update⟩ := Library.bind_ok_inv update))

private theorem close_prepared_waiter {row out : conn.Conn B E}
    (run : closePrepared iR iM eR eM row = ok out) : waiter out = waiter row := by
  unfold closePrepared at run
  split at run
  · exact (close_row_keeps_waiter run).waiter
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    dsimp only at run
    have kept := (close_row_keeps_waiter run).waiter
    exact kept
  · obtain ⟨_, idle, run⟩ := Library.bind_ok_inv run
    split at run
    · rw [arm_idle_eq] at run
      obtain rfl := Library.ok_inj run
      cases row.incarnation.state <;> rfl
    · obtain rfl := Library.ok_inj run
      cases row.incarnation.state <;> rfl
  · obtain ⟨_, idle, run⟩ := Library.bind_ok_inv run
    split at run
    · rw [arm_idle_eq] at run
      obtain rfl := Library.ok_inj run
      cases row.incarnation.state <;> rfl
    · obtain rfl := Library.ok_inj run
      cases row.incarnation.state <;> rfl
  · obtain rfl := Library.ok_inj run
    rfl

/-- A CLOSE that is carried out closes the row or queues its FIN. -/
private theorem close_prepared_shut {row out : conn.Conn B E}
    (run : closePrepared iR iM eR eM row = ok out) : SendShut out := by
  cases state : row.incarnation.state with
  | Listen =>
    simp only [closePrepared, state, close_row_eq] at run
    obtain rfl := Library.ok_inj run
    exact .inl rfl
  | SynSent =>
    simp only [closePrepared, state] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    rw [close_row_eq] at run
    obtain rfl := Library.ok_inj run
    exact .inl rfl
  | SynReceived | Established =>
    simp only [closePrepared, state, finQueued, TcpLayerIdleOn.idle_on_eq, bind_ok] at run
    split at run
    · rw [arm_idle_eq] at run
      obtain rfl := Library.ok_inj run
      exact .inr ⟨nofun, nofun⟩
    · obtain rfl := Library.ok_inj run
      exact .inr ⟨nofun, nofun⟩
  | _ =>
    simp only [closePrepared, state] at run
    obtain rfl := Library.ok_inj run
    refine .inr ⟨fun listening => ?_, nofun⟩
    have same := state.symm.trans listening
    cases same

private theorem close_marked_keeps (row : conn.Conn B E) (unsent : U64) :
    Keeps (closeMarked row unsent) row := by
  unfold closeMarked
  split <;> keeps_row

theorem close_keeps_waiter {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.close iR iM eR eM row = ok answer) : Keeps answer.2 row := by
  have shaped := (close_effect iR iM eR eM row answer).mp run
  cases shaped with
  | refused => exact .refl _
  | closed _ prepared _ =>
    exact (close_marked_keeps _ _).trans
      ⟨close_prepared_waiter prepared, fun _ => close_prepared_shut prepared⟩

private theorem close_shut {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E} (side : SendSide row)
    (run : user.Conn.close iR iM eR eM row = ok answer) : SendShut answer.2 := by
  cases (close_effect iR iM eR eM row answer).mp run with
  | refused decision =>
    rw [close_refusal_eq] at decision
    have refused := Library.ok_inj decision
    unfold SendSide at side
    unfold closeRefusal at refused
    show sendShut row.incarnation.state row.incarnation.send.fin
    unfold sendShut
    cases fin : row.incarnation.send.fin <;> cases state : row.incarnation.state <;>
      simp_all
  | closed _ prepared _ =>
    exact (close_marked_keeps _ _).shut (close_prepared_shut prepared)

/-- A release keeps the generation and the marker, and leaves the row released. -/
theorem release_application_waiter {row out : conn.Conn B E} {now : U64}
    (run : user.Conn.release_application iR iM eR eM row now = ok out) :
    waiter out = (row.generation.val, row.incarnation.wait_v6, true) := by
  rw [release_application_eq] at run
  split at run
  · rename_i released
    obtain rfl := Library.ok_inj run
    unfold waiter
    rw [released]
  · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, closed⟩, close, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    have kept : waiter closed = waiter { row with now := clock } := (close_keeps_waiter close).waiter
    have released : waiter (releasedRow closed) =
        (closed.generation.val, closed.incarnation.wait_v6, true) := by
      unfold releasedRow armedFinWait2
      dsimp only
      repeat' split
      all_goals rfl
    have generation := congrArg (·.1) kept
    have token := congrArg (·.2.1) kept
    change closed.generation.val = row.generation.val at generation
    change closed.incarnation.wait_v6 = row.incarnation.wait_v6 at token
    rw [released, generation, token]

/-- A release leaves the send side over. -/
theorem release_application_shut {row out : conn.Conn B E} {now : U64} (side : SendSide row)
    (prior : row.orphaned = true → SendShut row)
    (run : user.Conn.release_application iR iM eR eM row now = ok out) : SendShut out := by
  rw [release_application_eq] at run
  split at run
  · rename_i released
    obtain rfl := Library.ok_inj run
    exact prior released
  · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, closed⟩, close, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    have over : SendShut closed := close_shut (row := { row with now := clock }) side close
    unfold releasedRow
    dsimp only
    split
    · unfold armedFinWait2
      split <;> exact over
    · exact over

theorem abort_keeps_waiter {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.abort iR iM eR eM row = ok answer) : Keeps answer.2 row := by
  have shaped := (abort_effect iR iM eR eM row answer).mp run
  cases shaped with
  | refused => keeps_row
  | aborted _ payload close _ _ _ =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    exact ⟨rfl, fun _ => .inl rfl⟩

end TcpEffect
