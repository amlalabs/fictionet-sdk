import TcpLayer.Effect.Ring.Consume
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Arrive.CloseRow
import TcpLayer.Effect.User.SendRefusal
import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.User.Consume
import TcpLayer.Effect.User.ConsumeCold
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.User.Abort
import TcpLayer.Effect.User.Release

/-! # The row calls of the host API keep the row's waiter

`TcpEffect.waiter` is a row's generation, its IPv6 resolution marker
(`incarnation.wait_v6`) and whether its application released it. SEND, RECEIVE,
CLOSE and ABORT keep them, except that a call that closes the row ends its wait
(`Conn::close_row`). A release also marks the row released. A RECEIVE alone moves the start of the
receive ring up. -/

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

/-- A SEND is refused in LISTEN. -/
private theorem past_listen_of_send {row : conn.Conn B E} (taken : user.Conn.send_refusal row = ok none) :
    row.incarnation.state ≠ .Listen := fun listening => by
  rw [send_refusal_eq] at taken
  have none_ := Library.ok_inj taken
  simp only [sendRefusal, listening] at none_
  split at none_ <;> cases none_

theorem send_written_urgent_marker {row : conn.Conn B E} {count : Usize} {urgent : Bool}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) :
    answer.2.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  cases (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run
  case takenUrgent refresh =>
    exact congrArg (·.1.2.1) (refresh_cold_mask_named refresh)
  all_goals rfl

theorem send_written_urgent_keeps_waiter {row : conn.Conn B E} {count : Usize} {urgent : Bool}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.send_written_urgent iR iM eR eM row count urgent = ok answer) :
    Keeps answer.2 row := by
  have shaped := (send_written_urgent_effect iR iM eR eM row count urgent answer).mp run
  cases shaped
  case taken past _ _ _ _ =>
    exact .of_same rfl rfl rfl id (fun listening => (past_listen_of_send past listening).elim) (le_refl _)
  case takenUrgent past _ _ _ _ _ refresh =>
    exact (refresh_cold_mask_keeps_waiter refresh).trans
      (Keeps.of_same rfl rfl rfl id (fun listening => (past_listen_of_send past listening).elim) (le_refl _))
  all_goals keeps_row

theorem consume_cold_keeps_waiter {row out : conn.Conn B E}
    (run : user.Conn.consume_cold iR iM eR eM row = ok out) : Keeps out row := by
  have shaped := (consume_cold_effect iR iM eR eM row out).mp run
  cases shaped
  case past =>
    rename_i refresh
    exact (refresh_cold_mask_keeps_waiter refresh).trans (.refl _)
  case before => keeps_row

theorem consume_marker {row out : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume iR iM eR eM row count = ok out) :
    out.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  cases (conn_consume_effect iR iM eR eM row count out).mp run with
  | @consumed trimmed remembered _ _ _ _ remember _ _ update =>
    have prior : remembered.incarnation.wait_v6 = row.incarnation.wait_v6 := by
      unfold consumeRemember at remember
      simp only [lift, bind_ok] at remember
      split at remember
      · cases (consume_cold_effect iR iM eR eM _ _).mp remember
        case past refresh => exact congrArg (·.1.2.1) (refresh_cold_mask_named refresh)
        case before => rfl
      · obtain rfl := Library.ok_inj remember
        rfl
    unfold consumeWindowUpdate at update
    obtain ⟨⟨_, _⟩, _, update⟩ := Library.bind_ok_inv update
    simp only [uncurry_apply_pair] at update
    repeat' (first
      | (obtain rfl := Library.ok_inj update; exact prior)
      | (split at update)
      | (obtain ⟨_, _, update⟩ := Library.bind_ok_inv update))

/-- A read of a row with nothing unread leaves nothing unread. -/
private theorem consumeTrim_empty {row : conn.Conn B E} {count : Usize} {trimmed : ring.Ring B}
    (run : consumeTrim iR iM row count = ok trimmed) (empty : row.recv_buffer.len = 0#usize) :
    trimmed.len = 0#usize := by
  unfold consumeTrim at run
  split at run
  · rw [ring_clear_eq] at run
    obtain rfl := Library.ok_inj run
    rfl
  · have none_ {left : Usize} (rest : row.recv_buffer.len - upTo count row.recv_buffer.len = ok left) :
        left = 0#usize := by
      have less := Library.sub_val rest
      rw [empty] at less
      have zero : (0#usize).val = 0 := rfl
      exact UScalar.eq_of_val_eq (by omega)
    cases (consume_effect iR iM _ _ _).mp run with
    | around rest _ _ _ => exact none_ rest
    | bare rest _ => exact none_ rest

private theorem consumeTrim_start {row : conn.Conn B E} {count : Usize} {trimmed : ring.Ring B}
    (run : consumeTrim iR iM row count = ok trimmed) :
    trimmed.start.val ≤ row.recv_buffer.start.val + count.val := by
  unfold consumeTrim at run
  split at run
  · rw [ring_clear_eq] at run
    obtain rfl := Library.ok_inj run
    exact Nat.zero_le _
  · exact consume_start run

/-- A RECEIVE keeps who holds the row, and moves the start of the receive ring up by no more than it takes. -/
theorem consume_keeps_waiter {row out : conn.Conn B E} {count : Usize}
    (run : user.Conn.consume iR iM eR eM row count = ok out) :
    ∃ start : Usize, start.val ≤ row.recv_buffer.start.val + count.val ∧
      Keeps out { row with recv_buffer.start := start } := by
  have shaped := (conn_consume_effect iR iM eR eM row count out).mp run
  cases shaped with
  | @consumed trimmed remembered _ _ _ trim remember _ _ update =>
    refine ⟨trimmed.start, consumeTrim_start trim, ?_⟩
    have kept : Keeps remembered { row with recv_buffer.start := trimmed.start } := by
      have first : Keeps { row with recv_buffer := trimmed } { row with recv_buffer.start := trimmed.start } :=
        .of_same rfl rfl rfl (consumeTrim_empty (row := row) trim) (fun _ => id) (le_refl _)
      unfold consumeRemember at remember
      simp only [lift, bind_ok] at remember
      split at remember
      · exact (consume_cold_keeps_waiter remember).trans first
      · obtain rfl := Library.ok_inj remember
        exact first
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

private theorem close_prepared_keeps {row out : conn.Conn B E}
    (run : closePrepared iR iM eR eM row = ok out) :
    Keeps out row ∧ (out.incarnation.state ≠ .Closed → out.incarnation.wait_v6 = row.incarnation.wait_v6) := by
  have shut := close_prepared_shut run
  cases state : row.incarnation.state with
  | Listen =>
    simp only [closePrepared, state] at run
    refine ⟨close_row_waiter run, ?_⟩
    rw [close_row_eq] at run
    obtain rfl := Library.ok_inj run
    exact nofun
  | SynSent =>
    simp only [closePrepared, state] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    refine ⟨close_row_of run rfl rfl rfl, ?_⟩
    rw [close_row_eq] at run
    obtain rfl := Library.ok_inj run
    exact nofun
  | SynReceived | Established =>
    simp only [closePrepared, state, finQueued, TcpLayerIdleOn.idle_on_eq, bind_ok] at run
    split at run
    · rw [arm_idle_eq] at run
      obtain rfl := Library.ok_inj run
      exact ⟨.of_open rfl (by rw [state]; nofun) nofun (fun _ => shut) nofun (by simp_all [Synchronized, received, SynAnswered])
        (fun _ => by rw [state]; exact ⟨nofun, nofun⟩)
        (dial := by first | exact .of_same state.symm rfl | keeps_dial), fun _ => rfl⟩
    · obtain rfl := Library.ok_inj run
      exact ⟨.of_open rfl (by rw [state]; nofun) nofun (fun _ => shut) nofun (by simp_all [Synchronized, received, SynAnswered])
        (fun _ => by rw [state]; exact ⟨nofun, nofun⟩)
        (dial := by first | exact .of_same state.symm rfl | keeps_dial), fun _ => rfl⟩
  | _ =>
    simp only [closePrepared, state] at run
    obtain rfl := Library.ok_inj run
    exact ⟨.of_state rfl rfl (fun _ => shut) id (fun _ => id) (le_refl _), fun _ => rfl⟩

private theorem close_marked_keeps (row : conn.Conn B E) (unsent : U64) :
    Keeps (closeMarked row unsent) row := by
  unfold closeMarked
  split <;> keeps_row

theorem close_waiter_frame {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.close iR iM eR eM row = ok answer) :
    Keeps answer.2 row ∧ (answer.2.incarnation.state ≠ .Closed →
      answer.2.incarnation.wait_v6 = row.incarnation.wait_v6) := by
  have shaped := (close_effect iR iM eR eM row answer).mp run
  cases shaped with
  | refused => exact ⟨.refl _, fun _ => rfl⟩
  | closed _ prepared _ =>
    obtain ⟨kept, marker⟩ := close_prepared_keeps prepared
    refine ⟨(close_marked_keeps _ _).trans kept, ?_⟩
    unfold closeMarked
    split <;> exact marker

theorem close_keeps_waiter {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.close iR iM eR eM row = ok answer) : Keeps answer.2 row :=
  (close_waiter_frame run).1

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

/-- A release leaves the row released, and else holds it as a CLOSE does. -/
theorem release_application_waiter_frame {row out : conn.Conn B E} {now : U64}
    (run : user.Conn.release_application iR iM eR eM row now = ok out) :
    out.orphaned = true ∧ Keeps { out with orphaned := row.orphaned } row ∧
      (out.incarnation.state ≠ .Closed → out.incarnation.wait_v6 = row.incarnation.wait_v6) := by
  rw [release_application_eq] at run
  split at run
  · rename_i released
    obtain rfl := Library.ok_inj run
    exact ⟨released, .refl _, fun _ => rfl⟩
  · obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, closed⟩, close, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    obtain ⟨kept, marker⟩ := close_waiter_frame close
    have owner : closed.orphaned = row.orphaned := kept.orphaned
    have same : (releasedRow closed).orphaned = true ∧
        holder { releasedRow closed with orphaned := row.orphaned } = holder closed := by
      rw [← owner]
      unfold releasedRow armedFinWait2
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, rfl⟩
    refine ⟨same.1, ?_, ?_⟩
    · show HolderKept (holder _) (holder row)
      rw [same.2]
      exact kept
    · have shape := congrArg (fun data : Holder => (data.2.1, data.1.2.1)) same.2
      change ((releasedRow closed).incarnation.state, (releasedRow closed).incarnation.wait_v6) =
        (closed.incarnation.state, closed.incarnation.wait_v6) at shape
      rw [(Prod.mk.inj shape).1, (Prod.mk.inj shape).2]
      exact marker

theorem release_application_waiter {row out : conn.Conn B E} {now : U64}
    (run : user.Conn.release_application iR iM eR eM row now = ok out) :
    out.orphaned = true ∧ Keeps { out with orphaned := row.orphaned } row :=
  let frame := release_application_waiter_frame run
  ⟨frame.1, frame.2.1⟩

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

/-- The reset that an ABORT leaves owed is that of the connection it ends. -/
private theorem abort_prepared_reset {row : conn.Conn B E} {agreed : conn.Agreed} {send : conn.Sending}
    {settings : conn.Settings} {reset : conn.Reset}
    (run : abortPayload iR iM eR eM row = ok (agreed, send, settings, reset)) (ends : conn.Ends)
    (owed : resetEnds reset = some ends) :
    resetEnds row.reset = some ends ∨ Paired row.incarnation.state ∧ ends = row.incarnation.ends := by
  unfold abortPayload at run
  split at run
  · rename_i sends
    obtain ⟨queued, queue, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    refine .inr ⟨⟨fun state => ?_, fun state => ?_⟩, Option.some.inj (owed.symm.trans (queue_active_reset_frame queue).2)⟩ <;>
      cases state ▸ sends
  · cases Library.ok_inj run
    exact .inl owed

theorem abort_keeps_waiter {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.abort iR iM eR eM row = ok answer) : Keeps answer.2 row := by
  have shaped := (abort_effect iR iM eR eM row answer).mp run
  cases shaped with
  | refused => keeps_row
  | aborted _ payload close _ clear _ =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    rw [ring_clear_eq] at clear
    obtain rfl := Library.ok_inj clear
    obtain rfl := abortPayload_send payload
    exact .of_closed rfl rfl rfl rfl (fun _ => rfl) (reset := abort_prepared_reset payload)

/-- ABORT can leave its marker only on the original row. -/
theorem abort_marker {row : conn.Conn B E}
    {answer : core.result.Result Unit user.CallError × conn.Conn B E}
    (run : user.Conn.abort iR iM eR eM row = ok answer) :
    answer.2.incarnation.state ≠ .Closed → answer.2.incarnation.wait_v6 = row.incarnation.wait_v6 := by
  cases (abort_effect iR iM eR eM row answer).mp run with
  | refused => exact fun _ => rfl
  | aborted _ _ close _ clear _ =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    rw [ring_clear_eq] at clear
    obtain rfl := Library.ok_inj clear
    exact nofun

/-- A tick taken because TIME-WAIT is due closes the row. -/
theorem due_time_wait_tick_closed {row out : conn.Conn B E} {now : U64}
    (due : conn.Conn.time_wait_due iR iM eR eM row now = ok true)
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    out.incarnation.state = .Closed := by
  have read : conn.Conn.time_wait_due iR iM eR eM (tickClocked row now) now = ok true := due
  cases tick_to_run iR iM eR eM run with
  | quiet tw _ | fin_wait_2_deleted tw _ _ _ | idle_closed tw _ _ _ | timers tw _ _ _ _ _ =>
    rw [read] at tw
    have impossible : true = false := Library.ok_inj tw
    cases impossible
  | time_wait_close _ _ close =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    rfl

/-- An ABORT that is taken closes the row and flushes what it has unread. -/
theorem abort_closed {row next : conn.Conn B E} {done : Unit}
    (run : user.Conn.abort iR iM eR eM row = ok (.Ok done, next)) :
    next.incarnation.state = .Closed ∧ next.recv_buffer.len = 0#usize := by
  cases (abort_effect iR iM eR eM row _).mp run with
  | aborted _ _ close _ clear _ =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    rw [ring_clear_eq] at clear
    obtain rfl := Library.ok_inj clear
    exact ⟨rfl, rfl⟩

end TcpEffect
