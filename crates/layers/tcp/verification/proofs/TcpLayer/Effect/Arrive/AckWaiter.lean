import TcpLayer.Effect.Arrive.FrameKeeps
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.TextTaken
import TcpLayer.Effect.Arrive.UpdateWindowScaled
import TcpLayer.Effect.Conn.EnterTimeWait
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Lemmas.Arrive.UnaStepReceiveStorage

/-! The row updates of acknowledgment processing keep its resolution waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem advance_una_waiter {row next : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una iR iM eR eM row ack stamps = ok next)
    (moved : row.incarnation.send.una.val ≤ ack.val) : Keeps next row := by
  rw [advance_una_eq] at run
  have kept := advance_una_inner_keeps run moved
  exact kept

/-- The fast path takes an acknowledgment above SND.UNA only. -/
theorem advance_una_taken {row next : conn.Conn B E} {ack max : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una iR iM eR eM row ack stamps = ok next)
    (taken : (decide (row.incarnation.send.una < ack) && decide (ack ≤ max)) = true := by assumption) : Keeps next row := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at taken
  exact advance_una_waiter run (Nat.le_of_lt taken.1)

theorem ack_of_syn_waiter {row next : conn.Conn B E} {seq : U32} {offered : U64} {ack : U64}
    (run : arrive.Conn.ack_of_syn iR iM eR eM row seq offered ack = ok next) :
    Keeps next row := by
  cases (ack_of_syn_effect iR iM eR eM row seq offered ack next).mp run with
  | established state _ _ refresh | finWait1 state _ _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept.trans (Keeps.of_synced rfl (by rw [state]; exact ⟨nofun, nofun⟩) ⟨nofun, nofun, nofun, nofun⟩
      rfl (le_refl _))
  | other _ _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

theorem record_window_waiter {row next : conn.Conn B E} {pos ack window : U64}
    (run : arrive.Conn.record_window iR iM eR eM row pos ack window = ok next) :
    Keeps next row := by
  rw [record_window_eq] at run
  obtain rfl := Library.ok_inj run
  rw [recordWindow_frame]
  keeps_row

theorem zwp_acked_waiter {row next : conn.Conn B E}
    (run : alive.Conn.zwp_acked iR iM eR eM row = ok next) : Keeps next row := by
  cases (zwp_acked_effect iR iM eR eM row next).mp run with
  | beforeSyn _ refresh | afterSyn _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

theorem start_wait_waiter {row next : conn.Conn B E}
    (wait : next = waitedRow row) : Keeps next row := by
  subst wait
  keeps_row

/-- `start_wait_waiter` of the translated call. -/
theorem start_wait_run_waiter {row next : conn.Conn B E}
    (run : output.Conn.start_wait iR iM eR eM row = ok next) : Keeps next row :=
  start_wait_waiter ((start_wait_effect iR iM eR eM row next).mp run)

theorem update_window_scaled_waiter {row next : conn.Conn B E} {pos ack window : U64}
    (run : arrive.Conn.update_window_scaled iR iM eR eM row pos ack window = ok next) : Keeps next row := by
  rw [update_window_scaled_eq] at run
  obtain rfl := Library.ok_inj run
  exact (start_wait_waiter rfl).trans
    (record_window_waiter (record_window_eq iR iM eR eM row pos ack window))

theorem take_window_waiter {row next : conn.Conn B E} {pos una ack window : U64}
    (run : arrive.Conn.take_window iR iM eR eM row pos una ack window = ok next) :
    Keeps next row := by
  obtain ⟨taken, wait⟩ := (take_window_effect iR iM eR eM row pos una ack window next).mp run
  refine (start_wait_waiter wait).trans ?_
  cases taken with
  | matched advance _ _ | shrunk_nonzero advance _ _ _ _ =>
    have kept := record_window_waiter advance
    exact kept
  | shrunk_zero advance _ _ _ zwp =>
    have kept := record_window_waiter advance
    exact (zwp_acked_waiter zwp).trans kept

theorem text_taken_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.text_taken iR iM eR eM row = ok next) : Keeps next row := by
  rw [text_taken_eq] at run
  obtain rfl := Library.ok_inj run
  rw [textTaken_frame]
  keeps_row

theorem enter_time_wait_waiter {row next : conn.Conn B E} {now : U64}
    (run : conn.Conn.enter_time_wait iR iM eR eM row now = ok next)
    (live : Paired row.incarnation.state) : Keeps next row := by
  rw [conn.Conn.enter_time_wait_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact .of_synced rfl live ⟨nofun, nofun, nofun, nofun⟩ rfl (le_refl _)

private theorem arm_fin_wait_2_waiter {row next : conn.Conn B E}
    (run : alive.Conn.arm_fin_wait_2 iR iM eR eM row = ok next) : Keeps next row := by
  rw [arm_fin_wait_2_eq] at run
  obtain rfl := Library.ok_inj run
  unfold armedFinWait2
  split <;> keeps_row

theorem after_ack_waiter {row next : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM row = ok (step, next)) : Keeps next row := by
  cases (after_ack_effect iR iM eR eM row _).mp run with
  | unchanged => keeps_row
  | fin_wait_1_idle_on _ state arm _ idle =>
    have kept := (arm_fin_wait_2_waiter arm).trans
      (Keeps.of_synced (row := row) rfl (by rw [state]; exact ⟨nofun, nofun⟩) ⟨nofun, nofun, nofun, nofun⟩
        rfl (le_refl _))
    exact (arm_idle_waiter idle).trans kept
  | fin_wait_1_idle_off _ state arm _ =>
    have kept := (arm_fin_wait_2_waiter arm).trans
      (Keeps.of_synced (row := row) rfl (by rw [state]; exact ⟨nofun, nofun⟩) ⟨nofun, nofun, nofun, nofun⟩
        rfl (le_refl _))
    exact kept
  | closing _ state enter => exact enter_time_wait_waiter enter (by rw [state]; exact ⟨nofun, nofun⟩)
  | last_ack _ _ close => exact close_row_of close rfl rfl rfl

#print axioms after_ack_waiter

end TcpEffect
