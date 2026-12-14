import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Arrive.TextTaken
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
    (run : arrive.Conn.advance_una iR iM eR eM row ack stamps = ok next) :
    waiter next = waiter row := by
  rw [advance_una_eq] at run
  have kept := TcpLayerArrive.advance_una_inner_waiter iR iM eR eM
    {row with recovery_exit := none} next ack stamps false run
  exact kept

theorem ack_of_syn_waiter {row next : conn.Conn B E} {seq : U32} {window : U16} {ack : U64}
    (run : arrive.Conn.ack_of_syn iR iM eR eM row seq window ack = ok next) :
    waiter next = waiter row := by
  cases (ack_of_syn_effect iR iM eR eM row seq window ack next).mp run with
  | established _ _ _ _ refresh | finWait1 _ _ _ _ refresh | other _ _ _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

theorem update_window_scaled_waiter {row next : conn.Conn B E} {pos ack window : U64}
    (run : arrive.Conn.update_window_scaled iR iM eR eM row pos ack window = ok next) :
    waiter next = waiter row := by
  rw [update_window_scaled_eq] at run
  obtain rfl := Library.ok_inj run
  rw [updateWindowScaled_frame]
  rfl

theorem zwp_acked_waiter {row next : conn.Conn B E}
    (run : alive.Conn.zwp_acked iR iM eR eM row = ok next) : waiter next = waiter row := by
  cases (zwp_acked_effect iR iM eR eM row next).mp run with
  | beforeSyn _ refresh | afterSyn _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

theorem take_window_waiter {row next : conn.Conn B E} {pos una ack window : U64}
    (run : arrive.Conn.take_window iR iM eR eM row pos una ack window = ok next) :
    waiter next = waiter row := by
  cases (take_window_effect iR iM eR eM row pos una ack window next).mp run with
  | matched advance _ _ | shrunk_nonzero advance _ _ _ _ =>
    have kept := update_window_scaled_waiter advance
    exact kept
  | shrunk_zero advance _ _ _ zwp =>
    have kept := update_window_scaled_waiter advance
    exact (zwp_acked_waiter zwp).trans kept

theorem text_taken_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.text_taken iR iM eR eM row = ok next) : waiter next = waiter row := by
  rw [text_taken_eq] at run
  obtain rfl := Library.ok_inj run
  rw [textTaken_frame]
  rfl

theorem enter_time_wait_waiter {row next : conn.Conn B E} {now : U64}
    (run : conn.Conn.enter_time_wait iR iM eR eM row now = ok next) : waiter next = waiter row := by
  rw [conn.Conn.enter_time_wait_eq] at run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  rfl

private theorem arm_fin_wait_2_waiter {row next : conn.Conn B E}
    (run : alive.Conn.arm_fin_wait_2 iR iM eR eM row = ok next) : waiter next = waiter row := by
  rw [arm_fin_wait_2_eq] at run
  obtain rfl := Library.ok_inj run
  unfold armedFinWait2
  split <;> rfl

theorem after_ack_waiter {row next : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM row = ok (step, next)) : waiter next = waiter row := by
  cases (after_ack_effect iR iM eR eM row _).mp run with
  | unchanged => rfl
  | fin_wait_1_idle_on _ _ arm _ idle =>
    have kept := arm_fin_wait_2_waiter arm
    exact (arm_idle_waiter idle).trans kept
  | fin_wait_1_idle_off _ _ arm _ =>
    have kept := arm_fin_wait_2_waiter arm
    exact kept
  | closing _ _ enter => exact enter_time_wait_waiter enter
  | last_ack _ _ close =>
    have kept := close_row_waiter close
    exact kept

#print axioms after_ack_waiter

end TcpEffect
