import SshEngine.Effect.Frame

/-! # Channel and service commands preserve the transport history -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


theorem frame_banner {text lang d}
    (h : step.Server.on_banner buf w a s text lang = ok (d, next)) : Frame s next := by
  rw [step.Server.on_banner] at h
  local_frame h
  all_goals
    have kept := frame_hold (by assumption)
    exact kept

theorem frame_answer_open {id yes reason d}
    (h : step.Server.on_answer_open buf w a s id yes reason = ok (d, next)) : Frame s next := by
  rw [step.Server.on_answer_open] at h
  local_frame h
  have kept := frame_new_channel (by assumption)
  exact kept

theorem frame_answer_global {yes port d}
    (h : step.Server.on_answer_global buf w a s yes port = ok (d, next)) : Frame s next := by
  rw [step.Server.on_answer_global] at h
  local_frame h
  all_goals
    have kept := frame_forward_result (by assumption)
    exact kept

theorem frame_answer_request {id yes d}
    (h : step.Server.on_answer_request buf w a s id yes = ok (d, next)) : Frame s next := by
  rw [step.Server.on_answer_request] at h
  local_frame h
  all_goals
    first
    | rename_i choose _ _ _ _ _
      split at choose
    | rename_i choose
      split at choose
  all_goals
    first
    | have kept := frame_apply_request (by assumption)
      exact kept
    | cases Result.ok.injEq.mp choose
      exact ⟨rfl, rfl, rfl⟩

theorem frame_open_local {kind d}
    (h : step.Server.on_open_local buf w a s kind = ok (d, next)) : Frame s next := by
  rw [step.Server.on_open_local] at h
  local_frame h
  rename_i spent _ _ _ _ _ _ _ held
  have before := frame_spend_x11 spent
  have after := frame_hold held
  exact ⟨after.1.trans before.1, after.2.1.trans before.2.1, after.2.2.trans before.2.2⟩

theorem frame_global_request {want request d}
    (h : step.Server.on_global_request buf w a s want request = ok (d, next)) : Frame s next := by
  rw [step.Server.on_global_request] at h
  local_frame h
  all_goals
    have kept := frame_hold (by assumption)
    exact kept

theorem frame_channel_request {id want request d}
    (h : step.Server.on_channel_request buf w a s id want request = ok (d, next)) : Frame s next := by
  rw [step.Server.on_channel_request.eq_def] at h
  local_frame h
  all_goals
    have kept := frame_hold (by assumption)
    exact kept

theorem frame_send_data {id code bytes d}
    (h : step.Server.on_send_data buf w a s id code bytes = ok (d, next)) : Frame s next := by
  rw [step.Server.on_send_data] at h
  local_frame h
  all_goals
    have kept := frame_hold (by assumption)
    exact kept

theorem frame_on_close_channel {id d}
    (h : step.Server.on_close_channel buf w a s id = ok (d, next)) : Frame s next := by
  rw [step.Server.on_close_channel] at h
  local_frame h
  rename_i close
  exact frame_close_channel close

theorem frame_grant_window {id n d}
    (h : step.Server.on_grant_window buf w a s id n = ok (d, next)) : Frame s next := by
  rw [step.Server.on_grant_window] at h
  local_frame h

theorem frame_deliver_eof {id d}
    (h : step.Server.on_deliver_eof buf w a s id = ok (d, next)) : Frame s next := by
  rw [step.Server.on_deliver_eof] at h
  local_frame h

theorem frame_program_exit {id reason d}
    (h : step.Server.on_program_exit buf w a s id reason = ok (d, next)) : Frame s next := by
  rw [step.Server.on_program_exit] at h
  local_frame h
  all_goals
    have kept := frame_hold (by assumption)
    exact kept

theorem frame_close_after_exit {id d}
    (h : step.Server.on_close_after_exit buf w a s id = ok (d, next)) : Frame s next := by
  rw [step.Server.on_close_after_exit] at h
  local_frame h
  rename_i close
  exact frame_close_channel close

theorem frame_retire {id d}
    (h : step.Server.on_retire buf w a s id = ok (d, next)) : Frame s next := by
  rw [step.Server.on_retire] at h
  local_frame h
  rename_i recyc _ _ _
  split at recyc
  · cases Result.ok.injEq.mp recyc
    exact ⟨rfl, rfl, rfl⟩
  · have kept := frame_recycle recyc
    exact kept

end SshEngine.StrictRun
