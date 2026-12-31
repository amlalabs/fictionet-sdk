import SshEngine.Effect.Flush

/-! # Authentication replies are held for service traffic -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


open ReceiveBufferProofs (bind_ok_inv)

theorem Frame.then_keep {mid : engine.Server B W A N M}
    (before : Frame s mid) (after : Frame mid next) : Frame s next :=
  ⟨after.1.trans before.1, after.2.1.trans before.2.1, after.2.2.trans before.2.2⟩

theorem frame_begin_request {user service}
    (h : auth.Server.begin_request buf w a s user service = ok next) : Frame s next := by
  rw [auth.Server.begin_request.eq_def] at h
  local_frame h

theorem frame_auth_reply {m continuation}
    (h : auth.Server.auth_reply buf w a s m continuation = ok next) : Frame s next := by
  rw [auth.Server.auth_reply.eq_def] at h
  local_frame h

  have kept := frame_hold h
  exact kept

theorem frame_auth_result {method good}
    (h : auth.Server.auth_result buf w a s method good = ok next) : Frame s next := by
  rw [auth.Server.auth_result.eq_def] at h
  obtain ⟨mid, adjust, call⟩ := bind_ok_inv h
  have kept : Frame s mid := by local_frame adjust
  apply kept.then_keep
  local_frame call
  all_goals exact frame_auth_reply call

macro "auth_frame " h:ident : tactic =>
  `(tactic|
    first
      | have kept := frame_auth_reply $h
        exact kept
      | have kept := frame_auth_result $h
        exact kept)

theorem frame_password {pass}
    (h : auth.Server.password buf w a s pass = ok next) : Frame s next := by
  rw [auth.Server.password.eq_def] at h
  local_frame h
  all_goals auth_frame h

theorem frame_password_change {old newPass}
    (h : auth.Server.password_change buf w a s old newPass = ok next) : Frame s next := by
  rw [auth.Server.password_change.eq_def] at h
  local_frame h
  all_goals auth_frame h

theorem frame_key_result {method key good}
    (h : auth.Server.key_result buf w a s method key good = ok next) : Frame s next := by
  rw [auth.Server.key_result.eq_def] at h
  obtain ⟨mid, record, call⟩ := bind_ok_inv h
  have kept : Frame s mid := by local_frame record
  exact kept.then_keep (frame_auth_result call)

theorem frame_authenticate_method {user service method}
    (h : auth.Server.authenticate_method buf w a s user service method = ok next) : Frame s next := by
  rw [auth.Server.authenticate_method.eq_def] at h
  local_frame h

  all_goals first
    | auth_frame h | exact frame_password h | exact frame_password_change h
    | exact frame_key_result h

theorem frame_authenticate {request}
    (h : auth.Server.authenticate buf w a s request = ok next) : Frame s next := by
  rw [auth.Server.authenticate.eq_def] at h
  obtain ⟨mid, begin, call⟩ := bind_ok_inv h
  apply (frame_begin_request begin).then_keep
  local_frame call
  all_goals first | exact frame_authenticate_method call | exact frame_auth_result call

end SshEngine.StrictRun
