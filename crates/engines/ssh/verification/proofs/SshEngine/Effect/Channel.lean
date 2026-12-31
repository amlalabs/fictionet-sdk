import SshEngine.Effect.Forwards

/-! # The SSH connection service can terminate the transport -/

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

/-- A service message keeps the transport's fields, or ends the connection. -/
inductive Service (s next : engine.Server B W A N M) : Prop where
  | kept (same : Frame s next)
  | ended {mid buf w a reason} (same : Frame s mid)
      (run : engine.Server.disconnect buf w a mid reason = ok next)

theorem Service.keep (act : Service s next) (live : s.closed = false)
    (h : Seen read peer chosen first s outs) : Seen read peer chosen first next outs := by
  cases act with
  | kept same => exact same.keep h
  | ended same run => exact (same.keep h).disconnect ((congrArg View.closed same.1).trans live) run

theorem Service.queue (act : Service s next) :
    next.transport_ready = s.transport_ready ∨ next.closed = true := by
  cases act with
  | kept same => exact .inl (congrArg View.queue same.1)
  | ended _ run => exact .inr (disconnect_closed run)

theorem Frame.service (same : Frame s next) : Service s next := .kept same

theorem Frame.trans {t : engine.Server B W A N M} (one : Frame s t) (two : Frame t next) :
    Frame s next :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

theorem Service.before {t : engine.Server B W A N M} (act : Service t next)
    (same : Frame s t) : Service s next := by
  cases act with
  | kept more => exact .kept (same.trans more)
  | ended more run => exact .ended (same.trans more) run

theorem Service.close {reason}
    (run : engine.Server.disconnect buf w a s reason = ok next) : Service s next :=
  .ended ⟨rfl, rfl, rfl⟩ run

macro "service_cases " h:ident : tactic =>
  `(tactic|
    (local_frame $h
     all_goals try exact Frame.service ⟨rfl, rfl, rfl⟩
     all_goals try exact (Service.close $h).before ⟨rfl, rfl, rfl⟩))

theorem service_receive_data {pos code bytes}
    (h : connection.Server.receive_data buf w a s pos code bytes = ok next) : Service s next := by
  rw [connection.Server.receive_data.eq_def] at h
  service_cases h
  have kept := frame_announce h
  apply Frame.service; exact kept

theorem service_channel_notice {pos reply req}
    (h : connection.Server.channel_notice buf w a s pos reply req = ok next) : Service s next := by
  rw [connection.Server.channel_notice.eq_def] at h
  service_cases h
  have kept := frame_apply_request h
  apply Frame.service; exact kept

theorem service_receive_request_reply {pos accepted}
    (h : connection.Server.receive_request_reply buf w a s pos accepted = ok next) : Service s next := by
  rw [connection.Server.receive_request_reply.eq_def] at h
  service_cases h
  have kept := frame_apply_request h
  apply Frame.service; exact kept

theorem service_receive_open_failure {id reason}
    (h : connection.Server.receive_open_failure buf w a s id reason = ok next) : Service s next := by
  rw [connection.Server.receive_open_failure.eq_def] at h
  service_cases h

  have kept := frame_drop_openings (by assumption)
  apply Frame.service; exact kept

theorem service_receive_confirmation {id who win maxPacket data}
    (h : connection.Server.receive_confirmation buf w a s id who win maxPacket data = ok next) : Service s next := by
  rw [connection.Server.receive_confirmation.eq_def] at h
  service_cases h

  have kept := frame_new_channel (by assumption)
  apply Frame.service; exact kept

theorem service_receive_open {who win maxPacket kind}
    (h : connection.Server.receive_open buf w a s who win maxPacket kind = ok next) : Service s next := by
  rw [connection.Server.receive_open.eq_def] at h
  service_cases h

  all_goals first
    | have kept := frame_open_failure h
      apply Frame.service; exact kept
    | have kept := frame_spend_x11 (by assumption)
      apply Frame.service; exact kept

theorem service_receive_global_reply {success data}
    (h : connection.Server.receive_global_reply buf w a s success data = ok next) : Service s next := by
  rw [connection.Server.receive_global_reply.eq_def] at h
  service_cases h

  all_goals first
    | have kept := frame_drop_newest_remote_forward h
      apply Frame.service; exact kept
    | have kept := frame_remote h
      apply Frame.service; exact kept
    | have kept := frame_drop_newest_remote_forward (by assumption)
      apply Frame.service; exact kept

end SshEngine.StrictRun
