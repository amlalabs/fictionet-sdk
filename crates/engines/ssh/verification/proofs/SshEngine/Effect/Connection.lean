import SshEngine.Effect.Channel

/-! # Dispatching connection service messages -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.StrictRun

variable {B W A N M : Type}
variable {read : B → Slice U8} {peer own msg : types.KexInit B}
  {chosen first : Option (types.KexInit B)} {sent outs xs : List (types.Msg B N)}
  {s next : engine.Server B W A N M} {buf : world.Bytes B} {w : world.World W B N M}
  {a : world.Accounts A B}


theorem service_receive_channel {pos m}
    (h : connection.Server.receive_channel buf w a s pos m = ok next) : Service s next := by
  rw [connection.Server.receive_channel.eq_def] at h
  service_cases h

  all_goals first
    | exact (service_receive_data h).before ⟨rfl, rfl, rfl⟩
    | exact (service_channel_notice h).before ⟨rfl, rfl, rfl⟩
    | exact (service_receive_request_reply h).before ⟨rfl, rfl, rfl⟩
    | have kept := frame_receive_close h
      apply Frame.service
      exact kept
    | have kept := frame_announce h
      apply Frame.service
      exact kept
    | have kept := frame_queue_channel_request h
      apply Frame.service
      exact kept

theorem service_connection_message {m}
    (h : connection.Server.connection_message buf w a s m = ok next) : Service s next := by
  rw [connection.Server.connection_message.eq_def] at h
  service_cases h

  all_goals first
    | exact service_receive_channel h
    | exact service_receive_confirmation h
    | exact service_receive_open h
    | exact service_receive_open_failure h
    | exact service_receive_global_reply h
    | exact (frame_queue_global h).service

end SshEngine.StrictRun
