import Http1Engine.Effect.Http1.RetryQueueClientRead
import Http1Engine.Effect.Http1.RetryQueueServerRead
import Http1Engine.Effect.Http1.Advance
import Http1Engine.Effect.Http1.ReadMessage
import Http1Engine.Effect.Http1.Decoded
import Http1Engine.Effect.Http1.Receive
import Http1Engine.Effect.Http1.GaveUp
import Http1Engine.Effect.Http1.Extra
import Http1Engine.Effect.Http1.Discard
import Http1Engine.Effect.Http1.Tick

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem decoded_retryQueues {ev base} (held : RetryQueues s)
    (run : rules.Http1.decoded aR aM cB hH kK cC s ev base = ok next) :
    RetryQueues next := by
  cases (decoded_iff aR aM cB hH kK cC s next ev base).mp run
  case reqHead =>
    rename_i call
    refine server_head_retryQueues aR aM cB hH kK cC ?_ call
    exact held
  case rejHead =>
    rename_i call
    refine server_rejected_retryQueues aR aM cB hH kK cC ?_ call
    exact held
  case respHead =>
    rename_i call
    refine response_head_retryQueues aR aM cB hH kK cC ?_ call
    exact held
  case rejResp => rename_i call; exact client_rejected_retryQueues aR aM cB hH kK cC held call
  case contentBody =>
    rename_i call
    refine receive_data_retryQueues aR aM cB hH kK cC ?_ call
    exact held
  case endBody =>
    rename_i call
    refine receive_end_retryQueues aR aM cB hH kK cC ?_ call
    exact held
  case brokenBody => rename_i call; exact body_failure_retryQueues aR aM cB hH kK cC held call
  all_goals subst next; exact held

private theorem gave_up_retryQueues (held : RetryQueues s)
    (run : rules.Http1.gave_up aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (gave_up_iff aR aM cB hH kK cC s next).mp run
  case clientHead => rename_i call; exact client_rejected_retryQueues aR aM cB hH kK cC held call
  case clientBody => rename_i call; exact fail_body_retryQueues aR aM cB hH kK cC held call
  all_goals subst next; exact held

private theorem release_segment_retryQueues {whole done} (held : RetryQueues s)
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (done, next)) :
    RetryQueues next := by
  cases http1_release_segment_effect aR aM cB hH kK cC s next whole done run <;>
    subst next <;> exact held

private theorem end_of_stream_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  cases (end_of_stream_iff aR aM cB hH kK cC s (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case ran =>
    rename_i decoded tail
    refine end_of_stream_tail_retryQueues aR aM cB hH kK cC ?_ tail
    cases decoded
    case decEvent =>
      rename_i call
      refine decoded_retryQueues aR aM cB hH kK cC ?_ call
      exact held
    all_goals
      rename_i frame
      rw [frame]
      exact held
  all_goals exact held

private theorem dispatch_read_retryQueues {held at_ decoder event started}
    (queued : RetryQueues s)
    (turn : StepDispatchOutcome aR aM cB hH kK cC s next held at_ decoder event started) :
    RetryQueues next := by
  cases turn with
  | noneStay _ _ eq => subst next; exact queued
  | noneGaveUp _ _ call =>
    refine gave_up_retryQueues aR aM cB hH kK cC ?_ call
    exact queued
  | someEvent _ _ call =>
    refine decoded_retryQueues aR aM cB hH kK cC ?_ call
    exact queued

private theorem read_message_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  cases (read_message_iff aR aM cB hH kK cC s (done, next)).mp run
  case eos => rename_i call; exact end_of_stream_retryQueues aR aM cB hH kK cC held call
  case release => rename_i call; exact release_segment_retryQueues aR aM cB hH kK cC held call
  case extra =>
    rename_i call eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact close_retryQueues aR aM cB hH kK cC held (extra_effect aR aM cB hH kK cC s _ call)
  case stepped | startedServer | startedClient =>
    rename_i turn eq
    have same := (Prod.mk.inj eq).2
    subst next
    refine dispatch_read_retryQueues aR aM cB hH kK cC ?_ turn.disp
    exact held

private theorem receive_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.receive aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  cases (receive_iff aR aM cB hH kK cC s (done, next)).mp run
  case readHead | readBody => rename_i call; exact read_message_retryQueues aR aM cB hH kK cC held call
  case receiveData => rename_i call; exact receive_data_retryQueues aR aM cB hH kK cC held call
  case pausedEos | discardEos => rename_i call; exact end_of_stream_retryQueues aR aM cB hH kK cC held call
  case endedRelease | discardRelease =>
    rename_i call
    exact release_segment_retryQueues aR aM cB hH kK cC held call
  case discardUnread =>
    rename_i call eq
    have same := (Prod.mk.inj eq).2
    subst next
    cases (discard_iff aR aM cB hH kK cC s _).mp call <;>
      rename_i active <;> refine active_retryQueues aR aM cB hH kK cC ?_ active <;> exact held
  case notReadable =>
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact held

private theorem drive_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.drive aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  cases (drive_iff aR aM cB hH kK cC s next done).mp run
  case tick =>
    rename_i tick
    cases (tick_iff aR aM cB hH kK cC s next).mp tick with
    | other _ eq => subst next; exact held
    | body _ _ emit =>
      refine emit_retryQueues aR aM cB hH kK cC ?_ emit
      exact held
  case sendError => rename_i send; exact send_error_retryQueues aR aM cB hH kK cC held send
  case continueNow => rename_i send; exact continue_now_retryQueues aR aM cB hH kK cC held send
  case finishServer => rename_i finish; exact finish_server_retryQueues aR aM cB hH kK cC held finish
  case timeout => rename_i stop; exact stop_retryQueues aR aM cB hH kK cC held stop
  all_goals subst next; exact held

theorem advance_retryQueues {done} (held : RetryQueues s)
    (run : rules.Http1.advance aR aM cB hH kK cC s = ok (done, next)) :
    RetryQueues next := by
  cases (advance_iff aR aM cB hH kK cC s next done).mp run
  case transportFailed => rename_i call _; exact transport_failed_retryQueues aR aM cB hH kK cC held call
  case drove => rename_i call _; exact drive_retryQueues aR aM cB hH kK cC held call
  case received =>
    rename_i drive receive
    exact receive_retryQueues aR aM cB hH kK cC
      (drive_retryQueues aR aM cB hH kK cC held drive) receive
  case deadRelease => rename_i release; exact release_segment_retryQueues aR aM cB hH kK cC held release
  all_goals subst next; exact held

end Http1EnginePorts
