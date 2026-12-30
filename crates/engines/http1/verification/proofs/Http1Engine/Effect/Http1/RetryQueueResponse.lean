import Http1Engine.Effect.Http1.RetryQueueBody
import Http1Engine.Effect.Http1.Respond
import Http1Engine.Effect.Http1.SendError
import Http1Engine.Effect.Http1.DropOldest
import Http1Engine.Effect.Http1.ResumeAfterConnect
import Http1Engine.Effect.Http1.StartResponse

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem drop_oldest_retryQueues (held : RetryQueues s)
    (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  cases (drop_oldest_iff aR aM cB hH kK cC s next).mp run <;> subst next <;> exact held

theorem resume_after_connect_retryQueues {connect} (held : RetryQueues s)
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    RetryQueues next := by
  rw [resume_after_connect_eq, ok_eq_ok] at run
  subst next
  cases s.read <;> cases connect <;> cases s.rules.stop_requests <;> exact held

theorem start_response_retryQueues {number cl kind ca bytes} (held : RetryQueues s)
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    RetryQueues next := by
  cases (start_response_iff aR aM cB hH kK cC s next number cl kind ca bytes).mp run with
  | emptyClose _ _ _ active _ send _ half finish =>
    have before := active_retryQueues aR aM cB hH kK cC held active
    refine finish_closure_retryQueues aR aM cB hH kK cC ?_ finish
    refine half_close_retryQueues aR aM cB hH kK cC ?_ half
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    exact before
  | emptyKeep _ active _ send _ =>
    exact send_retryQueues aR aM cB hH kK cC
      (active_retryQueues aR aM cB hH kK cC held active) send
  | body _ _ _ active send _ _ eq =>
    have before := active_retryQueues aR aM cB hH kK cC held active
    have sent := send_retryQueues aR aM cB hH kK cC (by cases cl <;> exact before) send
    subst next
    exact sent

theorem continue_now_retryQueues {exchange} (held : RetryQueues s)
    (run : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok next) :
    RetryQueues next := by
  cases (continue_now_iff aR aM cB hH kK cC s next exchange).mp run
  case sent =>
    rename_i active send
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    refine active_retryQueues aR aM cB hH kK cC ?_ active
    exact held
  all_goals subst next; exact held

theorem encode_response_retryQueues {head response room cl out} (held : RetryQueues s)
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl =
      ok (out, next)) : RetryQueues next := by
  have tailKeeps {octets buffer e outSlice}
      (tail : EncodeResponseTail aR aM cB hH kK cC s octets response cl buffer e outSlice
        (out, next)) : RetryQueues next := by
    cases tail <;> rename_i eq <;>
      have same := (Prod.mk.inj eq).2 <;> subst next <;> exact held
  cases (encode_response_iff aR aM cB hH kK cC s head response room cl (out, next)).mp run
  case closeFieldOk => rename_i tail; exact tailKeeps tail
  case noCloseField => rename_i tail; exact tailKeeps tail
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact held

private theorem server_upgrade_retryQueues {facts head response room done} (held : RetryQueues s)
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room =
      ok (done, next)) : RetryQueues next := by
  cases (server_upgrade_iff aR aM cB hH kK cC s facts head response room (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case encodeNone =>
    rename_i encode
    exact encode_response_retryQueues aR aM cB hH kK cC held encode
  case sent =>
    rename_i encode _ _ drop send _ _ _ hand
    have before := encode_response_retryQueues aR aM cB hH kK cC held encode
    refine hand_over_retryQueues aR aM cB hH kK cC ?_ hand
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    refine drop_oldest_retryQueues aR aM cB hH kK cC ?_ drop
    exact before
  all_goals exact held

private theorem server_tunnel_retryQueues {head response room done} (held : RetryQueues s)
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room =
      ok (done, next)) : RetryQueues next := by
  cases (server_tunnel_iff aR aM cB hH kK cC s head response room (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case encodeNone =>
    rename_i encode
    exact encode_response_retryQueues aR aM cB hH kK cC held encode
  case sent =>
    rename_i encode _ _ drop send _ _ _ hand
    have before := encode_response_retryQueues aR aM cB hH kK cC held encode
    refine hand_over_retryQueues aR aM cB hH kK cC ?_ hand
    refine send_retryQueues aR aM cB hH kK cC ?_ send
    refine drop_oldest_retryQueues aR aM cB hH kK cC ?_ drop
    exact before
  all_goals exact held

private theorem server_interim_retryQueues {exchange facts head response room done}
    (held : RetryQueues s)
    (run : rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room =
      ok (done, next)) : RetryQueues next := by
  have sendInterim {mid queued timed out after} {condition : Bool}
      (encode : rules.Http1.encode_response aR aM cB hH kK cC s head { response with kind := .None } room facts.connection.close =
        ok (some out, mid))
      (continued : (if condition then rules.Http1.continue_now aR aM cB hH kK cC mid exchange
        else ok mid) = ok queued)
      {r} (active : rules.Http1.active aR aM cB hH kK cC { queued with rules := r } = ok timed)
      (send : rules.Http1.send aR aM cB hH kK cC timed (Wire.Octets out false) = ok after) :
      RetryQueues after := by
    have before := encode_response_retryQueues aR aM cB hH kK cC held encode
    have continuedQueues : RetryQueues queued := by
      split at continued
      · exact continue_now_retryQueues aR aM cB hH kK cC before continued
      · rw [← ok_eq_ok.mp continued]
        exact before
    exact send_retryQueues aR aM cB hH kK cC
      (active_retryQueues aR aM cB hH kK cC (by exact continuedQueues) active) send
  cases (server_interim_iff aR aM cB hH kK cC s exchange facts head response room (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case encodeNone =>
    rename_i encode
    exact encode_response_retryQueues aR aM cB hH kK cC held encode
  case sentClose =>
    rename_i encode continued _ active send _ half finish
    refine finish_closure_retryQueues aR aM cB hH kK cC ?_ finish
    refine half_close_retryQueues aR aM cB hH kK cC ?_ half
    exact sendInterim (condition := exchange.expect.continue_due && (response.status != 100#u16))
      encode continued active send
  case sentKeep =>
    rename_i encode continued _ active send _
    exact sendInterim (condition := exchange.expect.continue_due && (response.status != 100#u16))
      encode continued active send
  all_goals exact held

private theorem server_final_retryQueues {exchange facts head response room drain done}
    (held : RetryQueues s)
    (run : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain =
      ok (done, next)) : RetryQueues next := by
  cases (server_final_iff aR aM cB hH kK cC s exchange facts head response room drain (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case encodeNone =>
    rename_i encode
    exact encode_response_retryQueues aR aM cB hH kK cC held encode
  case sent =>
    rename_i encode _ _ resume drop start
    have before := encode_response_retryQueues aR aM cB hH kK cC held encode
    refine start_response_retryQueues aR aM cB hH kK cC ?_ start
    refine drop_oldest_retryQueues aR aM cB hH kK cC ?_ drop
    refine resume_after_connect_retryQueues aR aM cB hH kK cC ?_ resume
    exact before
  all_goals exact held

theorem respond_retryQueues {head response room drain done} (held : RetryQueues s)
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done, next)) :
    RetryQueues next := by
  cases (respond_iff aR aM cB hH kK cC s head response room drain (done, next)).mp run
  case upgrade => rename_i call; exact server_upgrade_retryQueues aR aM cB hH kK cC held call
  case tunnel => rename_i call; exact server_tunnel_retryQueues aR aM cB hH kK cC held call
  case interim => rename_i call; exact server_interim_retryQueues aR aM cB hH kK cC held call
  case final => rename_i call; exact server_final_retryQueues aR aM cB hH kK cC held call
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
    exact held

theorem send_error_retryQueues {exchange} (held : RetryQueues s)
    (run : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok next) : RetryQueues next := by
  cases (send_error_iff aR aM cB hH kK cC s next exchange).mp run
  case encodeNone close =>
    refine close_retryQueues aR aM cB hH kK cC ?_ close
    exact held
  case commit =>
    rename_i first _ _ _ _ _ _ _ _ _ prefixRun _ _ resume drop start
    have queued : RetryQueues first := by
      split at prefixRun
      · rw [← ok_eq_ok.mp prefixRun]
        exact held
      · refine send_retryQueues aR aM cB hH kK cC ?_ prefixRun
        exact held
    refine start_response_retryQueues aR aM cB hH kK cC ?_ start
    refine drop_oldest_retryQueues aR aM cB hH kK cC ?_ drop
    refine resume_after_connect_retryQueues aR aM cB hH kK cC ?_ resume
    exact queued
  all_goals subst next; exact held

end Http1EnginePorts
