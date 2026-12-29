import Http1Engine.Effect.Http1.RetryQueueBody
import Http1Engine.Effect.Http1.ReceiveData
import Http1Engine.Effect.Http1.ReceiveEnd
import Http1Engine.Effect.Http1.BodyFailure
import Http1Engine.Effect.Http1.EndOfStream
import Http1Engine.Effect.Http1.FinishReceive
import Http1Engine.Effect.Http1.FailBody
import Http1Engine.Effect.Http1.ClientEof

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem receive_data_retryQueues {rd done} (held : RetryQueues s)
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (done, next)) :
    RetryQueues next := by
  cases (receive_data_iff aR aM cB hH kK cC s rd (done, next)).mp run
  all_goals
    rename_i eq
    have same := (Prod.mk.inj eq).2
    subst next
  case discarded =>
    rename_i active
    refine active_retryQueues aR aM cB hH kK cC ?_ active
    exact held
  case delivered =>
    rename_i active emit
    refine emit_retryQueues aR aM cB hH kK cC ?_ emit
    refine active_retryQueues aR aM cB hH kK cC ?_ active
    exact held
  all_goals exact held

private theorem emit_unless_retryQueues {skip : Bool} {event} (held : RetryQueues s)
    (run : (if skip then ok s else rules.Http1.emit aR aM cB hH kK cC s event) = ok next) :
    RetryQueues next := by
  split at run
  · rw [← ok_eq_ok.mp run]
    exact held
  · exact emit_retryQueues aR aM cB hH kK cC held run

theorem finish_receive_retryQueues {rd trailers} (held : RetryQueues s)
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok next) :
    RetryQueues next := by
  cases (finish_receive_iff aR aM cB hH kK cC s next rd trailers).mp run
  case server => rename_i emit; refine emit_unless_retryQueues aR aM cB hH kK cC ?_ emit; exact held
  case clientHead => rename_i emit; refine emit_unless_retryQueues aR aM cB hH kK cC ?_ emit; exact held
  case clientClose =>
    rename_i emit close
    refine close_retryQueues aR aM cB hH kK cC ?_ close
    refine emit_unless_retryQueues aR aM cB hH kK cC ?_ emit
    exact held

theorem receive_end_retryQueues {rd} (held : RetryQueues s)
    (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) : RetryQueues next := by
  obtain ⟨turn⟩ := (receive_end_iff aR aM cB hH kK cC s next rd).mp run
  exact finish_receive_retryQueues aR aM cB hH kK cC
    (active_retryQueues aR aM cB hH kK cC held turn.hact) turn.hfr

theorem fail_body_retryQueues {rd reason status} (held : RetryQueues s)
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    RetryQueues next := by
  cases (fail_body_iff aR aM cB hH kK cC s next rd reason status).mp run
  case server =>
    rename_i emit
    refine emit_retryQueues aR aM cB hH kK cC ?_ emit
    exact held
  case clientIncomplete =>
    rename_i emit close
    exact close_retryQueues aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC held emit) close
  case clientOther =>
    rename_i first second close
    exact close_retryQueues aR aM cB hH kK cC
      (emit_retryQueues aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC held first) second)
      close

theorem body_failure_retryQueues {rd err} (held : RetryQueues s)
    (run : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok next) :
    RetryQueues next := by
  obtain ⟨turn⟩ := (body_failure_iff aR aM cB hH kK cC s next rd err).mp run
  exact fail_body_retryQueues aR aM cB hH kK cC held turn.fail_body

private theorem client_eof_loop_retryQueues :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (num : U64) (left : Usize),
      Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s num left)
        (fun after => RetryQueues s → RetryQueues after) := by
  apply rules.Http1.client_eof_loop.fixpoint_induct
    (motive := fun f => ∀ s num left, Ok (f s num left)
      (fun after => RetryQueues s → RetryQueues after))
  · exact Ok.admissible3 (fun s _ _ after => RetryQueues s → RetryQueues after)
  · intro f ih s num left after run held
    dsimp only at run
    split at run
    · ok_simp run
      obtain ⟨mid, emit, later⟩ := run
      obtain ⟨number, _, later⟩ := later
      obtain ⟨remaining, _, later⟩ := later
      exact ih mid number remaining after later (emit_retryQueues aR aM cB hH kK cC held emit)
    · rw [← ok_eq_ok.mp run]
      exact held

theorem client_eof_retryQueues (held : RetryQueues s)
    (run : rules.Http1.client_eof aR aM cB hH kK cC s = ok next) : RetryQueues next := by
  obtain ⟨turn⟩ := (client_eof_iff aR aM cB hH kK cC s next).mp run
  exact close_retryQueues aR aM cB hH kK cC
    (client_eof_loop_retryQueues aR aM cB hH kK cC _ _ _ turn.s1 turn.hloop held) turn.hcl

theorem end_of_stream_tail_retryQueues {ending} (held : RetryQueues s)
    (tail : EosGeneralTail aR aM cB hH kK cC s next ending) : RetryQueues next := by
  cases tail with
  | serverHead _ _ run =>
    obtain ⟨_, _, rfl⟩ := server_eof_effect aR aM cB hH kK cC s next run
    exact held
  | clientHead _ _ run => exact client_eof_retryQueues aR aM cB hH kK cC held run
  | closeBodyClean rd _ _ _ run =>
    obtain ⟨_, emit, close⟩ := close_body_eof_effect aR aM cB hH kK cC s next rd run
    refine close_retryQueues aR aM cB hH kK cC ?_ close
    refine emit_retryQueues aR aM cB hH kK cC ?_ emit
    exact held
  | closeBodyBroken rd _ _ _ run =>
    refine fail_body_retryQueues aR aM cB hH kK cC ?_
      (close_body_broken_effect aR aM cB hH kK cC s next rd run)
    exact held
  | bodyEof rd _ _ run =>
    obtain ⟨mid, failed, rfl⟩ := body_eof_effect aR aM cB hH kK cC s next rd run
    have queued := fail_body_retryQueues aR aM cB hH kK cC held failed
    exact queued
  | pausedEof _ run =>
    obtain ⟨_, _, rfl⟩ := paused_eof_effect aR aM cB hH kK cC s next run
    exact held
  | discardEof _ run =>
    refine finish_closure_retryQueues aR aM cB hH kK cC ?_
      (discard_eof_effect aR aM cB hH kK cC s next run)
    exact held
  | endedEof _ eq => subst next; exact held

end Http1EnginePorts
