import Http1Engine.Effect.Http1.RetryWriterCommand
import Http1Engine.Effect.Overrun.Content
import Http1Engine.Effect.Overrun.Refused

/-! # After each command the encoder agrees with the write side -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open Http1Rfc.SendHead (kindState head_ok_inv)
open Http1Rfc.SendBody (finish_ok_inv last_chunk_ok_inv)
open Http1Bridge.Encoder (request_line_ok_inv status_line_ok_inv)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- The step leaves the encoder and the write side alone. -/
structure Aside (s next : Engine) : Prop where
  encoder : next.encoder = s.encoder
  write : next.write = s.write
  overrun : s.overrun = true → next.overrun = true

private theorem send_aside {w} (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    Aside s next := by
  cases (send_iff ..).mp run <;> grind only [Aside]

private theorem emit_aside {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    Aside s next := by
  cases (emit_iff ..).mp run <;> grind only [Aside]

private theorem active_aside (run : rules.Http1.active aR aM cB hH kK cC s = ok next) :
    Aside s next := by
  grind only [Aside, active_eq, ok.injEq]

private theorem drop_aside (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) :
    Aside s next := by
  cases (drop_oldest_iff ..).mp run <;> grind only [Aside]

private theorem resume_aside {connect}
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    Aside s next := by
  rw [resume_after_connect_eq, ok.injEq] at run
  split at run <;> grind only [Aside]

private theorem insert_aside {number head row}
    (run : rules.Http1.insert aR aM cB hH kK cC s number head = ok (some row, next)) :
    Aside s next := by
  cases (http1_insert_iff ..).mp run <;> grind only [Aside]

private theorem hand_over_aside {hand}
    (run : rules.Http1.hand_over aR aM cB hH kK cC s hand = ok next) : Aside s next := by
  cases (hand_over_iff ..).mp run <;> grind only [Aside, cases HandOverTail, → emit_aside]

private theorem closing_ends {mid waited}
    (half : rules.Http1.half_close aR aM cB hH kK cC s = ok mid)
    (closure : rules.Http1.finish_closure aR aM cB hH kK cC mid waited = ok next) :
    next.write = .Ended := by
  have ended := (half_close_core aR aM cB hH kK cC _ _ half).write
  cases finish_closure_core aR aM cB hH kK cC _ _ closure with
  | inl same => rw [same]; exact ended
  | inr closed => exact closed.write

private theorem finish_sending_agrees {w} (idle : s.encoder.state = .Idle)
    (run : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) : Agrees next := by
  cases (finish_sending_iff ..).mp run <;>
    grind only [Agrees, Aside, → closing_ends, → active_aside, → hand_over_aside]

/-- What a command leaves: agreement when it is done, and when it is refused
nothing that `cancel_pending` does not take back. -/
def Answered (s next : Engine) (done : Bool) : Prop :=
  next.overrun = false → if done then Agrees next else
    next.write = s.write ∧ rest next.encoder.state = rest s.encoder.state

private theorem content_answers {bytes done} (agrees : Agrees s)
    (run : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done, next)) :
    Answered s next done := by
  cases (send_data_iff ..).mp run
  case someFinish w _ left _ _ _ _ _ _ _ _ _ _ body _ _ some _ known cast _ sub _ sent _ finish _
      close _ =>
    cases Result.ok_injective cast
    have idle := (sent_finishes aR aM cB hH kK cC (agrees.2 w left body known) some sub sent finish).2
    have := finish_sending_agrees aR aM cB hH kK cC (by exact idle) close
    grind only [Answered]
  case someKeep w _ left _ _ _ _ body _ _ some _ known cast _ sub _ _ sent _ =>
    cases Result.ok_injective cast
    have := (sent_encoder aR aM cB hH kK cC (agrees.2 w left body known) some sub sent).1
    grind only [Answered, Agrees]
  all_goals grind only [Answered, Agrees, → content_refused]

private theorem end_answers {trailers done}
    (run : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done, next)) :
    Answered s next done := by
  cases (send_end_iff ..).mp run
  case run tail =>
    cases tail <;> grind only [Answered, Aside, rest, → send_aside, → finish_sending_agrees,
      → finish_ok_inv, → finish_refused, → last_refused, → last_chunk_ok_inv,
      → fields_state]
  all_goals grind only [Answered]

private theorem encode_request_state {head line room kind wait ctx out}
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) : next.write = s.write ∧ next.overrun = s.overrun ∧
      match out with
      | none => rest next.encoder.state = rest s.encoder.state
      | some _ => next.encoder.state = kindState kind := by
  cases (encode_request_iff ..).mp run
  case writtenFalse fields _ =>
    split at fields <;> grind only [rest, → request_line_ok_inv, → request_line_idle, → request_line_refused, → fields_state]
  all_goals grind only [rest, → request_line_ok_inv, → request_line_idle, → fields_state, → head_refused, → head_ok_inv]

theorem encode_response_state {head response room cl out}
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl =
      ok (out, next)) : next.write = s.write ∧ next.overrun = s.overrun ∧
      match out with
      | none => rest next.encoder.state = rest s.encoder.state
      | some _ => next.encoder.state = kindState response.kind := by
  cases (encode_response_iff ..).mp run
  case linesFalse fields _ =>
    split at fields <;> grind only [rest, → status_line_ok_inv, → status_line_idle, → status_line_refused, → fields_state]
  case closeFieldErr =>
    grind only [rest, → status_line_ok_inv, → status_line_idle, → fields_state, → field_frame]
  all_goals
    rename_i tail
    cases tail <;> grind only [rest, → status_line_ok_inv, → status_line_idle, → fields_state, → field_frame,
      → head_refused, → head_ok_inv]

private theorem empty_idle {kind} (empty : rules.empty_body kind = ok true) :
    kindState kind = .Idle := by
  rcases (Http1EngineRules.empty_body_iff kind true empty).mp rfl with rfl | rfl <;> simp [kindState]

private theorem length_left {n} (some : rules.empty_body (.Length n) = ok false) :
    kindState (.Length n) = .Length n := by
  simp only [Http1EngineRules.empty_body_eq, Http1EngineRules.emptyBodyVal, ok.injEq, decide_eq_false_iff_not] at some
  simp only [kindState]
  split <;> scalar_tac

private theorem request_answers {head line room kind wait ctx done}
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) : Answered s next done := by
  cases (client_request_iff ..).mp run
  case sent empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ isEmpty _ encoded _ _ _ insert active start send _ =>
    have := encode_request_state aR aM cB hH kK cC encoded
    have := insert_aside aR aM cB hH kK cC insert
    have := active_aside aR aM cB hH kK cC active
    have := send_aside aR aM cB hH kK cC send
    split at start
    · grind only [Answered, Agrees, Aside, → empty_idle, ok.injEq]
    · cases (start_request_body_iff ..).mp start <;> cases kind <;>
        grind only [Answered, Agrees, Aside, StartRequestBodySending, startRequestBodyLeft,
          → length_left]
  case insertNone insert _ =>
    cases (http1_insert_iff ..).mp insert <;> grind only [Answered]
  all_goals grind only [Answered, → encode_request_state]

private theorem start_agrees {number cl kind ca bytes} (ready : s.write = .Ready) (state : s.encoder.state = kindState kind)
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    Agrees next := by
  cases (start_response_iff ..).mp run
  case emptyClose half closure =>
    grind only [Agrees, closing_ends aR aM cB hH kK cC half closure]
  case emptyKeep empty =>
    grind only [Agrees, Aside, → active_aside, → send_aside, empty_idle empty, startRespLeft]
  case body w _ send empty post _ =>
    have := send_aside aR aM cB hH kK cC send
    have := active_aside aR aM cB hH kK cC ‹_›
    cases kind <;> grind only [Agrees, Aside, StartResponseSendingPost, startRespLeft, → length_left]

private theorem continue_idles {row} (idle : s.encoder.state = .Idle)
    (run : rules.Http1.continue_now aR aM cB hH kK cC s row = ok next) :
    next.write = s.write ∧ (next.overrun = false → next.encoder.state = .Idle) := by
  cases (continue_now_iff ..).mp run <;>
    grind only [Aside, kindState, → active_aside, → send_aside, → head_ok_inv]

private theorem interim_answers {row facts head response room done} (ready : s.write = .Ready)
    (run : rules.Http1.server_interim aR aM cB hH kK cC s row facts head response room =
      ok (done, next)) : Answered s next done := by
  cases (server_interim_iff ..).mp run
  case sentClose half closure _ =>
    have := closing_ends aR aM cB hH kK cC half closure
    grind only [Answered, Agrees]
  case sentKeep encoded continued _ active send _ _ =>
    have := encode_response_state aR aM cB hH kK cC encoded
    have := active_aside aR aM cB hH kK cC active
    have := send_aside aR aM cB hH kK cC send
    split at continued <;>
      grind only [Answered, Agrees, Aside, kindState, → continue_idles, ok.injEq]
  all_goals grind only [Answered, → encode_response_state]

private theorem final_answers {row facts head response room drain done} (ready : s.write = .Ready)
    (run : rules.Http1.server_final aR aM cB hH kK cC s row facts head response room drain =
      ok (done, next)) : Answered s next done := by
  cases (server_final_iff ..).mp run <;>
    grind only [Answered, Aside, → encode_response_state, → resume_aside, → drop_aside,
      → start_agrees]

private theorem upgrade_answers {facts head response room done} (ready : s.write = .Ready)
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room =
      ok (done, next)) : Answered s next done := by
  cases (server_upgrade_iff ..).mp run <;>
    grind only [Answered, Agrees, Aside, kindState, → encode_response_state, → drop_aside,
      → send_aside, → hand_over_aside]

private theorem tunnel_answers {head response room done} (ready : s.write = .Ready)
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok (done, next)) :
    Answered s next done := by
  cases (server_tunnel_iff ..).mp run <;>
    grind only [Answered, Agrees, Aside, kindState, → encode_response_state, → drop_aside,
      → send_aside, → hand_over_aside]

private theorem respond_answers {head response room drain done}
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain =
      ok (done, next)) : Answered s next done := by
  cases (respond_iff ..).mp run <;>
    grind only [Answered, → upgrade_answers, → interim_answers, → tunnel_answers, → final_answers]

private theorem step_answers {cmd done} (agrees : Agrees s)
    (run : CommandStepRun aR aM cB hH kK cC s next cmd done) : Answered s next done := by
  cases run
  case request call => exact request_answers aR aM cB hH kK cC call
  case response call => exact respond_answers aR aM cB hH kK cC call
  case content call => exact content_answers aR aM cB hH kK cC agrees call
  case finishBody call | finishWith call => exact end_answers aR aM cB hH kK cC call
  case finishCloseDelim call =>
    cases (send_close_delimited_end_iff ..).mp call <;>
      grind only [Answered, Agrees, → closing_ends]
  case process call => cases (process_iff ..).mp call <;> grind only [Answered, Agrees]
  case processed call => cases (processed_iff ..).mp call <;> grind only [Answered, Agrees]
  case close call =>
    cases (application_close_iff ..).mp call with
    | refused => grind only [Answered]
    | closed _ _ stop =>
      obtain ⟨t⟩ := stop_effect aR aM cB hH kK cC _ _ stop
      have := closing_ends aR aM cB hH kK cC t.half_close t.finish_closure
      grind only [Answered, Agrees]

/-- A command that reports no overrun keeps the encoder and the write side in step. -/
theorem command_agrees {cmd} (agrees : Agrees s)
    (run : rules.Http1.command aR aM cB hH kK cC s cmd = ok next) (calm : next.overrun = false) :
    Agrees next := by
  cases (command_iff ..).mp run <;>
    grind only [Answered, Agrees, Aside, rest, → step_answers, → emit_aside, → cancel_state]

end Http1Timeout
