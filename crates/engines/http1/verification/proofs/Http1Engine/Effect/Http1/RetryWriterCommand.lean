import Http1Engine.Effect.Http1.RetryWriter

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

namespace WriterSafe

open fictionet_proto_http1.http1.encoder

theorem startedHead {e next : Encoder K LINES} {out buf ctx kind r}
    (start : Started e out) (run : Encoder.head kK e out ctx kind = ok (r, next, buf)) :
    EncoderSafe next :=
  head_safe kK start.safe (fun _ => start) run

theorem startedFields {e next : Encoder K LINES} {out buf head}
    (start : Started e out) (run : rules.write_fields hH kK e out head = ok (true, next, buf)) :
    Started next buf :=
  (fields_safe kK hH start.safe run).2 rfl start

theorem encodeRequest {head line room kind wait ctx out}
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) : WriterSafe s → WriterSafe next := by
  cases (encode_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run
  case writtenFalse =>
    rename_i fields _
    split at fields <;> grind only [WriterSafe, → request_line_safe, → fields_safe]
  all_goals grind only [WriterSafe, → request_started, → startedFields, → startedHead]

theorem insert {number head out}
    (run : rules.Http1.insert aR aM cB hH kK cC s number head = ok (out, next)) :
    WriterSafe s → WriterSafe next := by
  cases (http1_insert_iff aR aM cB hH kK cC _ _ _ _ _).mp run with
  | inserted ex fresh _ _ added _ _ | overrun ex fresh _ _ added _ _ =>
    subst next
    intro h
    have fits : OfferFits HEAD ex.request := by simp [OfferFits, fresh.upgrade_eq]
    exact ⟨h.1, h.2.1, Offers.insert fits added h.2.2.1, h.2.2.2⟩

theorem startBody {number kind wait expects}
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (start_request_body_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run <;> subst next <;> exact id

theorem request {head line room kind wait ctx done}
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) : WriterSafe s → WriterSafe next := by
  cases (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → encodeRequest, → PendingFits.send, → insert, → active,
      → startBody, → send, ok.injEq]

theorem process {number done}
    (run : rules.Http1.process aR aM cB hH kK cC s number = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (process_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → PendingFits.process]

theorem processed {number done}
    (run : rules.Http1.processed aR aM cB hH kK cC s number = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (processed_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → PendingFits.processed]

theorem drop (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (drop_oldest_iff aR aM cB hH kK cC _ _).mp run with
  | empty _ _ removed _ _ | nonEmpty _ _ removed _ _ _ _ =>
    subst next
    exact fun h => ⟨h.1, h.2.1, Offers.remove removed h.2.2.1, h.2.2.2⟩

theorem resume {connect}
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    WriterSafe s → WriterSafe next := by
  rw [resume_after_connect_eq, ok.injEq] at run
  subst next
  cases s.read <;> cases connect <;> cases s.rules.stop_requests <;> exact id

theorem startResponse {number cl kind ca bytes}
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (start_response_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → active, → send, → half, → closure]

theorem continueNow {exchange}
    (run : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (continue_now_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → active, → send, → PendingFits.interimSent, → status_line_safe,
      → status_started, → startedHead]

theorem encodeResponse {head response room cl out}
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl =
      ok (out, next)) : WriterSafe s → WriterSafe next := by
  cases (encode_response_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run
  case linesFalse =>
    rename_i fields _
    split at fields <;> grind only [WriterSafe, → status_line_safe, → fields_safe]
  case closeFieldErr =>
    grind only [WriterSafe, → status_line_safe, → fields_safe, → field_safe]
  all_goals
    rename_i tail
    cases tail <;> grind only [WriterSafe, → status_started, → startedFields,
      → field_started, → Started.safe, → startedHead]

theorem upgrade {facts head response room done}
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room =
      ok (done, next)) : WriterSafe s → WriterSafe next := by
  cases (server_upgrade_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → encodeResponse, → PendingFits.switched, → drop, → send, → handOver]

theorem tunnel {head response room done}
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room =
      ok (done, next)) : WriterSafe s → WriterSafe next := by
  cases (server_tunnel_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → encodeResponse, → PendingFits.switched, → drop, → send, → handOver]

theorem interim {exchange facts head response room done}
    (run : rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room =
      ok (done, next)) : WriterSafe s → WriterSafe next := by
  cases (server_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → encodeResponse, → continueNow, → PendingFits.interimSent,
      → active, → send, → half, → closure, ok.injEq]

theorem finalResponse {exchange facts head response room drain done}
    (run : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain =
      ok (done, next)) : WriterSafe s → WriterSafe next := by
  cases (server_final_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → encodeResponse, → PendingFits.finalSent, → resume, → drop,
      → startResponse]

theorem respond {head response room drain done}
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain =
      ok (done, next)) : WriterSafe s → WriterSafe next := by
  cases (respond_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run <;>
    grind only [→ upgrade, → tunnel, → interim, → finalResponse]

theorem dispatch {cmd done}
    (run : CommandStepRun aR aM cB hH kK cC s next cmd done) : WriterSafe s → WriterSafe next := by
  cases run <;> grind only [→ request, → respond, → sendData, → closeEnd, → sendEnd,
    → process, → processed, → application]

theorem command {cmd} (run : rules.Http1.command aR aM cB hH kK cC s cmd = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (command_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → dispatch, → emit, → cancel_safe]

theorem errorHead {e after : Encoder K LINES} {req date received status kind answer}
    (safe : EncoderSafe e) (fixed : kind ≠ fictionet_proto_http1.http1.head.BodyKind.Chunked)
    (run : rules.error_head kK e req date received status kind = ok (answer, after)) :
    EncoderSafe after := by
  unfold rules.error_head at run
  simp only [lift, bind_ok] at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨pair, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨out, back⟩ := pair
  refine (bind_eq_ok.mp run).elim fun result step => ?_
  obtain ⟨line, run⟩ := step
  obtain ⟨r, first, buf⟩ := result
  have started := status_line_safe kK safe line
  obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  refine (bind_eq_ok.mp run).elim fun second step => ?_
  obtain ⟨length, run⟩ := step
  obtain ⟨e2, buf2, _⟩ := second
  have valid : EncoderSafe e2 := by
    split at length <;> ok_simp length <;> grind only [→ field_safe]
  refine (bind_eq_ok.mp run).elim fun third step => ?_
  obtain ⟨dated, run⟩ := step
  obtain ⟨e3, buf3, _⟩ := third
  have valid3 : EncoderSafe e3 := by
    repeat' first | split at dated | (ok_simp dated; grind only [→ field_safe])
  refine (bind_eq_ok.mp run).elim fun fourth step => ?_
  obtain ⟨closed, run⟩ := step
  obtain ⟨e4, buf4, _⟩ := fourth
  have valid4 : EncoderSafe e4 := by
    split at closed <;> ok_simp closed <;> grind only [→ field_safe]
  ok_simp run
  split at run
  · refine (bind_eq_ok.mp run).elim fun result step => ?_
    obtain ⟨head, run⟩ := step
    obtain ⟨r, e5, _⟩ := result
    have valid5 := head_safe kK valid4 (fun h => (fixed h).elim) head
    cases r with
    | Err _ => ok_simp run; grind only
    | Ok _ =>
      ok_simp run
      split at run <;> ok_simp run <;> grind only
  · ok_simp run
    grind only

theorem sendError {exchange} (run : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (send_error_iff aR aM cB hH kK cC _ _ _).mp run
  case encodeNone heh _ | commit heh _ _ _ _ _ _ _ =>
    intro h
    have encoded := errorHead kK h.2.1 (by split <;> simp) heh
    grind only [WriterSafe, → send, → PendingFits.finalSent, → resume, → drop,
      → startResponse, ok.injEq]
  all_goals subst next; exact id

end WriterSafe
end Http1EnginePorts
