import Http1Engine.Effect.Http1.RetryWriter

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B : Type} {origin : Origin B} {H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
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

theorem encodeRequest {head line room kind wait ctx out} (busy : origin.agreed = false)
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) : Observed origin s → Observed origin next := by
  cases (encode_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run
  case writtenFalse =>
    rename_i fields _
    split at fields <;> grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → request_line_safe, → request_line_limits, → fields_safe, → fields_limits]
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → request_started, → request_line_limits, → startedFields, → fields_limits, → startedHead, → head_limits]

theorem insert {number head out}
    (run : rules.Http1.insert aR aM cB hH kK cC s number head = ok (out, next)) :
    Observed origin s → Observed origin next := by
  cases (http1_insert_iff aR aM cB hH kK cC _ _ _ _ _).mp run with
  | inserted ex fresh _ _ added _ _ | overrun ex fresh _ _ added _ _ =>
    subst next
    intro h
    have fits : OfferFits HEAD ex.request := by simp [OfferFits, fresh.upgrade_eq]
    have := h.table (Offers.insert fits added h.offers)
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem startBody {number kind wait expects} (busy : origin.agreed = false)
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next)
    (launch : origin.request = true) :
    Observed origin s → Observed origin next := by
  cases (start_request_body_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run <;>
    subst next <;> grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem request {head line room kind wait ctx done} (busy : origin.agreed = false)
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) (launch : s.write = .Ready → origin.request = true) :
    Observed origin s → Observed origin next := by
  cases (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run <;>
    (try have clean := Replied.clean ‹ClientRequestInfoPost _ _ _ _ _›.error_eq) <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@encodeRequest B origin), → PendingFits.send, → (@insert B origin), → (@active B origin),
      → (@startBody B origin), → (@send B origin), ok.injEq]

theorem process {number done}
    (run : rules.Http1.process aR aM cB hH kK cC s number = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (process_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.process]

theorem processed {number done}
    (run : rules.Http1.processed aR aM cB hH kK cC s number = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (processed_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.processed]

theorem drop (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (drop_oldest_iff aR aM cB hH kK cC _ _).mp run with
  | empty _ _ removed _ _ | nonEmpty _ _ removed _ _ _ _ =>
    subst next
    intro h
    exact h.table (Offers.remove removed h.offers)

theorem resume {connect}
    (run : rules.Http1.resume_after_connect aR aM cB hH kK cC s connect = ok next) :
    Observed origin s → Observed origin next := by
  rw [resume_after_connect_eq, ok.injEq] at run
  subst next
  cases s.read <;> cases connect <;> cases s.rules.stop_requests <;> exact id

theorem startResponse {number cl kind ca bytes} (busy : origin.agreed = false)
    (run : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok next) :
    Observed origin s → Observed origin next := by
  cases (start_response_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → StartResponseSendingPost.waiting_eq, → (@active B origin), → (@send B origin), → (@half B origin), → (@closure B origin)]

/-- An interim response starts and ends between messages. -/
private theorem interim_idle {e mid after : Encoder K LINES} {out buf last v status reason ctx n}
    (line : Encoder.status_line kK e out v status reason = ok (.Ok (), mid, buf))
    (head : Encoder.head kK mid buf ctx .None = ok (.Ok n, after, last)) :
    e.state = .Idle ∧ after.state = .Idle :=
  ⟨status_line_idle kK line, (Http1Rfc.SendHead.head_ok_inv kK head).2.2.1⟩

theorem continueNow {exchange}
    (run : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok next) :
    Observed origin s → Observed origin next := by
  cases (continue_now_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [→ interim_idle, Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@active B origin), → (@send B origin), → PendingFits.interimSent, → status_line_safe, → status_line_limits,
      → status_started, → status_line_limits, → startedHead, → head_limits]

theorem encodeResponse {head response room cl out} (busy : origin.agreed = false)
    (run : rules.Http1.encode_response aR aM cB hH kK cC s head response room cl =
      ok (out, next)) : Observed origin s → Observed origin next := by
  cases (encode_response_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run
  case linesFalse =>
    rename_i fields _
    split at fields <;> grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → status_line_safe, → status_line_limits, → fields_safe, → fields_limits]
  case closeFieldErr =>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → status_line_safe, → status_line_limits, → fields_safe, → fields_limits, → field_safe, → field_limits]
  all_goals
    rename_i tail
    cases tail <;> grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → status_started, → status_line_limits, → startedFields, → fields_limits,
      → field_started, → field_limits, → Started.safe, → startedHead, → head_limits]

theorem upgrade {facts head response room done} (busy : origin.agreed = false)
    (run : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room =
      ok (done, next)) : Observed origin s → Observed origin next := by
  cases (server_upgrade_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@encodeResponse B origin), → PendingFits.switched, → (@drop B origin), → (@send B origin), → (@handOver B origin)]

theorem tunnel {head response room done} (busy : origin.agreed = false)
    (run : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room =
      ok (done, next)) : Observed origin s → Observed origin next := by
  cases (server_tunnel_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@encodeResponse B origin), → PendingFits.switched, → (@drop B origin), → (@send B origin), → (@handOver B origin)]

theorem interim {exchange facts head response room done} (busy : origin.agreed = false)
    (run : rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room =
      ok (done, next)) : Observed origin s → Observed origin next := by
  cases (server_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@encodeResponse B origin), → (@continueNow B origin), → PendingFits.interimSent,
      → (@active B origin), → (@send B origin), → (@half B origin), → (@closure B origin), ok.injEq]

theorem finalResponse {exchange facts head response room drain done} (busy : origin.agreed = false)
    (run : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain =
      ok (done, next)) : Observed origin s → Observed origin next := by
  cases (server_final_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@encodeResponse B origin), → PendingFits.finalSent, → (@resume B origin), → (@drop B origin),
      → (@startResponse B origin)]

theorem respond {head response room drain done} (busy : origin.agreed = false)
    (run : rules.Http1.respond aR aM cB hH kK cC s head response room drain =
      ok (done, next)) : Observed origin s → Observed origin next := by
  cases (respond_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run <;>
    grind only [→ (@upgrade B origin), → (@tunnel B origin), → (@interim B origin), → (@finalResponse B origin)]

def MayStart (origin : Origin B) (write : Write) (cmd : Command B H) : Prop :=
  match cmd with
  | .Request .. => write = .Ready → origin.request = true
  | _ => True

theorem dispatch {cmd done} (busy : origin.agreed = false)
    (run : CommandStepRun aR aM cB hH kK cC s next cmd done) (launch : MayStart origin s.write cmd) :
    Observed origin s → AfterDispatch origin s next done := by
  cases run
  case request =>
    rename_i eq call
    subst cmd
    exact fun h => .inl (request aR aM cB hH kK cC busy call launch h)
  all_goals grind only [AfterDispatch, → (@respond B origin), → (@sendData B origin), → (@closeEnd B origin), → (@sendEnd B origin),
    → (@process B origin), → (@processed B origin), → (@application B origin)]

theorem command {cmd} (busy : origin.agreed = false)
    (run : rules.Http1.command aR aM cB hH kK cC s cmd = ok next)
    (launch : MayStart origin s.write cmd) :
    Observed origin s → Observed origin next := by
  cases (command_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [AfterDispatch, Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@dispatch B origin), → (@emit B origin), → cancel_safe, → cancel_limits]

theorem errorHead {e after : Encoder K LINES} {req date received status kind answer}
    (safe : EncoderSafe e) (fixed : kind ≠ fictionet_proto_http1.http1.head.BodyKind.Chunked)
    (run : rules.error_head kK e req date received status kind = ok (answer, after)) :
    EncoderSafe after ∧ after.limits = e.limits := by
  unfold rules.error_head at run
  simp only [lift, bind_ok] at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨pair, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨out, back⟩ := pair
  refine (bind_eq_ok.mp run).elim fun result step => ?_
  obtain ⟨line, run⟩ := step
  obtain ⟨r, first, buf⟩ := result
  have started := status_line_safe kK safe line
  have startedLimits := status_line_limits kK line
  obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  refine (bind_eq_ok.mp run).elim fun second step => ?_
  obtain ⟨length, run⟩ := step
  obtain ⟨e2, buf2, _⟩ := second
  have valid : EncoderSafe e2 ∧ e2.limits = e.limits := by
    split at length <;> ok_simp length <;> grind only [→ field_safe, → field_limits]
  refine (bind_eq_ok.mp run).elim fun third step => ?_
  obtain ⟨dated, run⟩ := step
  obtain ⟨e3, buf3, _⟩ := third
  have valid3 : EncoderSafe e3 ∧ e3.limits = e.limits := by
    repeat' first | split at dated | (ok_simp dated; grind only [→ field_safe, → field_limits])
  refine (bind_eq_ok.mp run).elim fun fourth step => ?_
  obtain ⟨closed, run⟩ := step
  obtain ⟨e4, buf4, _⟩ := fourth
  have valid4 : EncoderSafe e4 ∧ e4.limits = e.limits := by
    split at closed <;> ok_simp closed <;> grind only [→ field_safe, → field_limits]
  ok_simp run
  split at run
  · refine (bind_eq_ok.mp run).elim fun result step => ?_
    obtain ⟨head, run⟩ := step
    obtain ⟨r, e5, _⟩ := result
    have valid5 := head_safe kK valid4.1 (fun h => (fixed h).elim) head
    have limits := head_limits kK head
    cases r with
    | Err _ => ok_simp run; grind only
    | Ok _ =>
      ok_simp run
      split at run <;> ok_simp run <;> grind only
  · ok_simp run
    grind only

/-- The engine's own error response closes the write side at once. -/
private theorem error_ends {number ca bytes} {asked : fictionet_proto_http1.http1.head.Asked}
    (run : rules.Http1.start_response aR aM cB hH kK cC s number true
      (match asked with | .Head => .None | _ => .Length 0#u64) ca bytes = ok next) :
    next.write = .Ended := by
  cases (start_response_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run
  case emptyClose half closure =>
    have ended := (half_close_core aR aM cB hH kK cC _ _ half).write
    cases (finish_closure_iff aR aM cB hH kK cC _ _).mp closure with
    | close _ _ call => exact (close_core aR aM cB hH kK cC _ _ call).write
    | keep _ same => rw [same]; exact ended
  case emptyKeep => contradiction
  case body empty _ _ => cases asked <;> simp [rules.empty_body] at empty

theorem sendError {exchange} (run : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok next) :
    Observed origin s → Observed origin next := by
  cases (send_error_iff aR aM cB hH kK cC _ _ _).mp run
  case encodeNone heh _ =>
    intro h
    have encoded := errorHead kK h.1.encoderSafe (by split <;> simp) heh
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@close B origin)]
  case commit heh _ _ _ _ _ _ start =>
    intro h
    have encoded := errorHead kK h.1.encoderSafe (by split <;> simp) heh
    have ended := error_ends aR aM cB hH kK cC start
    refine Observed.settled ?_ (by grind only [Agrees])
    have h := h.busy
    generalize same : ({ origin with agreed := false } : Origin B) = quiet at h ⊢
    have busy : quiet.agreed = false := by rw [← same]
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@send B quiet), → PendingFits.finalSent, → (@resume B quiet), → (@drop B quiet),
      → (@startResponse B quiet), ok.injEq]
  all_goals subst next; exact id

end WriterSafe
end Http1EnginePorts
