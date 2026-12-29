import Http1Engine.Effect.Http1.RetryWriterCommand

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

namespace WriterSafe

theorem receiveData {rd done}
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (receive_data_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → PendingFits.content, → active, → emit, ok.injEq]

theorem finishReceive {rd trailers}
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (finish_receive_iff aR aM cB hH kK cC _ _ _ _).mp run <;>
    grind only [WriterSafe, → PendingFits.contentEnd, → emit, → close, ok.injEq]

theorem receiveEnd {rd} (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨t⟩ := (receive_end_iff aR aM cB hH kK cC _ _ _).mp run
  exact fun h => finishReceive aR aM cB hH kK cC t.hfr (active aR aM cB hH kK cC t.hact h)

theorem failBody {rd reason status}
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (fail_body_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → PendingFits.contentFailed, → emit, → close]

theorem bodyFailure {rd err}
    (run : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨t⟩ := (body_failure_iff aR aM cB hH kK cC _ _ _ _).mp run
  exact failBody aR aM cB hH kK cC t.fail_body

private theorem eofLoop :
    ∀ (s : Engine) (num : U64) (left : Usize),
      Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s num left)
        (fun after => WriterSafe s → WriterSafe after) := by
  apply rules.Http1.client_eof_loop.fixpoint_induct
    (motive := fun f => ∀ s num left, Ok (f s num left)
      (fun after => WriterSafe s → WriterSafe after))
  · exact Ok.admissible3 (fun s _ _ after => WriterSafe s → WriterSafe after)
  · intro f ih s num left after run h
    dsimp only at run
    split at run
    · obtain ⟨_, emitted, run⟩ := bind_eq_ok.mp run
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
      exact ih _ _ _ _ run (emit aR aM cB hH kK cC emitted h)
    · rw [← ok_eq_ok.mp run]
      exact h

theorem eofTail {ending} (t : EosGeneralTail aR aM cB hH kK cC s next ending)
    (h : WriterSafe s) : WriterSafe next := by
  cases t with
  | serverHead _ _ run =>
    obtain ⟨_, endReq, rfl⟩ := server_eof_effect aR aM cB hH kK cC _ _ run
    rw [Http1EngineRules.rules_end_requests_eq, ok.injEq] at endReq
    cases endReq
    exact h
  | clientHead _ _ run =>
    obtain ⟨t⟩ := (client_eof_iff aR aM cB hH kK cC _ _).mp run
    exact close aR aM cB hH kK cC t.hcl (eofLoop aR aM cB hH kK cC _ _ _ _ t.hloop h)
  | closeBodyClean rd _ _ _ run =>
    obtain ⟨_, emitted, closed⟩ := close_body_eof_effect aR aM cB hH kK cC _ _ rd run
    exact close aR aM cB hH kK cC closed (emit aR aM cB hH kK cC emitted h)
  | closeBodyBroken rd _ _ _ run =>
    exact failBody aR aM cB hH kK cC (close_body_broken_effect aR aM cB hH kK cC _ _ rd run) h
  | bodyEof rd _ _ run =>
    obtain ⟨_, failed, rfl⟩ := body_eof_effect aR aM cB hH kK cC _ _ rd run
    have := failBody aR aM cB hH kK cC failed h
    exact this
  | pausedEof _ run =>
    obtain ⟨_, endReq, rfl⟩ := paused_eof_effect aR aM cB hH kK cC _ _ run
    rw [Http1EngineRules.rules_end_requests_eq, ok.injEq] at endReq
    cases endReq
    exact h
  | discardEof _ run =>
    exact closure aR aM cB hH kK cC (discard_eof_effect aR aM cB hH kK cC _ _ run) h
  | endedEof _ eq => subst next; exact h

theorem clientRejected {framing}
    (run : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (client_rejected_iff aR aM cB hH kK cC _ _ _).mp run <;> grind only [→ emit, → close]

theorem clientTunnel {status}
    (run : rules.Http1.client_tunnel aR aM cB hH kK cC s status = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨t⟩ := (client_tunnel_iff aR aM cB hH kK cC _ _ _).mp run
  cases t
  grind only [WriterSafe, → PendingFits.switched, → drop, → emit, → handOver]

theorem clientUpgrade (run : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (client_upgrade_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [WriterSafe, → PendingFits.switched, → drop, → emit, → handOver]

theorem invalidUpgrade (run : rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  obtain ⟨t⟩ := (client_invalid_upgrade_iff aR aM cB hH kK cC _ _).mp run
  exact fun h => close aR aM cB hH kK cC t.hcl (emit aR aM cB hH kK cC t.he1 h)

theorem proceed {status num}
    (run : clientInterimProceed aR aM cB hH kK cC s status num = ok next) :
    WriterSafe s → WriterSafe next := by
  unfold clientInterimProceed at run
  repeat' first | split at run | grind only [WriterSafe, → emit, ok.injEq]

theorem clientInterim {status modern closes faulty after}
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern closes faulty after =
      ok next) : WriterSafe s → WriterSafe next := by
  cases (client_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [WriterSafe, → proceed, → active, → emit, → close, PendingFits,
      Http1EngineRules.rules_interim_received_eq, ok.injEq]

theorem clientFinal {exchange status kind modern closes explicit}
    (run : rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit =
      ok next) : WriterSafe s → WriterSafe next := by
  cases (client_final_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run with
  | empty _ t _ _ _ _ | body _ t _ _ _ _ =>
    cases t
    grind only [WriterSafe, → PendingFits.finalReceived, → drop, → active, → stopBody, → emit,
      → finishReceive, ok.injEq]

theorem responseHead (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (response_head_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [→ clientUpgrade, → invalidUpgrade, → clientInterim, → clientTunnel, → clientFinal]

theorem exposeFields {absolute}
    (run : rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (expose_request_fields_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact id

theorem serverHead (run : rules.Http1.server_head aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (server_head_iff aR aM cB hH kK cC _ _).mp run
  all_goals
    have received := (show ServerHeadPrefix aR aM cB hH kK cC s from by assumption).hrr
    grind only [WriterSafe, → PendingFits.receive, → insert, → exposeFields, → active,
      → emit, ok.injEq]

theorem serverRejected {err}
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (server_rejected_iff aR aM cB hH kK cC _ _ _).mp run
  all_goals
    have received := (show ServerRejectedPrefix aR aM cB hH kK cC s err from by assumption).hrr
    grind only [WriterSafe, → PendingFits.receive, → insert, → emit,
      Http1EngineRules.rules_end_requests_eq, ok.injEq, PendingFits]

theorem decoded {ev base} (run : rules.Http1.decoded aR aM cB hH kK cC s ev base = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (decoded_iff aR aM cB hH kK cC _ _ _ _).mp run <;>
    grind only [WriterSafe, → serverHead, → serverRejected, → responseHead, → clientRejected,
      → receiveData, → receiveEnd, → bodyFailure]

theorem gaveUp (run : rules.Http1.gave_up aR aM cB hH kK cC s = ok next) :
    WriterSafe s → WriterSafe next := by
  cases (gave_up_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [WriterSafe, → clientRejected, → failBody]

theorem release {whole done}
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases http1_release_segment_effect aR aM cB hH kK cC s next whole done run <;>
    subst next <;> exact id

theorem endStream {done} (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (end_of_stream_iff aR aM cB hH kK cC _ _).mp run
  case ran decodedStep tail eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    intro h
    apply eofTail aR aM cB hH kK cC tail
    cases decodedStep <;> grind only [WriterSafe, → decoded]
  all_goals grind only [WriterSafe]

theorem readMessage {done} (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (read_message_iff aR aM cB hH kK cC _ _).mp run
  case extra call eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    exact close aR aM cB hH kK cC (extra_effect aR aM cB hH kK cC _ _ call)
  case stepped t _ | startedServer t _ | startedClient t _ =>
    cases t.disp <;> grind only [WriterSafe, → gaveUp, → decoded]
  all_goals grind only [→ endStream, → release]

theorem receive {done} (run : rules.Http1.receive aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (receive_iff aR aM cB hH kK cC _ _).mp run
  case discardUnread call _ =>
    cases (discard_iff aR aM cB hH kK cC _ _).mp call <;> grind only [WriterSafe, → active]
  all_goals grind only [WriterSafe, → readMessage, → receiveData, → endStream, → release]

theorem drive {done} (run : rules.Http1.drive aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (drive_iff aR aM cB hH kK cC _ _ _).mp run
  case tick tick =>
    cases (tick_iff aR aM cB hH kK cC _ _).mp tick <;> grind only [WriterSafe, → emit]
  all_goals grind only [WriterSafe, → sendError, → continueNow, → finishServer, → stop]

theorem advance {done} (run : rules.Http1.advance aR aM cB hH kK cC s = ok (done, next)) :
    WriterSafe s → WriterSafe next := by
  cases (advance_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [WriterSafe, → transport, → drive, → receive, → release]

end WriterSafe
end Http1EnginePorts
