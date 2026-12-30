import Http1Engine.Effect.Http1.RetryWriterHeads

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {origin : Origin}
variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

namespace WriterSafe

theorem receiveData {rd done} (free : origin.carried = fun _ => True)
    (run : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (receive_data_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.content, → (@active origin), → (@emit origin), ok.injEq]

theorem finishReceive {rd trailers}
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok next) :
    Observed origin s → Observed origin next := by
  cases (finish_receive_iff aR aM cB hH kK cC _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.contentEnd, → (@emit origin), → (@close origin), ok.injEq]

theorem receiveEnd {rd} (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (receive_end_iff aR aM cB hH kK cC _ _ _).mp run
  exact fun h => finishReceive aR aM cB hH kK cC t.hfr (active aR aM cB hH kK cC t.hact h)

theorem failBody {rd reason status}
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    Observed origin s → Observed origin next := by
  cases (fail_body_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.contentFailed, → (@emit origin), → (@close origin)]

theorem bodyFailure {rd err}
    (run : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (body_failure_iff aR aM cB hH kK cC _ _ _ _).mp run
  exact failBody aR aM cB hH kK cC t.fail_body

private theorem eofLoop :
    ∀ (s : Engine) (num : U64) (left : Usize),
      Ok (rules.Http1.client_eof_loop aR aM cB hH kK cC s num left)
        (fun after => Observed origin s → Observed origin after) := by
  apply rules.Http1.client_eof_loop.fixpoint_induct
    (motive := fun f => ∀ s num left, Ok (f s num left)
      (fun after => Observed origin s → Observed origin after))
  · exact Ok.admissible3 (fun s _ _ after => Observed origin s → Observed origin after)
  · intro f ih s num left after run h
    dsimp only at run
    split at run
    · obtain ⟨_, emitted, run⟩ := bind_eq_ok.mp run
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
      exact ih _ _ _ _ run (emit aR aM cB hH kK cC emitted h)
    · rw [← ok_eq_ok.mp run]
      exact h

theorem eofTail {ending} (t : EosGeneralTail aR aM cB hH kK cC s next ending)
    (h : Observed origin s) : Observed origin next := by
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
    Observed origin s → Observed origin next := by
  cases (client_rejected_iff aR aM cB hH kK cC _ _ _).mp run <;> grind only [→ (@emit origin), → (@close origin)]

theorem clientTunnel {status}
    (run : rules.Http1.client_tunnel aR aM cB hH kK cC s status = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (client_tunnel_iff aR aM cB hH kK cC _ _ _).mp run
  cases t
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.switched, → (@drop origin), → (@emit origin), → (@handOver origin)]

theorem clientUpgrade (run : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (client_upgrade_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.switched, → (@drop origin), → (@emit origin), → (@handOver origin)]

theorem invalidUpgrade (run : rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (client_invalid_upgrade_iff aR aM cB hH kK cC _ _).mp run
  exact fun h => close aR aM cB hH kK cC t.hcl (emit aR aM cB hH kK cC t.he1 h)

theorem proceed {status num}
    (run : clientInterimProceed aR aM cB hH kK cC s status num = ok next) :
    Observed origin s → Observed origin next := by
  unfold clientInterimProceed at run
  repeat' first | split at run | grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@emit origin), ok.injEq]

theorem clientInterim {status modern closes faulty after}
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern closes faulty after =
      ok next) : Observed origin s → Observed origin next := by
  cases (client_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@proceed origin), → (@active origin), → (@emit origin), → (@close origin), PendingFits,
      Http1EngineRules.rules_interim_received_eq, ok.injEq]

theorem clientFinal {exchange status kind modern closes explicit}
    (run : rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit =
      ok next) : Observed origin s → Observed origin next := by
  cases (client_final_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run with
  | empty _ t _ _ _ _ | body _ t _ _ _ _ =>
    cases t
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.finalReceived, → (@drop origin), → (@active origin), → (@stopBody origin), → (@emit origin),
      → (@finishReceive origin), ok.injEq]

theorem responseHead (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (response_head_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [→ (@clientUpgrade origin), → (@invalidUpgrade origin), → (@clientInterim origin), → (@clientTunnel origin), → (@clientFinal origin)]

theorem decoded {ev base} (run : rules.Http1.decoded aR aM cB hH kK cC s ev base = ok next)
    (report : Offer.Report s.decoder (some ev))
    (content : ∀ sp, ev = .Content sp → origin.carried = fun _ => True) :
    Observed origin s → Observed origin next := by
  cases (decoded_iff aR aM cB hH kK cC _ _ _ _).mp run
  case reqHead eq read =>
    subst ev
    exact fun h => serverHead aR aM cB hH kK cC read (report (.inl rfl)) h
  case rejHead err eq read =>
    subst ev
    exact fun h => serverRejected aR aM cB hH kK cC read (report (.inr ⟨err, rfl⟩)) h
  case contentBody =>
    rename_i sp eq _ _ _ _ _ _ _ _ _ _ data
    have transfer := receiveData aR aM cB hH kK cC (content sp eq) data
    intro h
    apply transfer
    exact ⟨h.1, h.2.1, h.2.2.1, by rw [content sp eq]; trivial⟩
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@responseHead origin), → (@clientRejected origin),
    → (@receiveEnd origin), → (@bodyFailure origin)]

theorem gaveUp (run : rules.Http1.gave_up aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (gave_up_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@clientRejected origin), → (@failBody origin)]

theorem release {whole done}
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases http1_release_segment_effect aR aM cB hH kK cC s next whole done run <;>
    subst next <;> exact id

theorem endStream {done} (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (end_of_stream_iff aR aM cB hH kK cC _ _).mp run
  case ran decodedStep tail eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    intro h
    apply eofTail aR aM cB hH kK cC tail
    cases decodedStep with
    | notStarted _ eq => rw [eq]; exact h
    | decNone _ _ _ ended _ eq =>
      rw [eq]
      exact h.decoder (h.ready.eof ended)
    | decEvent _ _ _ ended _ ev read =>
      have report := (h.ready.offer.eof ended).2
      have ready := h.ready.eof ended
      rw [ev] at report
      exact decoded aR aM cB hH kK cC read report (fun _ _ => rfl) (h.decoder ready)
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks]

private theorem stepRead {start : Engine} {held bytes rest step d i b}
    (t : ReadMsgStepPost aR aM cB hH kK cC s start next held bytes rest step d i b)
    (h : Observed origin.reading start) : Observed origin.reading next := by
  have report := (h.ready.offer.step t.dec_step).2
  have ready := h.ready.step t.dec_step
  cases t.disp with
  | noneStay _ _ eq =>
    rw [eq]
    exact h.decoder ready
  | noneGaveUp _ _ call =>
    exact gaveUp aR aM cB hH kK cC call (h.decoder ready)
  | someEvent _ ev read =>
    rw [ev] at report
    exact decoded aR aM cB hH kK cC read report (fun _ _ => rfl) (h.decoder ready)

theorem readMessage {done} (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (read_message_iff aR aM cB hH kK cC _ _).mp run
  case extra call eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    exact close aR aM cB hH kK cC (extra_effect aR aM cB hH kK cC _ _ call)
  case stepped t eq =>
    rw [(Prod.mk.inj eq).2]
    exact stepRead aR aM cB hH kK cC t
  case startedServer beginRead _ _ _ _ _ _ _ t eq =>
    rw [(Prod.mk.inj eq).2]
    intro h
    exact stepRead aR aM cB hH kK cC t (h.decoder (h.ready.begin beginRead))
  case startedClient beginRead _ _ _ _ _ _ _ t eq =>
    rw [(Prod.mk.inj eq).2]
    intro h
    exact stepRead aR aM cB hH kK cC t (h.decoder (h.ready.response beginRead))
  all_goals grind only [→ (@endStream origin), → (@release origin)]

theorem receive {done} (run : rules.Http1.receive aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (receive_iff aR aM cB hH kK cC _ _).mp run
  case discardUnread call _ =>
    cases (discard_iff aR aM cB hH kK cC _ _).mp call <;> rename_i act <;>
      rw [active_eq, ok.injEq] at act <;> intro h <;> exact ⟨by grind only [Observed, WriterSafe, ReaderSafe], by grind only [Observed, Tracks], trivial, trivial⟩
  case receiveData data => exact receiveData aR aM cB hH kK cC rfl data
  all_goals grind only [→ (@readMessage origin), → (@endStream origin), → (@release origin)]

theorem drive {done} (run : rules.Http1.drive aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (drive_iff aR aM cB hH kK cC _ _ _).mp run
  case tick tick =>
    cases (tick_iff aR aM cB hH kK cC _ _).mp tick <;> grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@emit origin)]
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@sendError origin), → (@continueNow origin), → (@finishServer origin), → (@stop origin)]

theorem advance {done} (run : rules.Http1.advance aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (advance_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → (@transport origin), → (@drive origin.reading), → (@receive origin), → (@release origin)]

end WriterSafe
end Http1EnginePorts
