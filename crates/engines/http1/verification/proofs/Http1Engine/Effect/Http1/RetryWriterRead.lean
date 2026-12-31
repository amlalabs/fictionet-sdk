import Http1Engine.Effect.Http1.RetryWriterHeads

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B : Type} {origin : Origin B} {H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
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
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.content, → (@active B origin), → (@emit B origin), ok.injEq]

theorem finishReceive {rd trailers}
    (run : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok next) :
    Observed origin s → Observed origin next := by
  cases (finish_receive_iff aR aM cB hH kK cC _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.contentEnd, → (@emit B origin), → (@close B origin), ok.injEq]

theorem receiveEnd {rd} (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (receive_end_iff aR aM cB hH kK cC _ _ _).mp run
  exact fun h => finishReceive aR aM cB hH kK cC t.hfr (active aR aM cB hH kK cC t.hact h)

theorem failBody {rd reason status} (right : status = errorStatusVal reason)
    (run : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok next) :
    Observed origin s → Observed origin next := by
  cases (fail_body_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.contentFailed, → (@emit B origin), → (@close B origin)]

theorem bodyFailure {rd err}
    (run : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (body_failure_iff aR aM cB hH kK cC _ _ _ _).mp run
  have status := t.status_eq
  rw [error_status_eq, ok.injEq] at status
  exact failBody aR aM cB hH kK cC status.symm t.fail_body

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
    exact failBody aR aM cB hH kK cC rfl (close_body_broken_effect aR aM cB hH kK cC _ _ rd run) h
  | bodyEof rd _ _ run =>
    obtain ⟨_, failed, rfl⟩ := body_eof_effect aR aM cB hH kK cC _ _ rd run
    have := failBody aR aM cB hH kK cC rfl failed h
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
  cases (client_rejected_iff aR aM cB hH kK cC _ _ _).mp run <;> grind only [→ (@emit B origin), → (@close B origin)]

theorem clientTunnel {status}
    (run : rules.Http1.client_tunnel aR aM cB hH kK cC s status = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (client_tunnel_iff aR aM cB hH kK cC _ _ _).mp run
  cases t
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.switched, → (@drop B origin), → (@emit B origin), → (@handOver B origin)]

theorem clientUpgrade (run : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (client_upgrade_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.switched, → (@drop B origin), → (@emit B origin), → (@handOver B origin)]

theorem invalidUpgrade (run : rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := (client_invalid_upgrade_iff aR aM cB hH kK cC _ _).mp run
  exact fun h => close aR aM cB hH kK cC t.hcl (emit aR aM cB hH kK cC t.he1 h)

theorem proceed {status num}
    (run : clientInterimProceed aR aM cB hH kK cC s status num = ok next) :
    Observed origin s → Observed origin next := by
  unfold clientInterimProceed at run
  repeat' first | split at run | grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@emit B origin), ok.injEq]

theorem clientInterim {status modern closes faulty after}
    (run : rules.Http1.client_interim aR aM cB hH kK cC s status modern closes faulty after =
      ok next) : Observed origin s → Observed origin next := by
  cases (client_interim_iff aR aM cB hH kK cC _ _ _ _ _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@proceed B origin), → (@active B origin), → (@emit B origin), → (@close B origin), PendingFits,
      Http1EngineRules.rules_interim_received_eq, ok.injEq]

private theorem finalPrefix {s5 : Engine} {exchange status kind modern closes}
    (t : ClientFinalPrefix aR aM cB hH kK cC s s5 exchange status kind modern closes)
    (h : Observed origin s) : Observed origin s5 := by
  have received := t.hfin
  have dropped := drop (origin := origin) aR aM cB hH kK cC t.hdrop
    (by grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.finalReceived])
  have active := active (origin := origin) aR aM cB hH kK cC t.hact
    (by grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady])
  have stopped := t.hstop
  have asked := t.he2
  split at stopped <;> split at asked <;>
    grind only [→ (@stopBody B origin), → (@emit B origin), t.he1, ok.injEq]

theorem clientFinal {exchange status kind modern closes explicit}
    (run : rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit =
      ok next) : Observed origin s → Observed origin next := by
  intro h
  cases (client_final_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run with
  | empty _ t _ _ _ finish =>
    exact finishReceive aR aM cB hH kK cC finish (finalPrefix aR aM cB hH kK cC t h)
  | body _ t _ _ _ same =>
    have := finalPrefix aR aM cB hH kK cC t h
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem responseHead (run : rules.Http1.response_head aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (response_head_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [→ (@clientUpgrade B origin), → (@invalidUpgrade B origin), → (@clientInterim B origin), → (@clientTunnel B origin), → (@clientFinal B origin)]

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
    have free := content sp eq
    have := receiveData aR aM cB hH kK cC free data
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@responseHead B origin), → (@clientRejected B origin),
    → (@receiveEnd B origin), → (@bodyFailure B origin)]

theorem gaveUp (run : rules.Http1.gave_up aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (gave_up_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@clientRejected B origin), → (@failBody B origin), errorStatusVal]

/-- Between turns of the reader only the octets are known. -/
private theorem reading_iff : Incoming origin.reading s ↔
    ∀ held, s.segment = some held → origin.octets held.bytes := by
  simp [Incoming, Origin.reading]

theorem release {whole done}
    (run : rules.Http1.release_segment aR aM cB hH kK cC s whole = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases http1_release_segment_effect aR aM cB hH kK cC s next whole done run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, reading_iff, EncoderReady]

theorem endStream {done} (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (end_of_stream_iff aR aM cB hH kK cC _ _).mp run
  case ran decodedStep tail eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    intro h
    apply eofTail aR aM cB hH kK cC tail
    cases decodedStep with
    | skipped _ eq => rw [eq]; exact h
    | decNone _ _ _ ended _ eq =>
      rw [eq]
      exact h.decoder (h.ready.eof ended)
    | decEvent _ _ _ ended _ ev read =>
      have report := (h.ready.offer.eof ended).2
      have ready := h.ready.eof ended
      rw [ev] at report
      exact decoded aR aM cB hH kK cC read report (fun _ _ => rfl) (h.decoder ready)
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

/-- A read moves the position in the held range and never clears `overrun`. -/
private theorem moved {d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    {held : Held B} {below reading overrun} (i : Usize) (h : Observed origin.reading s)
    (ready : DecoderPath d) (taken : s.segment = some held) (stays : overrun = false → s.overrun = false) :
    Observed origin.reading { s with decoder := d, segment := some { held with «at» := i }, below, reading, overrun } := by
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, reading_iff, EncoderReady]

private theorem stepRead {start : Engine} {held bytes rest step d i b}
    (t : ReadMsgStepPost aR aM cB hH kK cC s start next held bytes rest step d i b)
    (same : start.segment = s.segment)
    (h : Observed origin.reading start) : Observed origin.reading next := by
  have taken := same.trans t.seg_eq
  have report := (h.ready.offer.step t.dec_step).2
  have ready := h.ready.step t.dec_step
  cases t.disp with
  | noneStay _ _ eq =>
    rw [eq]
    exact moved i h ready taken (by split <;> simp)
  | noneGaveUp _ _ call =>
    exact gaveUp aR aM cB hH kK cC call (moved i h ready taken id)
  | someEvent _ ev read =>
    rw [ev] at report
    exact decoded aR aM cB hH kK cC read report (fun _ _ => rfl) (moved i h ready taken id)

theorem readMessage {done} (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (read_message_iff aR aM cB hH kK cC _ _).mp run
  case extra call eq =>
    have same := (Prod.mk.inj eq).2
    subst next
    exact close aR aM cB hH kK cC (extra_effect aR aM cB hH kK cC _ _ call)
  case stepped t eq =>
    rw [(Prod.mk.inj eq).2]
    exact stepRead aR aM cB hH kK cC t rfl
  case startedServer beginRead _ _ _ _ _ _ _ t eq =>
    rw [(Prod.mk.inj eq).2]
    intro h
    exact stepRead aR aM cB hH kK cC t rfl (h.decoder (h.ready.begin beginRead))
  case startedClient beginRead _ _ _ _ _ _ _ t eq =>
    rw [(Prod.mk.inj eq).2]
    intro h
    exact stepRead aR aM cB hH kK cC t rfl (h.decoder (h.ready.response beginRead))
  all_goals grind only [→ (@endStream B origin), → (@release B origin)]

theorem receive {done} (run : rules.Http1.receive aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (receive_iff aR aM cB hH kK cC _ _).mp run
  case discardUnread call _ =>
    cases (discard_iff aR aM cB hH kK cC _ _).mp call <;> rename_i act <;>
      rw [active_eq, ok.injEq] at act <;>
      grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, reading_iff, EncoderReady]
  case receiveData data => exact receiveData aR aM cB hH kK cC rfl data
  all_goals grind only [→ (@readMessage B origin), → (@endStream B origin), → (@release B origin)]

theorem drive {done} (run : rules.Http1.drive aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (drive_iff aR aM cB hH kK cC _ _ _).mp run
  case tick tick =>
    cases (tick_iff aR aM cB hH kK cC _ _).mp tick <;> grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@emit B origin)]
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@sendError B origin), → (@continueNow B origin), → (@finishServer B origin), → (@stop B origin)]

theorem advance {done} (run : rules.Http1.advance aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin.reading s → Observed origin.reading next := by
  cases (advance_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@transport B origin), → (@drive B origin.reading), → (@receive B origin), → (@release B origin)]

end WriterSafe
end Http1EnginePorts
