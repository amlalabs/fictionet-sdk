import TlsTranscriptHistory

/-! # Post-handshake authentication follows the log

RFC 8446 sections 4.4.1 and 4.6.2: a post-handshake Certificate,
CertificateVerify and Finished cover the main handshake through the
client's Finished, then the CertificateRequest they answer, then the
client's messages of this answer before them. The engine keeps these bytes
in `State.initialTranscript` and `AuthResponse.transcript`; the protocol
reads them off the log (`Tls.AuthContext.Bound`). `PostHeld` says the two
agree once the connection is connected, and every labeled step keeps it.
-/

namespace TlsEngine

/-! ## Protocol facts about logs -/

/-- The client's messages of a log from index `j` on. -/
def clientPart (history : List Tls.HandshakeEvent) (j : Nat) : List Tls.HandshakeEvent :=
  (history.drop j).filter fun e => !e.fromServer

/-- The client Certificate an event carries, if any. -/
def clientCertOf (e : Tls.HandshakeEvent) : Option Certificate :=
  match e.fromServer, e.body with
  | false, .certificate c => some c
  | _, _ => none

/-- The server CertificateRequest an event carries, if any. -/
def serverRequestOf (e : Tls.HandshakeEvent) : Option CertificateRequest :=
  match e.fromServer, e.body with
  | true, .certificateRequest cr => some cr
  | _, _ => none

theorem certificates_snoc (h : List Tls.HandshakeEvent) (e : Tls.HandshakeEvent) :
    Tls.historyCertificates false (h ++ [e]) = Tls.historyCertificates false h ++ (clientCertOf e).toList := by
  rcases e with ⟨fs, b⟩
  unfold Tls.historyCertificates
  rw [List.filterMap_append]
  cases fs <;> cases b <;> simp [clientCertOf]

/-- Section 4.6.2: appending a message to the log appends the request it
carries to the outstanding requests, and a client Certificate removes the
requests it answers. -/
theorem outstanding_snoc (h : List Tls.HandshakeEvent) (e : Tls.HandshakeEvent) :
    Tls.outstandingRequests (h ++ [e]) =
      (match clientCertOf e with
       | some c => (Tls.outstandingRequests h).filter fun cr => cr.context != c.context
       | none => Tls.outstandingRequests h) ++ (serverRequestOf e).toList := by
  induction h with
  | nil =>
    rcases e with ⟨fs, b⟩
    cases fs <;> cases b <;> simp [Tls.outstandingRequests, clientCertOf, serverRequestOf,
      Tls.historyCertificates]
  | cons a t ih =>
    rw [List.cons_append]
    conv_lhs => unfold Tls.outstandingRequests
    conv_rhs => unfold Tls.outstandingRequests
    rw [ih, certificates_snoc]
    rcases a with ⟨fa, ba⟩
    cases fa <;> cases ba <;> simp only
    rename_i cr
    cases hc : clientCertOf e with
    | none => simp only [Option.toList_none, List.append_nil]; split <;> simp
    | some c =>
      simp only [Option.toList_some, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      by_cases hany : (Tls.historyCertificates false t).any (fun c' => c'.context == cr.context) = true
      · simp [hany]
      · simp only [hany, Bool.false_or, Bool.false_eq_true, ite_false]
        by_cases same : c.context = cr.context
        · simp [same]
        · have : (c.context == cr.context) = false := by simpa using same
          simp [this, Ne.symm same]

/-- An outstanding request is one the server sent. -/
theorem outstanding_mem {h : List Tls.HandshakeEvent} {cr : CertificateRequest}
    (mem : cr ∈ Tls.outstandingRequests h) : (⟨true, .certificateRequest cr⟩ : Tls.HandshakeEvent) ∈ h := by
  induction h with
  | nil => simp [Tls.outstandingRequests] at mem
  | cons a t ih =>
    unfold Tls.outstandingRequests at mem
    rcases a with ⟨fa, ba⟩
    cases fa <;> cases ba <;> simp only at mem <;>
      first
      | exact List.mem_cons_of_mem _ (ih mem)
      | (split at mem
         · exact List.mem_cons_of_mem _ (ih mem)
         · rcases List.mem_cons.mp mem with rfl | mem
           · exact List.mem_cons_self
           · exact List.mem_cons_of_mem _ (ih mem))

/-- Section 4.4.1: past index 1 the transcript is the plain concatenation. -/
theorem transcriptBytes_append_long (f : Bytes → Bytes) (msgs more : List Tls.Handshake)
    (two : 2 ≤ msgs.length) :
    Tls.transcriptBytes f (msgs ++ more) = Tls.transcriptBytes f msgs ++ more.flatMap Tls.handshakeG.enc := by
  match msgs, two with
  | a :: b :: rest, _ =>
    simp only [List.cons_append, Tls.transcriptBytes]
    split <;> simp

/-- The main transcript only grows. -/
theorem mainHistory_mono (h : List Tls.HandshakeEvent) (e : Tls.HandshakeEvent) :
    ∀ x ∈ Tls.mainHistory h, x ∈ Tls.mainHistory (h ++ [e]) := by
  intro x hx
  by_cases done : Tls.MainComplete h
  · rwa [mainHistory_append_complete done]
  · rw [mainHistory_append_open done]
    exact List.mem_append_left _ hx

/-- Section 4.4.1: a complete main transcript ends with the client's Finished. -/
theorem mainHistory_complete_last {h : List Tls.HandshakeEvent} (done : Tls.MainComplete h) :
    ∃ pre v, Tls.mainHistory h = pre ++ [⟨false, .finished v⟩] := by
  induction h with
  | nil => exact absurd done not_mainComplete_nil
  | cons a t ih =>
    have unf : Tls.mainHistory (a :: t) = if Skipped a then Tls.mainHistory t
        else a :: (if ClientFinishedEvent a then [] else Tls.mainHistory t) := by
      rfl
    rw [unf]
    by_cases fin : ClientFinishedEvent a = true
    · have notSkip : Skipped a = false := by
        rcases a with ⟨fa, ba⟩
        cases ba <;> simp_all [Skipped, ClientFinishedEvent, Tls.Body.msgType, Tls.HsType.finished,
          Tls.HsType.keyUpdate, Tls.HsType.newSessionTicket]
      rcases a with ⟨fa, ba⟩
      cases ba <;> simp_all [ClientFinishedEvent, Tls.Body.msgType, Tls.HsType.finished,
        Tls.HsType.clientHello, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
        Tls.HsType.certificateRequest, Tls.HsType.certificate, Tls.HsType.certificateVerify,
        Tls.HsType.endOfEarlyData, Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate]
      exact ⟨[], _, rfl⟩
    · have rest : Tls.MainComplete t := by
        rcases (mainComplete_cons a t).mp done with f | d
        · exact absurd f fin
        · exact d
      obtain ⟨pre, v, eq⟩ := ih rest
      simp only [Bool.not_eq_true] at fin
      cases Skipped a
      · exact ⟨a :: pre, v, by simp [fin, eq]⟩
      · exact ⟨pre, v, by simp [eq]⟩

/-- Sections 4 and 4.4.1: once the server's main Finished is in a replayed
log, it is in the main transcript. -/
theorem _root_.Tls.HandshakeHistory.serverFinishedMem {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) (sf : s.serverFinished) :
    ∃ v, (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ Tls.mainHistory h := by
  induction hh with
  | start => simp [Tls.HandshakeProgress.serverFinished] at sf
  | step history s next e hh' step ih =>
    by_cases sfs : s.serverFinished
    · obtain ⟨v, hv⟩ := ih sfs
      exact ⟨v, mainHistory_mono history e _ hv⟩
    · cases step with
      | serverFinished v st =>
        have open_ : ¬ Tls.MainComplete history := fun d => by
          have := hh'.mainComplete_iff.mp d
          rw [st] at this
          cases this
        refine ⟨v, ?_⟩
        rw [mainHistory_append_open open_]
        simp [Skipped, Tls.Body.msgType, Tls.HsType.finished, Tls.HsType.keyUpdate,
          Tls.HsType.newSessionTicket]
      | encryptedExtensions _ _ _ =>
        exfalso
        simp only [Tls.HandshakeProgress.serverFinished] at sf
        split at sf <;> simp at sf
      | _ =>
        exfalso
        simp_all [Tls.HandshakeProgress.serverFinished]

/-- Section 4.4.1: the main transcript of a complete replayed log holds the
server's Finished and ends with the client's, and so holds exactly two
Finished messages. -/
theorem _root_.Tls.HandshakeHistory.mainFinished {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) (done : Tls.MainComplete h) :
    ((Tls.historyMessages (Tls.mainHistory h)).map (·.msgType)).getLast? = some Tls.HsType.finished ∧
      (((Tls.historyMessages (Tls.mainHistory h)).map (·.msgType)).filter
        (· == Tls.HsType.finished)).length = 2 ∧
      2 ≤ (Tls.mainHistory h).length := by
  obtain ⟨pre, v, eq⟩ := mainHistory_complete_last done
  have conn := hh.mainComplete_iff.mp done
  obtain ⟨u, mem⟩ := hh.serverFinishedMem (by simp [Tls.HandshakeProgress.serverFinished, conn])
  rw [eq] at mem
  have inPre : (⟨true, .finished u⟩ : Tls.HandshakeEvent) ∈ pre := by
    rcases List.mem_append.mp mem with m | m
    · exact m
    · simp at m
  obtain ⟨k, _, sub⟩ := hh.ordered
  have le2 := ((sub.trans (List.take_sublist _ _)).filter (· == Tls.HsType.finished)).length_le
  have orderTwo : (Tls.transcriptOrder.filter (· == Tls.HsType.finished)).length = 2 := by decide
  rw [orderTwo] at le2
  rw [eq] at le2 ⊢
  have preFin : 1 ≤ (((Tls.historyMessages pre).map (·.msgType)).filter (· == Tls.HsType.finished)).length := by
    apply List.length_pos_of_mem (a := Tls.HsType.finished)
    simp only [List.mem_filter, List.mem_map, beq_self_eq_true, and_true, Tls.historyMessages]
    exact ⟨_, ⟨_, inPre, rfl⟩, rfl⟩
  have prePos : 1 ≤ pre.length := List.length_pos_of_mem inPre
  refine ⟨by simp [Tls.historyMessages, Tls.HandshakeEvent.message, Tls.Body.msgType], ?_,
    by simp; omega⟩
  simp only [Tls.historyMessages, List.map_append, List.filter_append, List.length_append] at le2 preFin ⊢
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, Tls.HandshakeEvent.message,
    Tls.Body.msgType, beq_self_eq_true, ite_true, List.length_singleton] at le2 ⊢
  omega

/-! ## Engine facts -/

section Fields

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem commit_initialTranscript (c : State) (s : Side) (m : Body) (phase : Phase) :
    (commitMessage w k cfg c s m phase).initialTranscript =
      match m with
      | .finished _ => if c.phase = .connected ∨ s = .server then c.initialTranscript
          else c.transcript ++ w.encode m
      | _ => c.initialTranscript := by
  rw [commitMessage_proj State.initialTranscript (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;> simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
    startResponse] <;> (repeat' split) <;> simp_all

theorem commit_clientApplicationSecret {c : State} {s : Side} {m : Body} {phase : Phase}
    (nb : boundaryMessage m = false) :
    (commitMessage w k cfg c s m phase).clientApplicationSecret = c.clientApplicationSecret := by
  rw [commitMessage_proj State.clientApplicationSecret (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;> simp only [boundaryMessage, Bool.true_eq_false] at nb <;>
    simp only [applyMessage, startResponse] <;> (repeat' split) <;> simp

end Fields

/-! ## The invariant -/

/-- RFC 8446 sections 4.4.1 and 4.6.2: a post-handshake response in progress
answers the request `r.request` with the client Certificate at index `j` of
the log, sent once the main handshake was complete while the request was
outstanding. The client's messages from there on are that Certificate and
at most a CertificateVerify, and the response's transcript is the main
transcript, the request, then those messages. -/
def ResponseHeld (w : Codec) (initial : Bytes) (history : List Tls.HandshakeEvent)
    (r : AuthResponse) : Prop :=
  ∃ j cert, history[j]? = some ⟨false, .certificate cert⟩ ∧ Tls.MainComplete (history.take j) ∧
    r.request ∈ Tls.outstandingRequests (history.take j) ∧ cert.context = r.request.context ∧
    r.certificate = some cert ∧
    ((clientPart history j).map (·.body.msgType) = [Tls.HsType.certificate] ∨
      (clientPart history j).map (·.body.msgType) = [Tls.HsType.certificate, Tls.HsType.certificateVerify]) ∧
    (r.awaitingVerify = true → (clientPart history j).map (·.body.msgType) = [Tls.HsType.certificate]) ∧
    r.transcript = initial ++ w.encode (.certificateRequest r.request) ++
      (Tls.historyMessages (clientPart history j)).flatMap Tls.handshakeG.enc

/-- RFC 8446 sections 4.4.1 and 4.6.2: before the connection is connected no
post-handshake request is held; once it is, the engine's initial transcript
is the protocol's main transcript of the log, every held request is
outstanding in the log, and a response in progress is `ResponseHeld`. -/
def PostHeld (w : Codec) (k : Crypto) (c : State) (history : List Tls.HandshakeEvent) : Prop :=
  c.failed = false →
    (c.phase ≠ .connected → c.requests = []) ∧
    (c.phase = .connected →
      c.initialTranscript =
          Tls.transcriptBytes (k.hash c.hash) (Tls.historyMessages (Tls.mainHistory history)) ∧
        (∀ req ∈ c.requests, req ∈ Tls.outstandingRequests history) ∧
        ∀ r, c.response = some r → ResponseHeld w c.initialTranscript history r)

theorem PostHeld.start (w : Codec) (k : Crypto) (now : Nat) :
    PostHeld w k ({ nowMs := now } : State) [] :=
  fun _ => ⟨fun _ => rfl, fun h => by cases h⟩

/-- A later message of the server leaves a response's facts unchanged. -/
theorem ResponseHeld.server {w : Codec} {initial : Bytes} {history : List Tls.HandshakeEvent}
    {r : AuthResponse} (held : ResponseHeld w initial history r) {e : Tls.HandshakeEvent}
    (server : e.fromServer = true) : ResponseHeld w initial (history ++ [e]) r := by
  obtain ⟨j, cert, at_, done, out, ctx, rc, types, verify, tx⟩ := held
  have lt : j < history.length := (List.getElem?_eq_some_iff.mp at_).1
  have part : clientPart (history ++ [e]) j = clientPart history j := by
    simp [clientPart, List.drop_append_of_le_length (Nat.le_of_lt lt), server]
  have take : (history ++ [e]).take j = history.take j :=
    List.take_append_of_le_length (Nat.le_of_lt lt)
  exact ⟨j, cert, by rw [List.getElem?_append_left lt]; exact at_, take ▸ done, take ▸ out, ctx, rc,
    part ▸ types, part ▸ verify, part ▸ tx⟩

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem PostHeld.commit {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr))
    (inv : PostHeld w k c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) :
    PostHeld w k (commitMessage w k cfg c s m phase) (hist tr ++ [messageEvent s m]) := by
  intro _
  obtain ⟨tx, _, _, _, _, _, resp⟩ := tinv running
  obtain ⟨hh, _, _⟩ := rep.2 running
  obtain ⟨before, after⟩ := inv running
  have complete : Tls.MainComplete (hist tr) ↔ c.phase = .connected := by
    rw [hh.mainComplete_iff]
    exact stageOf_connected c
  rw [commitMessage_phase]
  by_cases conn : c.phase = .connected
  · -- Connected: the main transcript is fixed.
    have p := nextPhase_connected order conn
    subst p
    obtain ⟨itx, reqs, held⟩ := after conn
    have notSh : ∀ sh, m ≠ .serverHello sh := by
      rintro sh rfl
      rw [(nextPhase_serverHello order).2.1] at conn
      cases conn
    refine ⟨fun h => absurd rfl h, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [commit_initialTranscript, commit_hash, applyMessage_hash_other _ _ notSh,
        mainHistory_append_complete (complete.mpr conn)]
      cases m <;> simp [conn, itx]
    · rw [commit_requests, outstanding_snoc]
      intro req mem
      cases m with
      | certificateRequest cr =>
        simp only [conn, ite_true, List.mem_append, List.mem_singleton] at mem
        have server := (nextPhase_certificateRequest order).1
        subst server
        rcases mem with mem | rfl
        · simpa [clientCertOf, serverRequestOf, messageEvent] using Or.inl (reqs req mem)
        · simp [clientCertOf, serverRequestOf, messageEvent]
      | certificate cert =>
        rcases nextPhase_certificate order with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨client, _, _⟩
        · rcases h with h | h <;> simp [h] at conn
        · rcases h with h | h <;> simp [h] at conn
        subst client
        simp only [conn, ite_true] at mem
        rw [show clientCertOf (messageEvent .client (.certificate cert)) = some cert from rfl,
          show serverRequestOf (messageEvent .client (.certificate cert)) = none from rfl]
        simp only [Option.toList_none, List.append_nil, List.mem_filter]
        unfold startResponse at mem
        split at mem
        · rename_i none_
          refine ⟨reqs req mem, ?_⟩
          have := List.find?_eq_none.mp none_ req mem
          simpa using this
        · simp only [List.mem_filter] at mem
          exact ⟨reqs req mem.1, mem.2⟩
      | _ =>
        simp only [clientCertOf, serverRequestOf, messageEvent] at mem ⊢
        all_goals (try (cases s <;> simpa using reqs req mem))
    · intro r hr
      rw [commit_response] at hr
      rw [commit_initialTranscript]
      cases m with
      | certificate cert =>
        simp only [conn, ite_true] at hr ⊢
        have client : s = .client := by
          rcases nextPhase_certificate order with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨client, _, _⟩
          · rcases h with h | h <;> simp [h] at conn
          · rcases h with h | h <;> simp [h] at conn
          · exact client
        subst client
        cases found : c.requests.find? (fun q => q.context == cert.context) with
        | none =>
          have idle : c.response = none := by
            simp only [nextPhase, conn] at order
            split at order <;> simp_all
          unfold startResponse at hr
          rw [found] at hr
          rw [idle] at hr
          cases hr
        | some req =>
          rw [(startResponse_found found).2] at hr
          cases hr
          have reqMem := List.mem_of_find?_eq_some found
          have ctx : req.context = cert.context := by simpa using List.find?_some found
          refine ⟨(hist tr).length, cert, by simp [messageEvent], by simpa using complete.mpr conn,
            by simpa using reqs req reqMem, ctx.symm, rfl, ?_, ?_, ?_⟩
          · left; simp [clientPart, messageEvent, Tls.Body.msgType]
          · intro _; simp [clientPart, messageEvent, Tls.Body.msgType]
          · simp [clientPart, messageEvent, Tls.historyMessages]
            rfl
      | certificateVerify cv =>
        simp only [conn, ite_true, Option.map_eq_some_iff] at hr
        obtain ⟨r0, h0, rfl⟩ := hr
        have client : s = .client := by
          rcases nextPhase_certificateVerify order with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨client, _, _⟩
          · simp [h] at conn
          · simp [h] at conn
          · exact client
        subst client
        have awaiting : r0.awaitingVerify = true := by
          simp only [nextPhase, conn, h0] at order
          split at order <;> simp_all
        obtain ⟨j, cert, at_, done, out, ctx, rc, _, verify, rtx⟩ := held r0 h0
        have lt : j < (hist tr).length := (List.getElem?_eq_some_iff.mp at_).1
        have part : clientPart (hist tr ++ [messageEvent .client (.certificateVerify cv)]) j =
            clientPart (hist tr) j ++ [messageEvent .client (.certificateVerify cv)] := by
          simp [clientPart, List.drop_append_of_le_length (Nat.le_of_lt lt), messageEvent]
        have take : (hist tr ++ [messageEvent .client (.certificateVerify cv)]).take j = (hist tr).take j :=
          List.take_append_of_le_length (Nat.le_of_lt lt)
        refine ⟨j, cert, by rw [List.getElem?_append_left lt]; exact at_, take ▸ done, take ▸ out, ctx, rc,
          Or.inr ?_, fun h => absurd h (by simp), ?_⟩
        · rw [part, List.map_append, verify awaiting]
          simp [messageEvent, Tls.Body.msgType]
        · simp only [rtx, part, Tls.historyMessages, List.map_append, List.flatMap_append,
            List.append_assoc]
          simp [messageEvent]
          rfl
      | finished v => simp [conn] at hr
      | certificateRequest cr =>
        have server := (nextPhase_certificateRequest order).1
        subst server
        exact (held r hr).server (by simp [messageEvent])
      | newSessionTicket t =>
        have server := (nextPhase_newSessionTicket order).1
        subst server
        exact (held r hr).server (by simp [messageEvent])
      | keyUpdate q =>
        cases s with
        | server => exact (held r hr).server (by simp [messageEvent])
        | client =>
          have := ((nextPhase_keyUpdate order).2.2 rfl).2
          rw [this] at hr
          cases hr
      | _ => simp [nextPhase, conn] at order
  · -- Not yet connected: no request is held.
    have reqs0 := before conn
    have resp0 := resp conn
    refine ⟨fun _ => ?_, fun nowConn => ?_⟩
    · rw [commit_requests]
      cases m <;> simp [conn, reqs0]
    · subst nowConn
      -- Only the client's main Finished connects.
      have fin : ∃ v, m = .finished v ∧ s = .client := by
        cases m with
        | finished v =>
          rcases nextPhase_finished order with ⟨_, _, h⟩ | ⟨client, _⟩
          · cases h
          · exact ⟨v, rfl, client⟩
        | certificateRequest cr =>
          rcases (nextPhase_certificateRequest order).2 with ⟨_, h⟩ | ⟨h, _⟩
          · cases h
          · exact absurd h conn
        | certificate cert =>
          rcases nextPhase_certificate order with ⟨_, _, h⟩ | ⟨_, _, h | h⟩ | ⟨_, h, _⟩
          · cases h
          · cases h
          · cases h
          · exact absurd h conn
        | certificateVerify cv =>
          rcases nextPhase_certificateVerify order with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
          · cases h
          · cases h
          · exact absurd h conn
        | newSessionTicket t => exact absurd (nextPhase_newSessionTicket order).2.1.symm conn
        | keyUpdate q => exact absurd (nextPhase_keyUpdate order).1.symm conn
        | clientHello ch => have := (nextPhase_clientHello order).2.2; cases this
        | serverHello sh => rcases (nextPhase_serverHello order).2.2 with h | h <;> cases h
        | encryptedExtensions es => have := (nextPhase_encryptedExtensions order).2.2; cases this
        | endOfEarlyData => rcases (nextPhase_endOfEarlyData order).2.2 with h | h <;> cases h
      obtain ⟨v, rfl, rfl⟩ := fin
      have open_ : ¬ Tls.MainComplete (hist tr) := fun d => conn (complete.mp d)
      refine ⟨?_, ?_, ?_⟩
      · rw [commit_initialTranscript, commit_hash, applyMessage_hash_other _ _ (by simp),
          mainHistory_append_open open_]
        simp only [conn, reduceCtorEq, or_self, ite_false]
        rw [ite_eq_right (by simp [Skipped, messageEvent, Tls.Body.msgType, Tls.HsType.finished,
            Tls.HsType.keyUpdate, Tls.HsType.newSessionTicket]),
          Tls.historyMessages, List.map_append, List.map_singleton,
          transcriptBytes_snoc _ _ _ (by simp [Tls.Handshake.isRetry, Tls.HandshakeEvent.message,
            messageEvent, Tls.Body.msgType, Tls.HsType.finished, Tls.HsType.serverHello]),
          tx]
        rfl
      · rw [commit_requests]
        simp [reqs0]
      · intro r hr
        rw [commit_response] at hr
        simp [conn, resp0] at hr

end Commit

/-! ## Every labeled step keeps the invariant -/

/-- The fields `PostHeld` reads. -/
structure PKeeps (c d : State) : Prop where
  phase : d.phase = c.phase
  hash : d.hash = c.hash
  requests : d.requests = c.requests
  response : d.response = c.response
  initialTranscript : d.initialTranscript = c.initialTranscript

theorem PostHeld.keep {w : Codec} {k : Crypto} {c d : State} {history : List Tls.HandshakeEvent}
    (inv : PostHeld w k c history) (keep : d.failed = false → c.failed = false ∧ PKeeps c d) :
    PostHeld w k d history := by
  intro f
  obtain ⟨cf, v⟩ := keep f
  obtain ⟨before, after⟩ := inv cf
  refine ⟨fun h => by rw [v.requests]; exact before (v.phase ▸ h), fun h => ?_⟩
  obtain ⟨itx, reqs, held⟩ := after (v.phase ▸ h)
  exact ⟨by rw [v.initialTranscript, v.hash]; exact itx, fun req m => reqs req (v.requests ▸ m),
    fun r hr => by rw [v.initialTranscript]; exact held r (v.response ▸ hr)⟩

theorem PostHeld.quiet {w : Codec} {k : Crypto} {c d : State} {tr : List Tls.RuntimeStep}
    {obs : List Obs} (inv : PostHeld w k c (hist tr)) (quiet : obsEvents obs = [])
    (keep : d.failed = false → c.failed = false ∧ PKeeps c d) (snap : List Bytes) :
    PostHeld w k d (hist (pushAll snap tr obs)) := by
  rw [hist_pushAll, quiet, List.append_nil]
  exact inv.keep keep

theorem PKeeps.write {c d : State} (same : SameButWrite c d) : PKeeps c d := by
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem PKeeps.refl (c : State) : PKeeps c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem commit_pkeeps {w : Codec} {k : Crypto} {cfg : Config} {c d : State} (s : Side) (m : Body)
    (phase : Phase) (same : SameButWrite c d) :
    PKeeps (commitMessage w k cfg c s m phase) (commitMessage w k cfg d s m phase) := by
  unfold SameButWrite at same
  rw [same]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [commit_hash, commit_hash]
    cases m <;>
      simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
        startResponse] <;>
      (repeat' split) <;> rfl
  · rw [commit_requests, commit_requests]
    cases m <;> try rfl
    all_goals simp only [startResponse]; (repeat' split) <;> rfl
  · rw [commit_response, commit_response]
    cases m <;> try rfl
    all_goals simp only [startResponse]; (repeat' split) <;> rfl
  · rw [commit_initialTranscript, commit_initialTranscript]

theorem AbortL.postHeld {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep}
    (abort : AbortL w k cfg c a d effects obs) (inv : PostHeld w k c (hist tr))
    (snap : List Bytes) : PostHeld w k d (hist (pushAll snap tr obs)) :=
  inv.quiet (by cases abort <;> rfl) (fun f => by cases abort <;> simp [erase] at f) snap

section Steps

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem PostHeld.committed {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr))
    (inv : PostHeld w k c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) (snap : List Bytes) :
    PostHeld w k (commitMessage w k cfg c s m phase)
      (hist (pushAll snap tr (committedObs w cfg c s m))) := by
  rw [hist_pushAll, committed_events]
  exact inv.commit rep tinv running order

theorem ConsumeL.postHeld {c d : State} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} {work : Nat} (consumed : ConsumeL w k cfg c bytes d effects obs work)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : PostHeld w k c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    PostHeld w k d (hist (pushAll snap tr obs)) := by
  induction consumed generalizing tr with
  | empty c => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | «prefix» c bytes _ _ => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | message c d e bytes frame rest m first tail obs work _ decoded received _ ih =>
    cases received with
    | accept phase order checked _ =>
      rw [pushAll_append]
      exact ih (rep.commit ext retryRandom running order checked snap)
        (tinv.committed retryRandom rep running order checked (framing.1 _ _ _ decoded).2 snap)
        (inv.committed rep tinv running order snap)
        (by rw [commit_failed]; exact running)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap

theorem DeliverL.postHeld {c d : State} {kind : UInt8} {bytes : Bytes}
    {effects : List Effect} {obs : List Obs} (delivered : DeliverL w k cfg c kind bytes d effects obs)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : PostHeld w k c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    PostHeld w k d (hist (pushAll snap tr obs)) := by
  cases delivered with
  | handshake _ _ _ _ _ _ _ consumed =>
    exact consumed.postHeld framing ext retryRandom rep tinv inv running snap
  | application => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | canceledData => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | closure => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | canceled => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | fatal => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | rejected _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap

theorem ReceiveRecordL.postHeld {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (received : ReceiveRecordL w k cfg c r d effects obs)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : PostHeld w k c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    PostHeld w k d (hist (pushAll snap tr obs)) := by
  cases received with
  | ccs => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | plain _ _ _ _ _ _ _ delivered =>
    exact delivered.postHeld framing ext retryRandom rep tinv inv running snap
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    have v : Keeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have tv : TKeeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have pv : PKeeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have f : (bumpRead cfg { c with earlySkipEnded := true }).failed = c.failed := by
      unfold bumpRead; split <;> rfl
    exact delivered.postHeld framing ext retryRandom (rep.keep v f)
      (tinv.keep (fun g => ⟨f ▸ g, tv⟩)) (inv.keep (fun g => ⟨f ▸ g, pv⟩)) (f.trans running) snap
  | handshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    exact delivered.postHeld framing ext retryRandom
      (rep.keep (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl)
      (tinv.keep (fun g => ⟨g, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
      (inv.keep (fun g => ⟨g, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)) running snap
  | badHeader _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | badMac _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | badHandshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | skip => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | exhausted _ _ _ _ _ abort => exact abort.postHeld inv snap

theorem LocalFlightL.postHeld {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : PostHeld w k c (hist tr))
    (running : c.failed = false) (snap : List Bytes) :
    PostHeld w k d (hist (pushAll snap tr obs)) := by
  induction flight generalizing tr with
  | last c m phase order checked _ enc =>
    exact inv.committed rep tinv running order snap
  | more c d m rest phase effects obs _ order checked _ enc _ ih =>
    rw [pushAll_append]
    exact ih (rep.commit ext retryRandom running order checked snap)
      (tinv.committed retryRandom rep running order checked enc snap)
      (inv.committed rep tinv running order snap)
      (by rw [commit_failed]; exact running)

theorem StepL.postHeld {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) {tr : List Tls.RuntimeStep}
    (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (tinv : TranscriptHeld k c (hist tr)) (inv : PostHeld w k c (hist tr))
    (snap : List Bytes) : PostHeld w k d (hist (pushAll snap tr obs)) := by
  cases step with
  | receive _ _ _ _ _ running _ _ _ received =>
    exact received.postHeld framing ext retryRandom rep tinv inv running snap
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | ignored => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | send sent m phase _ running _ _ order checked _ enc chunks _ _ _ emit =>
    refine emit.preserve (fun s => PostHeld w k s _) (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)) ?_
    have committed := inv.committed rep tinv running order (cfg := cfg) snap
    have v := commit_pkeeps (w := w) (k := k) (cfg := cfg) cfg.side m phase chunks.same
    exact committed.keep (fun _ => ⟨by rw [commit_failed]; exact running, v⟩)
  | sendFlight planned sent _ _ _ _ running _ _ flight _ _ _ _ emit =>
    refine emit.preserve (fun s => PostHeld w k s _) (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)) ?_
    have held := flight.postHeld ext retryRandom rep tinv inv running snap
    exact held.keep (d := sentFlight c planned sent) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩)
  | abortNegotiation _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.postHeld inv snap
  | share => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | flush => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | application d _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, PKeeps.write sent.same⟩) snap
  | earlyApplication d _ _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := PKeeps.write sent.same; exact ⟨this.phase, this.hash, this.requests, this.response,
        this.initialTranscript⟩⟩) snap
  | ccs => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | close d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := PKeeps.write sent.same; exact ⟨this.phase, this.hash, this.requests, this.response,
        this.initialTranscript⟩⟩) snap
  | cancel d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := PKeeps.write sent.same; exact ⟨this.phase, this.hash, this.requests, this.response,
        this.initialTranscript⟩⟩) snap
  | cleanEnd => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | truncatedEnd => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | transportFailure =>
    exact inv.quiet (by split <;> rfl) (fun f => by simp [erase] at f) snap
  | internalFailure _ _ _ _ abort => exact abort.postHeld inv snap
  | tick =>
    exact inv.quiet (by simp [tickObs, obsEvents]) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | exporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | earlyExporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩) snap

end Steps

/-- RFC 8446 sections 4.4.1 and 4.6.2: at every state of a run that has not
failed, post-handshake requests and responses follow the run's log. -/
theorem LabeledRun.postHeld {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) : ∀ n, PostHeld w k (r.states n) (hist (r.trace n))
  | 0 => by
    rw [r.initial]
    exact PostHeld.start w k cfg.startTimeMs
  | n + 1 => (r.labeled n).postHeld r.supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      r.supported.codecExtensions r.supported.retryRandom (r.replays n) (r.transcriptHeld n)
      (LabeledRun.postHeld r n) _

#print axioms LabeledRun.postHeld

end TlsEngine
