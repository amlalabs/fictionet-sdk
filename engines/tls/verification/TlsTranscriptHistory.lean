import TlsTranscript
import TlsHistory
import TlsProgress

/-! # The engine's transcript is the protocol transcript of its log

RFC 8446 section 4.4.1: the transcript hash covers the main handshake's
messages from the first ClientHello on, with the first ClientHello replaced
by a message_hash after a HelloRetryRequest. The engine keeps those bytes
in `State.transcript`; the protocol reads them off the message log
(`Tls.transcriptBytes` of `Tls.mainHistory`). `TranscriptHeld` says the two
agree while the connection runs, and every labeled step keeps it.

The Finished and CertificateVerify sender events of `Tls.SentHandshakeEventOk`
need this: their contexts (`Tls.AuthContext.Bound`) are read off the log.
-/

namespace TlsEngine

/-! ## Protocol facts about replayed logs -/

/-- A message the protocol's main transcript skips (section 4.4.1: neither
NewSessionTicket nor KeyUpdate is a handshake transcript message). -/
def Skipped (e : Tls.HandshakeEvent) : Bool :=
  e.body.msgType == Tls.HsType.keyUpdate || e.body.msgType == Tls.HsType.newSessionTicket

/-- The client's Finished, which ends the main handshake. -/
def ClientFinishedEvent (e : Tls.HandshakeEvent) : Bool :=
  !e.fromServer && e.body.msgType == Tls.HsType.finished

theorem mainComplete_cons (e : Tls.HandshakeEvent) (h : List Tls.HandshakeEvent) :
    Tls.MainComplete (e :: h) ↔ ClientFinishedEvent e = true ∨ Tls.MainComplete h := by
  unfold Tls.MainComplete ClientFinishedEvent
  constructor
  · rintro ⟨x, mem, from_, type⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Or.inl (by simp [from_, type])
    · exact Or.inr ⟨x, mem, from_, type⟩
  · rintro (h | ⟨x, mem, from_, type⟩)
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      exact ⟨e, List.mem_cons_self, h.1, h.2⟩
    · exact ⟨x, List.mem_cons_of_mem _ mem, from_, type⟩

theorem not_mainComplete_nil : ¬ Tls.MainComplete [] := by
  rintro ⟨_, mem, _⟩
  cases mem

/-- After the client's Finished the protocol's main transcript stops. -/
theorem mainHistory_append_complete {h : List Tls.HandshakeEvent} (done : Tls.MainComplete h)
    (e : Tls.HandshakeEvent) : Tls.mainHistory (h ++ [e]) = Tls.mainHistory h := by
  induction h with
  | nil => exact absurd done not_mainComplete_nil
  | cons a t ih =>
    rw [List.cons_append]
    rcases (mainComplete_cons a t).mp done with fin | done'
    · unfold ClientFinishedEvent at fin
      simp only [Tls.mainHistory, fin]
      split <;> simp_all [Tls.HsType.finished, Tls.HsType.keyUpdate, Tls.HsType.newSessionTicket]
    · simp only [Tls.mainHistory, ih done']

/-- Before the client's Finished the main transcript gains each message
except NewSessionTicket and KeyUpdate. -/
theorem mainHistory_append_open {h : List Tls.HandshakeEvent} (open_ : ¬ Tls.MainComplete h)
    (e : Tls.HandshakeEvent) :
    Tls.mainHistory (h ++ [e]) = Tls.mainHistory h ++ (if Skipped e then [] else [e]) := by
  induction h with
  | nil =>
    simp only [List.nil_append, Tls.mainHistory]
    cases hs : Skipped e <;> unfold Skipped at hs <;> simp [hs]
  | cons a t ih =>
    rw [List.cons_append]
    have notFin : ClientFinishedEvent a = false := by
      cases hf : ClientFinishedEvent a
      · rfl
      · exact absurd ((mainComplete_cons a t).mpr (Or.inl hf)) open_
    have open' : ¬ Tls.MainComplete t := fun d => open_ ((mainComplete_cons a t).mpr (Or.inr d))
    unfold ClientFinishedEvent at notFin
    simp only [Tls.mainHistory, ih open', notFin]
    split <;> simp

/-- The main handshake is complete exactly when the replay has reached the
connected stage: only the client's main Finished leads there, and only
messages of the connected stage follow it. RFC 8446 sections 4 and 4.4.1. -/
theorem _root_.Tls.HandshakeHistory.mainComplete_iff {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) :
    Tls.MainComplete h ↔ s.stage = .connected := by
  induction hh with
  | start => exact ⟨fun d => absurd d not_mainComplete_nil, fun h => by cases h⟩
  | step history s next e _ step ih =>
    have append : Tls.MainComplete (history ++ [e]) ↔
        Tls.MainComplete history ∨ ClientFinishedEvent e = true := by
      unfold Tls.MainComplete ClientFinishedEvent
      constructor
      · rintro ⟨x, mem, from_, type⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact Or.inl ⟨x, mem, from_, type⟩
        · rw [List.mem_singleton.mp mem] at from_ type
          exact Or.inr (by simp [from_, type])
      · rintro (⟨x, mem, from_, type⟩ | h)
        · exact ⟨x, List.mem_append_left _ mem, from_, type⟩
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), h.1, h.2⟩
    rw [append, ih]
    cases step <;>
      simp_all [ClientFinishedEvent, Tls.Body.msgType, Tls.HsType.finished, Tls.HsType.clientHello,
        Tls.HsType.serverHello, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
        Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.endOfEarlyData,
        Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate,
        Tls.HandshakeProgress.afterServerFinished, Tls.HandshakeProgress.serverFinished] <;>
      (repeat' split) <;> (try simp_all)
    all_goals (rename_i hor; rcases hor with h | h <;> simp [h])

/-- The stages after the server's main Finished are not hello stages. -/
theorem serverFinished_stage {s : Tls.HandshakeProgress} (h : s.serverFinished) :
    s.stage ≠ .clientHello ∧ s.stage ≠ .serverHello := by
  unfold Tls.HandshakeProgress.serverFinished at h
  rcases h with h | h | h | h | h <;> simp [h]

/-- Before any HelloRetryRequest, a replay waiting for a ClientHello has
seen no message, and one waiting for the server's hello has seen exactly
the first ClientHello. RFC 8446 sections 2 and 4.1. -/
theorem _root_.Tls.HandshakeHistory.unretried {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) (fresh : s.retried = false) :
    (s.stage = .clientHello → h = []) ∧
      (s.stage = .serverHello → ∃ ch, h = [⟨false, .clientHello ch⟩]) := by
  induction hh with
  | start => exact ⟨fun _ => rfl, fun h => by cases h⟩
  | step history s next e _ step ih =>
    cases step
    case ticket t pre =>
      rcases pre with h | ⟨h, _⟩
      · simp_all
      · have := serverFinished_stage h
        simp_all
    case serverKeyUpdate r pre =>
      have := serverFinished_stage pre
      simp_all
    all_goals
      first
      | (simp_all [Tls.HandshakeProgress.afterServerFinished]; done)
      | (simp_all [Tls.HandshakeProgress.afterServerFinished]; split <;> simp_all; done)
      | (simp_all [Tls.HandshakeProgress.afterServerFinished]; split <;> simp_all; split <;> simp_all)

/-- Section 4.4.1: the transcript gains each message's bytes, except that
a HelloRetryRequest second in the list turns the first ClientHello into
its message_hash. -/
theorem transcriptBytes_snoc (f : Bytes → Bytes) (msgs : List Tls.Handshake) (m : Tls.Handshake)
    (notRetry : ¬ (msgs.length = 1 ∧ m.isRetry = true)) :
    Tls.transcriptBytes f (msgs ++ [m]) = Tls.transcriptBytes f msgs ++ Tls.handshakeG.enc m := by
  match msgs with
  | [] => simp [Tls.transcriptBytes]
  | [a] =>
    have : m.isRetry = false := by simpa using notRetry
    simp [Tls.transcriptBytes, this]
  | a :: b :: rest =>
    simp only [List.cons_append, Tls.transcriptBytes]
    split <;> simp

/-- Section 4.4.1: the hash enters the transcript only through the
message_hash of the first ClientHello after a HelloRetryRequest. -/
theorem transcriptBytes_hash (f g : Bytes → Bytes) (msgs : List Tls.Handshake)
    (same : ∀ a b rest, msgs = a :: b :: rest → b.isRetry = true →
      f (Tls.handshakeG.enc a) = g (Tls.handshakeG.enc a)) :
    Tls.transcriptBytes f msgs = Tls.transcriptBytes g msgs := by
  match msgs with
  | [] => rfl
  | [a] => rfl
  | a :: b :: rest =>
    simp only [Tls.transcriptBytes]
    split
    · rename_i retry
      rw [same a b rest rfl retry]
    · rfl

/-! ## The main transcript follows the section 4.4.1 order -/

/-- Where the next main-handshake message of a stage sits in
`Tls.transcriptOrder` (section 4.4.1). -/
def stagePos (s : Tls.HandshakeProgress) : Nat :=
  match s.stage with
  | .clientHello => if s.retried then 2 else 0
  | .serverHello => if s.retried then 3 else 1
  | .encryptedExtensions => 4
  | .certificateOrRequest => 5
  | .serverCertificate => 6
  | .serverVerify => 7
  | .serverFinished => 8
  | .endOfEarlyData => 9
  | .clientCertificate => 10
  | .clientVerify => 11
  | .clientFinished => 12
  | .connected => 13

theorem sublist_snoc_take {l : List UInt8} {k j : Nat} {t : UInt8}
    (sub : l.Sublist (Tls.transcriptOrder.take k)) (le : k ≤ j)
    (at_ : Tls.transcriptOrder[j]? = some t) :
    (l ++ [t]).Sublist (Tls.transcriptOrder.take (j + 1)) := by
  rw [List.take_add_one, at_]
  exact (sub.trans (List.take_sublist_take_left le)).append (List.Sublist.refl _)

theorem skipped_eq (e : Tls.HandshakeEvent) : Skipped e =
    (match e.body with | .keyUpdate _ | .newSessionTicket _ => true | _ => false) := by
  rcases e with ⟨_, b⟩
  cases b <;> rfl

theorem mainHistory_subset (h : List Tls.HandshakeEvent) : ∀ e ∈ Tls.mainHistory h, e ∈ h := by
  induction h with
  | nil => intro e he; cases he
  | cons a t ih =>
    intro e he
    simp only [Tls.mainHistory] at he
    split at he
    · exact List.mem_cons_of_mem _ (ih e he)
    · rcases List.mem_cons.mp he with rfl | he
      · exact List.mem_cons_self
      · split at he
        · cases he
        · exact List.mem_cons_of_mem _ (ih e he)

/-- Section 4.4.1: the message types of a replayed log's main transcript
are a sublist of `Tls.transcriptOrder`, ending before the next message's
place. -/
theorem _root_.Tls.HandshakeHistory.ordered {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) :
    ∃ k ≤ stagePos s, ((Tls.historyMessages (Tls.mainHistory h)).map (·.msgType)).Sublist
      (Tls.transcriptOrder.take k) := by
  induction hh with
  | start => exact ⟨0, Nat.zero_le _, by simp [Tls.mainHistory, Tls.historyMessages]⟩
  | step history s next e hh' step ih =>
    obtain ⟨k, le, sub⟩ := ih
    by_cases done : Tls.MainComplete history
    · have conn := hh'.mainComplete_iff.mp done
      rw [mainHistory_append_complete done]
      refine ⟨k, ?_, sub⟩
      cases step <;> simp_all [stagePos]
    · rw [mainHistory_append_open done]
      simp only [Tls.historyMessages, List.map_append] at sub ⊢
      have conn : s.stage ≠ .connected := fun c => done (hh'.mainComplete_iff.mpr c)
      cases step with
      | ticket _ _ => exact ⟨k, le, by simpa [skipped_eq] using sub⟩
      | serverKeyUpdate _ _ => exact ⟨k, le, by simpa [skipped_eq] using sub⟩
      | clientKeyUpdate _ _ st _ => exact absurd st conn
      | postRequest _ st _ => exact absurd st conn
      | postCertificate _ _ st _ _ => exact absurd st conn
      | postVerify _ _ st _ => exact absurd st conn
      | postFinished _ _ st _ => exact absurd st conn
      | clientHello ch _ st _ =>
        refine ⟨stagePos s + 1, ?_, ?_⟩
        · simp only [stagePos, st]; split <;> simp_all
        · have : Tls.transcriptOrder[stagePos s]? = some Tls.HsType.clientHello := by
            simp only [stagePos, st]; split <;> rfl
          simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
            sublist_snoc_take sub le this
      | retry sh st fresh _ =>
        refine ⟨2, by simp [stagePos], ?_⟩
        have le1 : k ≤ 1 := by simpa [stagePos, st, fresh] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 1) sub le1 rfl
      | serverHello sh _ st _ _ =>
        refine ⟨stagePos s + 1, ?_, ?_⟩
        · simp only [stagePos, st]; split <;> simp
        · have : Tls.transcriptOrder[stagePos s]? = some Tls.HsType.serverHello := by
            simp only [stagePos, st]; split <;> rfl
          simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
            sublist_snoc_take sub le this
      | encryptedExtensions _ _ st _ =>
        refine ⟨5, by cases s.psk <;> simp [stagePos], ?_⟩
        have le4 : k ≤ 4 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 4) sub le4 rfl
      | request _ st =>
        refine ⟨6, by simp [stagePos], ?_⟩
        have le5 : k ≤ 5 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 5) sub le5 rfl
      | serverCertificate _ st =>
        refine ⟨7, by simp [stagePos], ?_⟩
        have le6 : k ≤ 6 := by rcases st with st | st <;> simp [stagePos, st] at le <;> omega
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 6) sub le6 rfl
      | serverVerify _ st =>
        refine ⟨8, by simp [stagePos], ?_⟩
        have le7 : k ≤ 7 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 7) sub le7 rfl
      | serverFinished _ st =>
        refine ⟨9, by simp [stagePos, Tls.HandshakeProgress.afterServerFinished]; split_ifs <;> simp, ?_⟩
        have le8 : k ≤ 8 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 8) sub le8 rfl
      | endOfEarlyData st =>
        refine ⟨10, by simp [stagePos]; split_ifs <;> simp, ?_⟩
        have le9 : k ≤ 9 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 9) sub le9 rfl
      | clientCertificate _ st =>
        refine ⟨11, by simp [stagePos]; split_ifs <;> simp, ?_⟩
        have le10 : k ≤ 10 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 10) sub le10 rfl
      | clientVerify _ st =>
        refine ⟨12, by simp [stagePos], ?_⟩
        have le11 : k ≤ 11 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 11) sub le11 rfl
      | clientFinished _ st =>
        refine ⟨13, by simp [stagePos], ?_⟩
        have le12 : k ≤ 12 := by simpa [stagePos, st] using le
        simpa [skipped_eq, Tls.HandshakeEvent.message, Tls.Body.msgType] using
          sublist_snoc_take (j := 12) sub le12 rfl

/-- Sections 2 and 4.1.2: a replayed log starts with the client's
ClientHello. -/
theorem _root_.Tls.HandshakeHistory.head {h : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (hh : Tls.HandshakeHistory h s) {e : Tls.HandshakeEvent}
    (first : h.head? = some e) : ∃ ch, e = ⟨false, .clientHello ch⟩ := by
  induction hh with
  | start => cases first
  | step history s next e' hh' step ih =>
    cases history with
    | cons a t => exact ih (by simpa using first)
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at first
      subst first
      have start : s = {} := by
        have nil : ∀ h0 s0, Tls.HandshakeHistory h0 s0 → h0 = [] → s0 = {} := by
          intro h0 s0 hh0 eq
          cases hh0 with
          | start => rfl
          | step _ _ _ _ _ _ => simp at eq
        exact nil [] s hh' rfl
      subst start
      cases step <;> simp_all [Tls.HandshakeProgress.serverFinished]

end TlsEngine

namespace TlsEngine

/-! ## Engine facts about one committed message -/

section Commit

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- The message a logged event carries is the engine's encoding. -/
theorem event_enc (s : Side) (m : Body) :
    Tls.handshakeG.enc (messageEvent s m).message = w.encode m := rfl

/-- Section 4.1.4: an encodable message is a HelloRetryRequest in the
protocol's reading exactly when it is a ServerHello with the special
random. -/
theorem event_isRetry (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom) (s : Side)
    {m : Body} (enc : w.encodable m) :
    (messageEvent s m).message.isRetry = true ↔ ∃ sh, m = .serverHello sh ∧ sh.random = w.retryRandom := by
  rw [retryRandom]
  cases m with
  | serverHello sh =>
    have len : sh.random.length = 32 := enc.1.1
    have drop : ((Tls.serverHelloG.enc sh).drop 2).take 32 = sh.random := by
      simp only [Tls.serverHelloG, Tls.u16, Tls.be, List.append_assoc]
      simp [len]
    simp [Tls.Handshake.isRetry, Tls.HandshakeEvent.message, messageEvent, Tls.Body.msgType,
      Tls.Body.enc, drop]
  | _ =>
    simp [Tls.Handshake.isRetry, Tls.HandshakeEvent.message, messageEvent, Tls.Body.msgType,
      Tls.HsType.serverHello, Tls.HsType.clientHello, Tls.HsType.encryptedExtensions,
      Tls.HsType.certificateRequest, Tls.HsType.certificate, Tls.HsType.certificateVerify,
      Tls.HsType.finished, Tls.HsType.endOfEarlyData, Tls.HsType.newSessionTicket,
      Tls.HsType.keyUpdate]

theorem skipped_event (s : Side) (m : Body) :
    Skipped (messageEvent s m) = true ↔ skipsTranscript m := by
  cases m <;> simp [Skipped, skipsTranscript, messageEvent, Tls.Body.msgType,
    Tls.HsType.serverHello, Tls.HsType.clientHello, Tls.HsType.encryptedExtensions,
    Tls.HsType.certificateRequest, Tls.HsType.certificate, Tls.HsType.certificateVerify,
    Tls.HsType.finished, Tls.HsType.endOfEarlyData, Tls.HsType.newSessionTicket,
    Tls.HsType.keyUpdate]

theorem commit_hash (c : State) (s : Side) (m : Body) (phase : Phase) :
    (commitMessage w k cfg c s m phase).hash = (applyMessage w k cfg c s m).hash :=
  commitMessage_proj (fun s => s.hash) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m phase

theorem applyMessage_hash_other (c : State) (s : Side) {m : Body}
    (other : ∀ sh, m ≠ .serverHello sh) : (applyMessage w k cfg c s m).hash = c.hash := by
  cases m with
  | serverHello sh => exact absurd rfl (other sh)
  | _ =>
    simp only [applyMessage, installEarly, installApplication, setTraffic, startResponse]
    all_goals (repeat' split) <;> rfl

theorem applyMessage_hash_hello (c : State) (s : Side) {sh : ServerHello}
    (notRetry : sh.random ≠ w.retryRandom) {info : SuiteInfo}
    (suite : k.suite sh.cipherSuite = some info) :
    (applyMessage w k cfg c s (.serverHello sh)).hash = info.hash := by
  simp [applyMessage, notRetry, installHandshake, suite]

theorem applyMessage_hash_retry (c : State) (s : Side) {sh : ServerHello}
    (retry : sh.random = w.retryRandom) :
    (applyMessage w k cfg c s (.serverHello sh)).hash =
      ((k.suite sh.cipherSuite).map SuiteInfo.hash).getD c.hash := by
  simp [applyMessage, retry]

/-- A log of one ClientHello is its own main transcript. -/
theorem mainHistory_clientHello (ch : ClientHello) :
    Tls.mainHistory [⟨false, .clientHello ch⟩] = [⟨false, .clientHello ch⟩] := by
  simp [Tls.mainHistory, Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.keyUpdate,
    Tls.HsType.newSessionTicket, Tls.HsType.finished]

theorem stageOf_connected (c : State) : stageOf c = .connected ↔ c.phase = .connected := by
  unfold stageOf
  cases c.phase <;> simp <;> split_ifs <;> simp

/-- Sections 4.1.2 and 4.1.4: a message that leaves the connection waiting
for a ClientHello or a server hello is a HelloRetryRequest, a ClientHello
answering the start or a retry, or a message that keeps the phase. -/
theorem nextPhase_helloPhase {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (hp : p = .retryHello ∨ p = .answerHello) :
    (∃ sh, m = .serverHello sh ∧ sh.random = w.retryRandom ∧ p = .retryHello) ∨
    ((c.phase = .start ∨ c.phase = .retryHello) ∧ ∃ ch, m = .clientHello ch) ∨
    (p = c.phase ∧ ((∃ r, m = .keyUpdate r) ∨ ∃ t, m = .newSessionTicket t)) := by
  cases m with
  | clientHello ch => exact Or.inr (Or.inl ⟨(nextPhase_clientHello order).2.1, ch, rfl⟩)
  | serverHello sh =>
    obtain ⟨rfl, phase, _⟩ := nextPhase_serverHello order
    simp only [nextPhase, phase, Option.some.injEq] at order
    by_cases r : sh.random = w.retryRandom
    · simp only [r, ↓reduceIte] at order
      exact Or.inl ⟨sh, rfl, r, order.symm⟩
    · simp only [r, ↓reduceIte] at order
      subst order
      simp at hp
  | encryptedExtensions es =>
    obtain ⟨_, _, rfl⟩ := nextPhase_encryptedExtensions order
    simp at hp
  | certificateRequest cr =>
    rcases (nextPhase_certificateRequest order).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hp
  | certificate cert =>
    rcases nextPhase_certificate order with ⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp at hp
  | certificateVerify cv =>
    rcases nextPhase_certificateVerify order with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp at hp
  | finished v =>
    rcases nextPhase_finished order with ⟨_, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp at hp
  | endOfEarlyData =>
    rcases (nextPhase_endOfEarlyData order).2.2 with rfl | rfl <;> simp at hp
  | newSessionTicket t =>
    exact Or.inr (Or.inr ⟨(nextPhase_newSessionTicket order).2.1, Or.inr ⟨t, rfl⟩⟩)
  | keyUpdate r => exact Or.inr (Or.inr ⟨(nextPhase_keyUpdate order).1, Or.inl ⟨r, rfl⟩⟩)

theorem nextPhase_ne_start {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (start : c.phase ≠ .start) : p ≠ .start := by
  cases m with
  | clientHello ch => rw [(nextPhase_clientHello order).2.2]; simp
  | serverHello sh => rcases (nextPhase_serverHello order).2.2 with rfl | rfl <;> simp
  | encryptedExtensions es => rw [(nextPhase_encryptedExtensions order).2.2]; simp
  | certificateRequest cr =>
    rcases (nextPhase_certificateRequest order).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  | certificate cert =>
    rcases nextPhase_certificate order with ⟨_, _, rfl⟩ | ⟨_, _, rfl | rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  | certificateVerify cv =>
    rcases nextPhase_certificateVerify order with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  | finished v =>
    rcases nextPhase_finished order with ⟨_, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp
  | endOfEarlyData => rcases (nextPhase_endOfEarlyData order).2.2 with rfl | rfl <;> simp
  | newSessionTicket t => rw [(nextPhase_newSessionTicket order).2.1]; exact start
  | keyUpdate r => rw [(nextPhase_keyUpdate order).1]; exact start

/-! ## The invariant -/

/-- RFC 8446 section 4.4.1: while the connection runs, the engine's
transcript is the protocol's transcript of the log's main handshake, under
the engine's hash. Two facts carry the hash across a HelloRetryRequest: a
state at the start has no retry, and after a retry, until the ServerHello,
the hash is that of the retry's cipher suite. -/
def TranscriptHeld (k : Crypto) (c : State) (history : List Tls.HandshakeEvent) : Prop :=
  c.failed = false →
    c.transcript =
        Tls.transcriptBytes (k.hash c.hash) (Tls.historyMessages (Tls.mainHistory history)) ∧
      (c.phase = .start → c.retry = none) ∧
      (∀ hrr, c.retry = some hrr → c.phase = .retryHello ∨ c.phase = .answerHello →
        ∃ info, k.suite hrr.cipherSuite = some info ∧ c.hash = info.hash) ∧
      (c.phase = .start ∨ c.phase = .retryHello ∨ c.phase = .answerHello ↔ c.serverHello = none) ∧
      (∀ sh, c.serverHello = some sh → ¬ sh.IsRetry ∧ sh ∈ Tls.historyServerHellos history ∧
        ∃ info, k.suite sh.cipherSuite = some info ∧ c.hash = info.hash) ∧
      (∀ e ∈ history, e.body.enc.length < 2 ^ 24) ∧
      (c.phase ≠ .connected → c.response = none)

theorem TranscriptHeld.start (k : Crypto) (now : Nat) :
    TranscriptHeld k ({ nowMs := now } : State) [] :=
  fun _ => ⟨rfl, fun _ => rfl, fun _ h => (by cases h), by simp, fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ => rfl⟩

/-- One committed message keeps `TranscriptHeld`. RFC 8446 sections 4.1.4
and 4.4.1. -/
theorem TranscriptHeld.commit {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) (checked : Good (handshakeChecks w k cfg c s m))
    (enc : w.encodable m) :
    TranscriptHeld k (commitMessage w k cfg c s m phase) (hist tr ++ [messageEvent s m]) := by
  intro _
  obtain ⟨tx, startNone, retryHash, helloNone, held, encs, resp⟩ := inv running
  obtain ⟨hh, _, _⟩ := rep.2 running
  have complete : Tls.MainComplete (hist tr) ↔ c.phase = .connected := by
    rw [hh.mainComplete_iff]
    exact stageOf_connected c
  have isRetry := event_isRetry (w := w) retryRandom s enc
  -- Before a retry, the replay at a server hello stage holds only the first ClientHello.
  have single : c.phase = .answerHello → c.retry = none →
      ∃ ch, hist tr = [⟨false, .clientHello ch⟩] := fun hp none_ =>
    (hh.unretried (by simp [progressOf, none_])).2 (by simp [progressOf, stageOf, hp])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [commitMessage_transcript, commit_hash]
    by_cases conn : c.phase = .connected
    · have notSh : ∀ sh, m ≠ .serverHello sh := by
        rintro sh rfl
        rw [(nextPhase_serverHello order).2.1] at conn
        cases conn
      have keep : ¬ resetsTranscript w m := by
        cases m with
        | serverHello sh => exact absurd rfl (notSh sh)
        | _ => simp [resetsTranscript]
      rw [ite_eq_left (Or.inl conn), applyMessage_transcript _ _ _ _ _ _ keep,
        applyMessage_hash_other _ _ notSh, mainHistory_append_complete (complete.mpr conn)]
      exact tx
    · have open_ : ¬ Tls.MainComplete (hist tr) := fun d => conn (complete.mp d)
      rw [mainHistory_append_open open_]
      by_cases skip : skipsTranscript m
      · have notSh : ∀ sh, m ≠ .serverHello sh := by
          rintro sh rfl
          exact skip
        have keep : ¬ resetsTranscript w m := by
          cases m with
          | serverHello sh => exact absurd rfl (notSh sh)
          | _ => simp [resetsTranscript]
        rw [ite_eq_left (Or.inr skip), applyMessage_transcript _ _ _ _ _ _ keep,
          applyMessage_hash_other _ _ notSh, ite_eq_left ((skipped_event s m).mpr skip),
          List.append_nil]
        exact tx
      · rw [ite_eq_right (by simp [conn, skip]), ite_eq_right (by rw [skipped_event]; exact skip),
          Tls.historyMessages, List.map_append, List.map_singleton]
        by_cases retry : ∃ sh, m = .serverHello sh ∧ sh.random = w.retryRandom
        · obtain ⟨sh, rfl, r⟩ := retry
          have hp := (nextPhase_serverHello order).2.1
          have none_ : c.retry = none := checked_of checked (p := c.retry = none) (a := 10)
            (by simp [messageChecks, r, RetryChecks])
          obtain ⟨ch, hist1⟩ := single hp none_
          rw [hist1, mainHistory_clientHello] at tx ⊢
          rw [applyMessage_retry_transcript _ _ _ _ _ _ r, applyMessage_hash_retry _ _ r, tx]
          simp only [List.map_cons, List.map_nil, List.singleton_append]
          rw [Tls.transcriptBytes, ite_eq_left (isRetry.mpr ⟨sh, rfl, r⟩)]
          simp only [Tls.historyMessages, List.map_cons, List.map_nil, Tls.transcriptBytes,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rfl
        · have keep : ¬ resetsTranscript w m := by
            cases m with
            | serverHello sh => exact fun r => retry ⟨sh, rfl, r⟩
            | _ => simp [resetsTranscript]
          have notRetry : (messageEvent s m).message.isRetry = false := by
            cases h : (messageEvent s m).message.isRetry
            · rfl
            · exact absurd (isRetry.mp h) retry
          rw [applyMessage_transcript _ _ _ _ _ _ keep,
            transcriptBytes_snoc _ _ _ (by simp [notRetry]), event_enc]
          congr 1
          rw [tx]
          apply transcriptBytes_hash
          intro a b rest split bRetry
          cases m with
          | serverHello sh =>
            have notR : sh.random ≠ w.retryRandom := fun r => retry ⟨sh, rfl, r⟩
            have hp := (nextPhase_serverHello order).2.1
            cases hr : c.retry with
            | none =>
              obtain ⟨ch, hist1⟩ := single hp hr
              rw [hist1, mainHistory_clientHello] at split
              simp [Tls.historyMessages] at split
            | some old =>
              obtain ⟨info, suite, hash⟩ := retryHash old hr (Or.inr hp)
              have same : sh.cipherSuite = old.cipherSuite :=
                (checked_of checked
                  (p := ∀ old, c.retry = some old → sh.cipherSuite = old.cipherSuite ∧
                    ∀ g, ExtIs w old.exts 51 (.selectedGroup g) →
                      ∃ entry, selectedShare w sh = some entry ∧ entry.group = g) (a := 47)
                  (by simp [messageChecks, notR, ServerChecks]) old hr).1
              rw [applyMessage_hash_hello _ _ notR (by rw [same]; exact suite), hash]
          | _ => rw [applyMessage_hash_other _ _ (by simp)]
  · intro hp
    rw [commitMessage_phase] at hp
    subst hp
    by_cases st : c.phase = .start
    · rw [commit_retry]
      cases m with
      | serverHello sh =>
        rw [(nextPhase_serverHello order).2.1] at st
        cases st
      | _ => exact startNone st
    · exact absurd rfl (nextPhase_ne_start order st)
  · intro hrr hr hp
    rw [commitMessage_phase] at hp
    rw [commit_hash]
    rw [commit_retry] at hr
    rcases nextPhase_helloPhase order hp with ⟨sh, rfl, r, _⟩ | ⟨st, ch, rfl⟩ | ⟨same, kind⟩
    · simp only [r, ↓reduceIte, Option.some.injEq] at hr
      subst hr
      have suite : (k.suite sh.cipherSuite).isSome = true :=
        checked_of checked (p := (k.suite sh.cipherSuite).isSome = true) (a := 47)
          (by simp [messageChecks, r, RetryChecks])
      obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp suite
      refine ⟨info, hinfo, ?_⟩
      simp [applyMessage, r, hinfo]
    · rw [applyMessage_hash_other _ _ (by simp)]
      rcases st with st | st
      · rw [startNone st] at hr
        cases hr
      · exact retryHash hrr hr (Or.inl st)
    · rw [same] at hp
      rcases kind with ⟨q, rfl⟩ | ⟨t, rfl⟩ <;>
        (rw [applyMessage_hash_other _ _ (by simp)]; exact retryHash hrr hr hp)
  · -- The ServerHello is held from the phase after it on.
    rw [commitMessage_phase, commit_savedServerHello]
    cases m with
    | serverHello sh =>
      obtain ⟨rfl, hp, _⟩ := nextPhase_serverHello order
      have none_ : c.serverHello = none := helloNone.mp (Or.inr (Or.inr hp))
      simp only [nextPhase, hp, Option.some.injEq] at order
      subst order
      by_cases r : sh.random = w.retryRandom
      · simp [r, none_]
      · have suite : (k.suite sh.cipherSuite).isSome = true :=
          checked_of checked (p := (k.suite sh.cipherSuite).isSome = true) (a := 47)
            (by simp [messageChecks, commonHelloChecks])
        simp [r, suite]
    | clientHello ch =>
      obtain ⟨_, st, rfl⟩ := nextPhase_clientHello order
      simp only [or_true, true_iff]
      exact helloNone.mp (by rcases st with st | st <;> simp [st])
    | newSessionTicket t => rw [(nextPhase_newSessionTicket order).2.1]; exact helloNone
    | keyUpdate q => rw [(nextPhase_keyUpdate order).1]; exact helloNone
    | encryptedExtensions es =>
      obtain ⟨_, st, rfl⟩ := nextPhase_encryptedExtensions order
      simpa [st] using helloNone
    | certificateRequest cr =>
      rcases (nextPhase_certificateRequest order).2 with ⟨st, rfl⟩ | ⟨st, rfl⟩ <;>
        simpa [st] using helloNone
    | certificate cert =>
      rcases nextPhase_certificate order with ⟨_, st, rfl⟩ | ⟨_, st, rfl | rfl⟩ | ⟨_, st, rfl⟩ <;>
        (try rcases st with st | st) <;> simpa [st] using helloNone
    | certificateVerify cv =>
      rcases nextPhase_certificateVerify order with ⟨_, st, rfl⟩ | ⟨_, st, rfl⟩ | ⟨_, st, rfl⟩ <;>
        simpa [st] using helloNone
    | finished v =>
      rcases nextPhase_finished order with ⟨_, st, rfl⟩ | ⟨_, ⟨st, rfl⟩ | ⟨st, rfl⟩⟩ <;>
        (try rcases st with st | st) <;> simpa [st] using helloNone
    | endOfEarlyData =>
      obtain ⟨_, st, hp⟩ := nextPhase_endOfEarlyData order
      rcases hp with rfl | rfl <;> simpa [st] using helloNone
  · -- The held ServerHello is in the log, and the hash is its suite's.
    intro sh' saved
    rw [commit_savedServerHello] at saved
    have mono : ∀ x, x ∈ Tls.historyServerHellos (hist tr) →
        x ∈ Tls.historyServerHellos (hist tr ++ [messageEvent s m]) := by
      intro x hx
      simp only [Tls.historyServerHellos, List.filterMap_append, List.mem_append] at hx ⊢
      exact Or.inl hx
    rw [commit_hash]
    cases m with
    | serverHello sh =>
      obtain ⟨rfl, hp, _⟩ := nextPhase_serverHello order
      have none_ : c.serverHello = none := helloNone.mp (Or.inr (Or.inr hp))
      by_cases r : sh.random = w.retryRandom
      · simp [r, none_] at saved
      · have suite : (k.suite sh.cipherSuite).isSome = true :=
          checked_of checked (p := (k.suite sh.cipherSuite).isSome = true) (a := 47)
            (by simp [messageChecks, commonHelloChecks])
        simp only [r, suite, ↓reduceIte, Option.some.injEq] at saved
        subst saved
        obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp suite
        refine ⟨by rw [Tls.ServerHello.IsRetry, ← retryRandom]; exact r, ?_, info, hinfo,
          applyMessage_hash_hello _ _ r hinfo⟩
        simp [Tls.historyServerHellos, messageEvent]
    | _ =>
      obtain ⟨notRetry, mem, info, suite, hash⟩ := held sh' saved
      exact ⟨notRetry, mono _ mem, info, suite, by rw [applyMessage_hash_other _ _ (by simp)]; exact hash⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact encs e he
    · rw [List.mem_singleton.mp he]
      exact enc.2
  · intro notConn
    rw [commitMessage_phase] at notConn
    have open_ : c.phase ≠ .connected := fun conn => notConn (nextPhase_connected order conn)
    rw [commit_response]
    cases m <;> simp [open_, resp open_]

end Commit

/-! ## Every labeled step keeps the invariant -/

/-- The fields `TranscriptHeld` reads. -/
structure TKeeps (c d : State) : Prop where
  transcript : d.transcript = c.transcript
  hash : d.hash = c.hash
  phase : d.phase = c.phase
  retry : d.retry = c.retry
  serverHello : d.serverHello = c.serverHello
  response : d.response = c.response

theorem TranscriptHeld.keep {k : Crypto} {c d : State} {history : List Tls.HandshakeEvent}
    (inv : TranscriptHeld k c history) (keep : d.failed = false → c.failed = false ∧ TKeeps c d) :
    TranscriptHeld k d history := by
  intro f
  obtain ⟨cf, v⟩ := keep f
  obtain ⟨tx, st, rh, hn, held, encs, resp⟩ := inv cf
  refine ⟨by rw [v.transcript, v.hash]; exact tx, fun hp => by rw [v.retry]; exact st (v.phase ▸ hp),
    fun hrr hr hp => by rw [v.hash]; exact rh hrr (v.retry ▸ hr) (v.phase ▸ hp),
    by rw [v.phase, v.serverHello]; exact hn,
    fun sh h => by rw [v.hash]; exact held sh (v.serverHello ▸ h), encs,
    fun hp => by rw [v.response]; exact resp (v.phase ▸ hp)⟩

theorem TranscriptHeld.quiet {k : Crypto} {c d : State} {tr : List Tls.RuntimeStep}
    {obs : List Obs} (inv : TranscriptHeld k c (hist tr)) (quiet : obsEvents obs = [])
    (keep : d.failed = false → c.failed = false ∧ TKeeps c d) (snap : List Bytes) :
    TranscriptHeld k d (hist (pushAll snap tr obs)) := by
  rw [hist_pushAll, quiet, List.append_nil]
  exact inv.keep keep

theorem TKeeps.write {c d : State} (same : SameButWrite c d) : TKeeps c d := by
  unfold SameButWrite at same
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A committed message reads the same fields whatever the write keys. -/
theorem commit_tkeeps {w : Codec} {k : Crypto} {cfg : Config} {c d : State} (s : Side) (m : Body)
    (phase : Phase) (same : SameButWrite c d) :
    TKeeps (commitMessage w k cfg c s m phase) (commitMessage w k cfg d s m phase) := by
  unfold SameButWrite at same
  rw [same]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  rotate_left 3
  · rw [commit_savedServerHello, commit_savedServerHello]
  · rw [commit_response, commit_response]
    cases m <;> try rfl
    all_goals simp only [startResponse]; (repeat' split) <;> rfl
  · rw [commitMessage_transcript, commitMessage_transcript]
    cases m <;>
      simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
        startResponse] <;>
      (repeat' split) <;> rfl
  · rw [commit_hash, commit_hash]
    cases m <;>
      simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
        startResponse] <;>
      (repeat' split) <;> rfl
  · rw [commit_retry, commit_retry]

theorem AbortL.transcriptHeld {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {obs : List Obs} {tr : List Tls.RuntimeStep}
    (abort : AbortL w k cfg c a d effects obs) (inv : TranscriptHeld k c (hist tr))
    (snap : List Bytes) : TranscriptHeld k d (hist (pushAll snap tr obs)) :=
  inv.quiet (by cases abort <;> rfl) (fun f => by cases abort <;> simp [erase] at f) snap

section Steps

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem TranscriptHeld.committed {c : State} {s : Side} {m : Body} {phase : Phase}
    {tr : List Tls.RuntimeStep} (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (order : nextPhase w c s m = some phase) (checked : Good (handshakeChecks w k cfg c s m))
    (enc : w.encodable m) (snap : List Bytes) :
    TranscriptHeld k (commitMessage w k cfg c s m phase)
      (hist (pushAll snap tr (committedObs w cfg c s m))) := by
  rw [hist_pushAll, committed_events]
  exact inv.commit retryRandom rep running order checked enc

theorem ConsumeL.transcriptHeld {c d : State} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} {work : Nat} (consumed : ConsumeL w k cfg c bytes d effects obs work)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (snap : List Bytes) : TranscriptHeld k d (hist (pushAll snap tr obs)) := by
  induction consumed generalizing tr with
  | empty c => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | «prefix» c bytes _ _ => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | message c d e bytes frame rest m first tail obs work _ decoded received _ ih =>
    cases received with
    | accept phase order checked _ =>
      rw [pushAll_append]
      exact ih (rep.commit ext retryRandom running order checked snap)
        (inv.committed retryRandom rep running order checked (framing.1 _ _ _ decoded).2 snap)
        (by rw [commit_failed]; exact running)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | unknown _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap

theorem DeliverL.transcriptHeld {c d : State} {kind : UInt8} {bytes : Bytes}
    {effects : List Effect} {obs : List Obs} (delivered : DeliverL w k cfg c kind bytes d effects obs)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (snap : List Bytes) : TranscriptHeld k d (hist (pushAll snap tr obs)) := by
  cases delivered with
  | handshake _ _ _ _ _ _ _ consumed =>
    exact consumed.transcriptHeld framing ext retryRandom rep inv running snap
  | application => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | canceledData => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | closure => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | canceled => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | fatal => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | rejected _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap

theorem ReceiveRecordL.transcriptHeld {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (received : ReceiveRecordL w k cfg c r d effects obs)
    {tr : List Tls.RuntimeStep} (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (snap : List Bytes) : TranscriptHeld k d (hist (pushAll snap tr obs)) := by
  cases received with
  | ccs => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | plain _ _ _ _ _ _ _ delivered =>
    exact delivered.transcriptHeld framing ext retryRandom rep inv running snap
  | encrypted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    have v : Keeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have tv : TKeeps c (bumpRead cfg { c with earlySkipEnded := true }) := by
      unfold bumpRead; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f : (bumpRead cfg { c with earlySkipEnded := true }).failed = c.failed := by
      unfold bumpRead; split <;> rfl
    have inv' : TranscriptHeld k (bumpRead cfg { c with earlySkipEnded := true }) (hist tr) :=
      inv.keep (fun g => ⟨f ▸ g, tv⟩)
    exact delivered.transcriptHeld framing ext retryRandom (rep.keep v f) inv' (f.trans running) snap
  | handshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivered =>
    exact delivered.transcriptHeld framing ext retryRandom
      (rep.keep (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl)
      (inv.keep (fun g => ⟨g, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)) running snap
  | badHeader _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | badMac _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | badHandshakeAlert _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | badInner _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | skip => exact inv.quiet rfl (fun _ => ⟨running, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | skipExceeded _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | exhausted _ _ _ _ _ abort => exact abort.transcriptHeld inv snap

theorem LocalFlightL.transcriptHeld {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (flight : LocalFlightL w k cfg c messages d effects obs)
    {tr : List Tls.RuntimeStep} (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (running : c.failed = false)
    (snap : List Bytes) : TranscriptHeld k d (hist (pushAll snap tr obs)) := by
  induction flight generalizing tr with
  | last c m phase order checked _ enc =>
    exact inv.committed retryRandom rep running order checked enc snap
  | more c d m rest phase effects obs _ order checked _ enc _ ih =>
    rw [pushAll_append]
    exact ih (rep.commit ext retryRandom running order checked snap)
      (inv.committed retryRandom rep running order checked enc snap)
      (by rw [commit_failed]; exact running)

theorem StepL.transcriptHeld {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) {tr : List Tls.RuntimeStep}
    (framing : CodecFraming w) (ext : CodecExtensions w)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom)
    (rep : Replays w cfg c tr) (inv : TranscriptHeld k c (hist tr)) (snap : List Bytes) :
    TranscriptHeld k d (hist (pushAll snap tr obs)) := by
  cases step with
  | receive _ _ _ _ _ running _ _ _ received =>
    exact received.transcriptHeld framing ext retryRandom rep inv running snap
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | ignored => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | send sent m phase _ running _ _ order checked _ enc chunks _ _ _ emit =>
    refine emit.preserve (fun s => TranscriptHeld k s _) (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)) ?_
    have committed := inv.committed retryRandom rep running order checked enc snap
    have v := commit_tkeeps (w := w) (k := k) (cfg := cfg) cfg.side m phase chunks.same
    exact committed.keep (fun _ => ⟨by rw [commit_failed]; exact running, v⟩)
  | sendFlight planned sent _ _ _ _ running _ _ flight _ _ _ _ emit =>
    refine emit.preserve (fun s => TranscriptHeld k s _) (fun _ _ h => h.keep (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)) ?_
    have held := flight.transcriptHeld ext retryRandom rep inv running snap
    exact held.keep (d := sentFlight c planned sent) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
  | abortNegotiation _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | share => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | flush => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | application d _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f, TKeeps.write sent.same⟩) snap
  | earlyApplication d _ _ _ _ _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := TKeeps.write sent.same; exact ⟨this.transcript, this.hash, this.phase, this.retry, this.serverHello, this.response⟩⟩) snap
  | ccs => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | close d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := TKeeps.write sent.same; exact ⟨this.transcript, this.hash, this.phase, this.retry, this.serverHello, this.response⟩⟩) snap
  | cancel d _ _ _ sent =>
    exact inv.quiet rfl (fun f => ⟨(sent.sameView).failed ▸ f,
      by have := TKeeps.write sent.same; exact ⟨this.transcript, this.hash, this.phase, this.retry, this.serverHello, this.response⟩⟩) snap
  | cleanEnd => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | truncatedEnd => exact inv.quiet rfl (fun f => by simp [erase] at f) snap
  | transportFailure =>
    exact inv.quiet (by split <;> rfl) (fun f => by simp [erase] at f) snap
  | internalFailure _ _ _ _ abort => exact abort.transcriptHeld inv snap
  | tick =>
    exact inv.quiet (by simp [tickObs, obsEvents]) (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | exporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap
  | earlyExporter => exact inv.quiet rfl (fun f => ⟨f, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) snap

end Steps

/-- RFC 8446 section 4.4.1: at every state of a run that has not failed, the
engine's transcript is the protocol's transcript of the main handshake in
the run's log, under the engine's hash. -/
theorem LabeledRun.transcriptHeld {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) : ∀ n, TranscriptHeld k (r.states n) (hist (r.trace n))
  | 0 => by
    rw [r.initial]
    exact TranscriptHeld.start k cfg.startTimeMs
  | n + 1 => (r.labeled n).transcriptHeld r.supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      r.supported.codecExtensions r.supported.retryRandom (r.replays n)
      (LabeledRun.transcriptHeld r n) _

#print axioms LabeledRun.transcriptHeld

end TlsEngine
