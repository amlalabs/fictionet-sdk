import TlsWindowShape
import TlsClientWindow

/-! # The client window's message invariant

Fable's `client_flight_enabled` decision (2026-11-18), "The client-window
invariant", first half: `ClientMessagesInv`, the fields messages set. A
reachable client that holds the server's Finished and has not sent its own
keeps what its next messages need:

- the phase is `.clientStart`, `.clientVerify` or `.clientFinished`, with no
  post-handshake response (`reachable_window`; `.clientCertificate` is
  unreachable, `reachable_not_clientCertificate`);
- accepted early data not yet ended means `.clientStart` and no
  CertificateRequest (RFC 8446 sections 4.2.10, 4.3.2 and 4.5), and an
  ended one means the phase has moved past `.clientStart`;
- the request's context is empty (section 4.3.2: "This field SHALL be zero
  length unless used for the post-handshake authentication exchanges");
- the own certificate type is X.509 or a raw public key (section 4.4.2,
  RFC 7250);
- at `.clientVerify`, the Certificate sent promised a credential, its leaf,
  and a scheme the request lists that the leaf key can sign with (sections
  4.4.2.2 and 4.4.3).

`MessagesKept` holds of every reachable state (`Reachable.messagesKept`), and
`reachable_clientMessagesInv` gives `ClientMessagesInv` in the window.
-/

namespace TlsEngine

/-- RFC 8446 sections 4.4.2.2 and 4.4.3: what a client's own nonempty
Certificate promised its CertificateVerify. -/
def VerifyPromise (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  ∃ cert, ∃ cred ∈ cfg.credentials, ∃ leaf rest req ss scheme,
    c.ownCertificate = some cert ∧
    cert.certificateList.map Tls.CertificateEntry.certData = cred.chain ∧
    cred.chain = leaf :: rest ∧ c.initialRequest = some req ∧ sigs w req.extensions ss ∧
    scheme ∈ ss ∧ scheme ∈ cred.schemes ∧ k.keyCompatible leaf scheme = true

/-- The phases after EndOfEarlyData can have been sent. -/
def LaterPhase (p : Phase) : Prop :=
  p = .clientCertificate ∨ p = .clientVerify ∨ p = .clientFinished ∨ p = .connected

/-- What every reachable state keeps about the fields the client's last
flight reads. -/
def MessagesKept (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  (c.earlyEnded = true → LaterPhase c.phase) ∧
  (c.earlyAccepted = true → c.earlyEnded = false → ¬ LaterPhase c.phase) ∧
  (∀ req, c.initialRequest = some req → req.context = []) ∧
  (c.ownCertificateType = 0 ∨ c.ownCertificateType = 2) ∧
  (cfg.side = .client → c.phase = .clientVerify → VerifyPromise w k cfg c)

/-- Fable's `ClientMessagesInv`, with `.clientCertificate` dropped from the
phase list (it is unreachable). -/
def ClientMessagesInv (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  (c.phase = .clientStart ∨ c.phase = .clientVerify ∨ c.phase = .clientFinished) ∧
  c.response = none ∧
  (c.earlyAccepted = true → c.earlyEnded = false → c.phase = .clientStart) ∧
  (c.earlyAccepted = true → c.initialRequest = none) ∧
  (c.earlyEnded = true → c.phase ≠ .clientStart) ∧
  (∀ req, c.initialRequest = some req → req.context = []) ∧
  (c.ownCertificateType = 0 ∨ c.ownCertificateType = 2) ∧
  (c.phase = .clientVerify → VerifyPromise w k cfg c)

theorem MessagesKept.start (w : Codec) (k : Crypto) (cfg : Config) (now : Nat) :
    MessagesKept w k cfg ({ nowMs := now } : State) := by
  simp [MessagesKept, LaterPhase]

theorem MessagesKept.erase (w : Codec) (k : Crypto) (cfg : Config) (c : State) :
    MessagesKept w k cfg (erase c) := by
  simp [MessagesKept, LaterPhase, TlsEngine.erase]

theorem MessagesKept.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : MessagesKept w k cfg d := by
  rw [abort.erased]
  exact MessagesKept.erase w k cfg c

theorem MessagesKept.same {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    (same : SameButWrite c d) (h : MessagesKept w k cfg c) : MessagesKept w k cfg d := by
  rw [same]
  exact h

theorem MessagesKept.bumpRead {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (h : MessagesKept w k cfg c) : MessagesKept w k cfg (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

/-! ## What the checks of one message give -/

/-- What `MessagesKept.commit` needs from the checks and the sender checks,
in a form that reads no write key. -/
def MessageFacts (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) :
    Prop :=
  (∀ cr, m = .certificateRequest cr → c.phase ≠ .connected → cr.context = []) ∧
  (∀ es, m = .encryptedExtensions es → ∀ t ∈ ([19, 20] : List UInt16), ∀ kind,
    ExtIs w es t (.certificateType kind) → kind = 0 ∨ kind = 2) ∧
  (s = .client → s = cfg.side → ∀ cert, m = .certificate cert → cert.certificateList ≠ [] →
    c.phase ≠ .connected →
    ∃ cred ∈ cfg.credentials, ∃ leaf rest req ss scheme,
      cert.certificateList.map Tls.CertificateEntry.certData = cred.chain ∧
      cred.chain = leaf :: rest ∧ c.initialRequest = some req ∧ sigs w req.extensions ss ∧
      scheme ∈ ss ∧ scheme ∈ cred.schemes ∧ k.keyCompatible leaf scheme = true)

theorem MessageFacts.same {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {s : Side}
    {m : Body} (same : SameButWrite c d) (facts : MessageFacts w k cfg c s m) :
    MessageFacts w k cfg d s m := by
  rw [same]
  exact facts

/-- The request a client's handshake Certificate answers. -/
theorem requestFor_client {c : State} {context : Bytes} (phase : c.phase ≠ .connected)
    (found : (requestFor c .client context).isSome) :
    ∃ req, c.initialRequest = some req ∧ req.context = context ∧
      requestFor c .client context = some req := by
  unfold requestFor at found ⊢
  simp only [reduceCtorEq, ↓reduceIte, phase] at found ⊢
  cases hr : c.initialRequest with
  | none => simp [hr] at found
  | some req =>
    rw [hr] at found
    by_cases eq : (req.context == context) = true
    · exact ⟨req, rfl, by simpa using eq, by simp [eq]⟩
    · simp [Option.filter, eq] at found

theorem messageFacts_of_checks {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} (checked : Good (handshakeChecks w k cfg c s m))
    (sender : s = cfg.side → SenderChecks w k cfg c.nowMs c s m) : MessageFacts w k cfg c s m := by
  refine ⟨?_, ?_, ?_⟩
  · rintro cr rfl phase
    exact checked ((c.phase ≠ .connected → cr.context = []), 47)
      (by simp [handshakeChecks, messageChecks, requestChecks]) phase
  · rintro es rfl
    exact checked ((∀ t ∈ ([19, 20] : List UInt16), ∀ kind, ExtIs w es t (.certificateType kind) →
        (kind = 0 ∨ kind = 2) ∧ ∃ kinds,
          ExtIs w (helloOf c).exts t (.certificateTypes kinds) ∧ kind ∈ kinds), 47)
      (by simp [handshakeChecks, messageChecks, eeChecks])
      |> fun h t ht kind is => (h t ht kind is).1
  · rintro rfl own cert rfl nonempty phase
    have found : (requestFor c .client cert.context).isSome :=
      checked ((if Side.client = .server then cert.context = [] else
          (requestFor c .client cert.context).isSome), 47)
        (by simp [handshakeChecks, messageChecks, certificateChecks])
    obtain ⟨req, initial, _, request⟩ := requestFor_client phase found
    have sent := sender own
    simp only [SenderChecks, SentCertificate] at sent
    rcases sent with ⟨empty, _⟩ | ⟨cred, member, chain, _, _, fits, _⟩
    · exact absurd empty nonempty
    · have es : certificateExtensions c .client cert = req.extensions := by
        simp [certificateExtensions, request]
      obtain ⟨⟨leaf, rest, hchain, ss, scheme, hsigs, inSs, inSchemes, compatible⟩, _⟩ :=
        fits.1 trivial
      rw [es] at hsigs
      exact ⟨cred, member, leaf, rest, req, ss, scheme, chain, hchain, initial, hsigs, inSs,
        inSchemes, compatible⟩

/-! ## One committed message -/

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_ownCertificateType (ch : ClientHello) :
    (installEarly w k cfg c ch).ownCertificateType = c.ownCertificateType := by
  unfold installEarly; split <;> rfl
@[simp] theorem installHandshake_ownCertificateType (sh : ServerHello) :
    (installHandshake w k cfg c sh).ownCertificateType = c.ownCertificateType := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installApplication_ownCertificateType (m : Body) :
    (installApplication w k cfg c m).ownCertificateType = c.ownCertificateType := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem setTraffic_ownCertificateType (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).ownCertificateType = c.ownCertificateType := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_ownCertificateType (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).ownCertificateType = c.ownCertificateType := by
  unfold startResponse; split <;> rfl
@[simp] theorem installEarly_ownCertificate (ch : ClientHello) :
    (installEarly w k cfg c ch).ownCertificate = c.ownCertificate := by
  unfold installEarly; split <;> rfl
@[simp] theorem installHandshake_ownCertificate (sh : ServerHello) :
    (installHandshake w k cfg c sh).ownCertificate = c.ownCertificate := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installApplication_ownCertificate (m : Body) :
    (installApplication w k cfg c m).ownCertificate = c.ownCertificate := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_earlyEnded (m : Body) :
    (installApplication w k cfg c m).earlyEnded = c.earlyEnded := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem setTraffic_ownCertificate (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).ownCertificate = c.ownCertificate := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_ownCertificate (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).ownCertificate = c.ownCertificate := by
  unfold startResponse; split <;> rfl

end Fields
/-- The type `applyMessage` reads from an EncryptedExtensions is one the
checks allowed, or the default X.509. -/
theorem selectedType_ok {w : Codec} {es : List Extension} {t : UInt16}
    (ok : ∀ kind, ExtIs w es t (.certificateType kind) → kind = 0 ∨ kind = 2) :
    (match (findExt es t).bind (w.extension .ee t) with
      | some (.certificateType kind) => kind | _ => 0) = 0 ∨
    (match (findExt es t).bind (w.extension .ee t) with
      | some (.certificateType kind) => kind | _ => 0) = 2 := by
  rcases hr : (findExt es t).bind (w.extension .ee t) with _ | v
  · exact Or.inl rfl
  · cases v
    case certificateType kind =>
      obtain ⟨bytes, hf, hv⟩ := Option.bind_eq_some_iff.mp hr
      exact ok kind ⟨bytes, hf, hv⟩
    all_goals exact Or.inl rfl
/-- A commit that keeps the fields `MessagesKept` reads (or clears early
acceptance) keeps it, given the three phase facts. -/
theorem MessagesKept.of_fields {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    (h : MessagesKept w k cfg c)
    (ea : d.earlyAccepted = true → c.earlyAccepted = true) (ee : d.earlyEnded = c.earlyEnded)
    (ir : d.initialRequest = c.initialRequest) (ot : d.ownCertificateType = c.ownCertificateType)
    (oc : d.ownCertificate = c.ownCertificate)
    (later : c.earlyEnded = true → LaterPhase d.phase)
    (notLater : c.earlyAccepted = true → c.earlyEnded = false → ¬ LaterPhase d.phase)
    (promise : cfg.side = .client → d.phase = .clientVerify → c.phase = .clientVerify) :
    MessagesKept w k cfg d := by
  obtain ⟨_, _, hR, hT, hP⟩ := h
  refine ⟨fun e => later (by rw [← ee]; exact e), fun a e => notLater (ea a) (by rw [← ee]; exact e),
    fun r hr => hR r (by rw [← ir]; exact hr), by rw [ot]; exact hT, ?_⟩
  intro side v
  obtain ⟨cert, cred, mem, leaf, rest, req, ss, scheme, a1, a2, a3, a4, rest'⟩ :=
    hP side (promise side v)
  exact ⟨cert, cred, mem, leaf, rest, req, ss, scheme, by rw [oc]; exact a1, a2, a3,
    by rw [ir]; exact a4, rest'⟩

set_option hygiene false in
local macro "prep" : tactic => `(tactic| (
  obtain ⟨hEnded, hAccepted, hRequest, hType, hPromise⟩ := h
  obtain ⟨fRequest, fType, fPromise⟩ := facts
  unfold MessagesKept VerifyPromise
  rw [commitMessage_phase,
    commitMessage_proj State.earlyAccepted (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.earlyEnded (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.initialRequest (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.ownCertificateType (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.ownCertificate (fun _ _ => rfl) (fun _ _ _ => rfl)]
  unfold VerifyPromise at hPromise))

set_option hygiene false in
/-- The fields of a message that is not one of the four `MessagesKept`
reads. -/
local macro "fields" f:term : tactic => `(tactic| (
  rw [commitMessage_proj $f (fun _ _ => rfl) (fun _ _ _ => rfl)]
  simp only [applyMessage]
  (repeat' split) <;>
    simp_all [installEarly_earlyAccepted, installEarly_earlyEnded, installEarly_initialRequest,
      installEarly_ownCertificateType, installEarly_ownCertificate,
      installHandshake_earlyAccepted, installHandshake_earlyEnded, installHandshake_initialRequest,
      installHandshake_ownCertificateType, installHandshake_ownCertificate,
      installApplication_earlyAccepted, installApplication_earlyEnded,
      installApplication_initialRequest, installApplication_ownCertificateType,
      installApplication_ownCertificate, setTraffic_earlyAccepted, setTraffic_earlyEnded,
      setTraffic_initialRequest, setTraffic_ownCertificateType, setTraffic_ownCertificate]))

theorem MessagesKept.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (h : MessagesKept w k cfg c) (order : nextPhase w c s m = some p)
    (facts : MessageFacts w k cfg c s m) :
    MessagesKept w k cfg (commitMessage w k cfg c s m p) := by
  cases m
  case encryptedExtensions es =>
    prep
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    subst order
    have tOk := fun t ht => selectedType_ok (w := w) (es := es) (t := t) (fType es rfl t ht)
    simp only [applyMessage]
    refine ⟨fun e => by simp_all [LaterPhase], fun _ _ => by simp [LaterPhase], hRequest, ?_,
      by simp⟩
    by_cases hs : cfg.side = .client
    · simp only [hs, ↓reduceIte]
      exact tOk 19 (by simp)
    · simp only [hs, ↓reduceIte]
      exact tOk 20 (by simp)
  case certificateRequest cr =>
    prep
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    all_goals obtain ⟨_, rfl⟩ := order
    all_goals simp only [applyMessage, hph, reduceCtorEq, ↓reduceIte]
    all_goals refine ⟨by simp_all [LaterPhase], by simp_all [LaterPhase], ?_, hType, by simp⟩
    all_goals first
      | exact hRequest
      | (intro req hr
         simp only [Option.some.injEq] at hr
         subst hr
         exact fRequest _ rfl (by simp [hph]))
  case certificate cert =>
    prep
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    all_goals obtain ⟨acc, req, rfl⟩ := order
    all_goals simp only [applyMessage, hph, reduceCtorEq, ↓reduceIte, apply_ite State.earlyEnded,
      apply_ite State.earlyAccepted, apply_ite State.initialRequest,
      apply_ite State.ownCertificateType, apply_ite State.ownCertificate,
      startResponse_earlyEnded, startResponse_earlyAccepted, startResponse_initialRequest,
      startResponse_ownCertificateType, startResponse_ownCertificate]
    all_goals (repeat' split) <;> simp_all [LaterPhase]
    all_goals (intro hs; exact absurd hs.symm ‹¬Side.client = cfg.side›)
  case endOfEarlyData =>
    prep
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    subst order
    simp only [applyMessage]
    split <;> simp_all [LaterPhase]
  all_goals
    have hE := h.1
    have hA := h.2.1
    refine MessagesKept.of_fields h (by fields State.earlyAccepted) (by fields State.earlyEnded)
      (by fields State.initialRequest) (by fields State.ownCertificateType)
      (by fields State.ownCertificate) ?_ ?_ ?_
    all_goals rw [commitMessage_phase]
    all_goals clear h facts
    all_goals cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    all_goals (try obtain ⟨_, _, rfl⟩ := order)
    all_goals (repeat' split) <;> simp_all [LaterPhase]


/-! ## Every step -/

theorem Side.peer_ne (s : Side) : s.peer ≠ s := by
  cases s <;> simp [Side.peer]

theorem MessagesKept.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : MessagesKept w k cfg c)
    (consumed : Consume w k cfg c bytes d effects work) : MessagesKept w k cfg d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    have checked := ‹Good (handshakeChecks _ _ _ _ _ _)›
    exact ih (h.commit ‹nextPhase _ _ _ _ = some _›
      (messageFacts_of_checks checked (fun own => absurd own (Side.peer_ne _))))
  | malformed _ _ _ _ _ _ _ _ abort => exact MessagesKept.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact MessagesKept.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact MessagesKept.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact MessagesKept.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact MessagesKept.abort abort

theorem MessagesKept.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : MessagesKept w k cfg c) (delivered : Deliver w k cfg c kind bytes d effects) :
    MessagesKept w k cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact MessagesKept.erase w k cfg c
  case rejected => exact MessagesKept.abort (by assumption)
  case canceledRejected => exact MessagesKept.abort (by assumption)
  all_goals exact h

theorem MessagesKept.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : MessagesKept w k cfg c)
    (received : ReceiveRecord w k cfg c r d effects) : MessagesKept w k cfg d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact MessagesKept.deliver
      (MessagesKept.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h) delivered
  case badHeader => exact MessagesKept.abort (by assumption)
  case badMac => exact MessagesKept.abort (by assumption)
  case badInner => exact MessagesKept.abort (by assumption)
  case skipExceeded => exact MessagesKept.abort (by assumption)
  case exhausted => exact MessagesKept.abort (by assumption)
  all_goals exact h

theorem MessagesKept.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (h : MessagesKept w k cfg c)
    (flight : LocalFlight w k cfg c messages d effects) : MessagesKept w k cfg d := by
  induction flight with
  | last _ _ _ order checked sender _ =>
    exact h.commit order (messageFacts_of_checks checked (fun _ => sender))
  | more _ _ _ _ _ _ _ order checked sender _ _ ih =>
    exact ih (h.commit order (messageFacts_of_checks checked (fun _ => sender)))

theorem MessagesKept.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (h : MessagesKept w k cfg c)
    (step : Step w k cfg c input d effects) : MessagesKept w k cfg d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact MessagesKept.abort (by assumption)
  case send =>
    rename_i order checked sender _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((h.same same).commit ((nextPhase_same same _ _).trans order)
        ((messageFacts_of_checks checked (fun _ => sender)).same same))
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight flight).same same)
  case abortNegotiation => exact MessagesKept.abort (by assumption)
  case invalidSelectedBinder => exact MessagesKept.abort (by assumption)
  case invalidSelectedBinderFlight => exact MessagesKept.abort (by assumption)
  case application =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case earlyApplication =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case close =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case cancelClose =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case cancel =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case truncatedEnd => exact MessagesKept.erase w k cfg c
  case transportFailure => exact MessagesKept.erase w k cfg c
  case internalFailure => exact MessagesKept.abort (by assumption)
  all_goals exact h

theorem Reachable.messagesKept {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : MessagesKept w k cfg e.connection := by
  induction reach with
  | initial => exact MessagesKept.start w k cfg _
  | step _ transition ih =>
    cases transition
    case input => exact ih.step ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-- Fable's `ClientMessagesInv` holds of every reachable client between the
server's Finished and its own (RFC 8446 sections 4.4.4, 4.5 and 4.4.2). -/
theorem reachable_clientMessagesInv {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (client : cfg.side = .client)
    (server : e.connection.serverFinished = true) (own : e.connection.clientFinished = false) :
    ClientMessagesInv w k cfg e.connection := by
  obtain ⟨phase, response⟩ := reachable_window reach server own
  obtain ⟨hEnded, hAccepted, hRequest, hType, hPromise⟩ := reach.messagesKept
  have noRequest := reach.noEarlyRequest
  refine ⟨phase, response, ?_, ?_, ?_, hRequest, hType, hPromise client⟩
  · intro a n
    have := hAccepted a n
    rcases phase with h | h | h <;> simp_all [LaterPhase]
  · intro a
    have psk := noRequest.1 a
    cases hr : e.connection.initialRequest with
    | none => rfl
    | some _ =>
      have := noRequest.2.1 (by simp [hr])
      rw [this] at psk
      cases psk
  · intro n
    have := hEnded n
    intro h
    simp [LaterPhase, h] at this

#print axioms Reachable.messagesKept
#print axioms reachable_clientMessagesInv

end TlsEngine
