import TlsEarlyRead

/-! # Accepted early data and a main-handshake CertificateRequest exclude each other

Fable's `client_flight_enabled` decision expected `.clientCertificate` to be
unreachable ("Not verified"). It is: an endpoint reaches it only by
EndOfEarlyData with a main-handshake CertificateRequest held, EndOfEarlyData
needs early data accepted, an EncryptedExtensions accepts early data only
with the first PSK selected (`EarlyParameters`, RFC 8446 section 4.2.10),
and a main-handshake CertificateRequest comes only with no PSK selected
(`nextPhase`, section 4.3.2: "Servers which are authenticating with a PSK
MUST NOT send the CertificateRequest message in the main handshake").
`NoEarlyRequest` holds of every reachable state, on both sides.
-/

namespace TlsEngine

/-- What every reachable state keeps about early data and the main-handshake
request. -/
def NoEarlyRequest (c : State) : Prop :=
  (c.earlyAccepted = true → c.selectedPsk = some 0) ∧
  (c.initialRequest.isSome → c.selectedPsk = none) ∧
  ((c.phase = .start ∨ c.phase = .retryHello ∨ c.phase = .answerHello) →
    c.earlyAccepted = false ∧ c.initialRequest = none) ∧
  c.phase ≠ .clientCertificate

theorem NoEarlyRequest.start (now : Nat) : NoEarlyRequest ({ nowMs := now } : State) := by
  simp [NoEarlyRequest]

theorem NoEarlyRequest.erase (c : State) : NoEarlyRequest (erase c) := by
  simp [NoEarlyRequest, TlsEngine.erase]

theorem NoEarlyRequest.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : NoEarlyRequest d := by
  rw [abort.erased]
  exact NoEarlyRequest.erase c

theorem NoEarlyRequest.same {c d : State} (same : SameButWrite c d) (h : NoEarlyRequest c) :
    NoEarlyRequest d := by
  rw [same]
  exact h

theorem NoEarlyRequest.bumpRead {cfg : Config} {c : State} (h : NoEarlyRequest c) :
    NoEarlyRequest (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_initialRequest (ch : ClientHello) :
    (installEarly w k cfg c ch).initialRequest = c.initialRequest := by
  unfold installEarly; split <;> rfl
@[simp] theorem installHandshake_initialRequest (sh : ServerHello) :
    (installHandshake w k cfg c sh).initialRequest = c.initialRequest := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installApplication_initialRequest (m : Body) :
    (installApplication w k cfg c m).initialRequest = c.initialRequest := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_earlyAccepted (m : Body) :
    (installApplication w k cfg c m).earlyAccepted = c.earlyAccepted := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_selectedPsk (m : Body) :
    (installApplication w k cfg c m).selectedPsk = c.selectedPsk := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem setTraffic_initialRequest (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).initialRequest = c.initialRequest := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_initialRequest (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).initialRequest = c.initialRequest := by
  unfold startResponse; split <;> rfl

end Fields

/-- The check of an EndOfEarlyData: early data was accepted (RFC 8446
section 4.5). -/
theorem eoed_accepted {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    (checked : Good (handshakeChecks w k cfg c s .endOfEarlyData)) : c.earlyAccepted = true := by
  have all := checked
  simp only [Good, handshakeChecks, messageChecks, List.singleton_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at all
  exact all.2.1

/-- What `NoEarlyRequest.commit` needs from the checks, in a form that does
not read the write keys. -/
theorem eoed_of_checks {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side} {m : Body}
    (checked : Good (handshakeChecks w k cfg c s m)) :
    m = .endOfEarlyData → c.earlyAccepted = true := by
  rintro rfl
  exact eoed_accepted checked

theorem NoEarlyRequest.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (h : NoEarlyRequest c) (order : nextPhase w c s m = some p)
    (facts : EarlyFacts w k cfg c m) (eoed : m = .endOfEarlyData → c.earlyAccepted = true) :
    NoEarlyRequest (commitMessage w k cfg c s m p) := by
  obtain ⟨hAccepted, hRequest, hEarly, hPhase⟩ := h
  unfold NoEarlyRequest
  rw [commitMessage_phase,
    commitMessage_proj State.earlyAccepted (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.initialRequest (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.selectedPsk (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m
  case endOfEarlyData =>
    have accepted := eoed rfl
    have psk := hAccepted accepted
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    have none : c.initialRequest = none := by
      cases hr : c.initialRequest with
      | none => rfl
      | some _ => simp [hRequest (by simp [hr])] at psk
    subst order
    simp [applyMessage, none, psk, accepted]
  case encryptedExtensions es =>
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
    subst order
    refine ⟨fun has => ?_, ?_, by simp, by simp⟩
    · simp only [applyMessage, decide_eq_true_eq] at has
      exact (facts.2 es rfl has).2.2.1
    · simpa [applyMessage] using hRequest
  all_goals
    cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order hPhase
  all_goals
    simp only [applyMessage, apply_ite State.earlyAccepted, apply_ite State.initialRequest,
      apply_ite State.selectedPsk, installEarly_earlyAccepted, installEarly_initialRequest,
      installEarly_selectedPsk, installHandshake_earlyAccepted, installHandshake_initialRequest,
      installApplication_earlyAccepted, installApplication_initialRequest,
      installApplication_selectedPsk, setTraffic_earlyAccepted, setTraffic_initialRequest,
      setTraffic_selectedPsk, startResponse_earlyAccepted, startResponse_initialRequest,
      startResponse_selectedPsk, hph]
  all_goals obtain ⟨_, _, rfl⟩ := order
  all_goals (repeat' split) <;> simp_all

/-! ## Every step -/

theorem NoEarlyRequest.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : NoEarlyRequest c)
    (consumed : Consume w k cfg c bytes d effects work) : NoEarlyRequest d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    have checked := ‹Good (handshakeChecks _ _ _ _ _ _)›
    exact ih (h.commit ‹nextPhase _ _ _ _ = some _› (earlyFacts_of_checks checked)
      (eoed_of_checks checked))
  | malformed _ _ _ _ _ _ _ _ abort => exact NoEarlyRequest.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact NoEarlyRequest.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact NoEarlyRequest.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact NoEarlyRequest.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact NoEarlyRequest.abort abort

theorem NoEarlyRequest.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : NoEarlyRequest c) (delivered : Deliver w k cfg c kind bytes d effects) :
    NoEarlyRequest d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact NoEarlyRequest.erase c
  case rejected => exact NoEarlyRequest.abort (by assumption)
  case canceledRejected => exact NoEarlyRequest.abort (by assumption)
  all_goals exact h

theorem NoEarlyRequest.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : NoEarlyRequest c)
    (received : ReceiveRecord w k cfg c r d effects) : NoEarlyRequest d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact NoEarlyRequest.deliver
      (NoEarlyRequest.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h) delivered
  case badHeader => exact NoEarlyRequest.abort (by assumption)
  case badMac => exact NoEarlyRequest.abort (by assumption)
  case badInner => exact NoEarlyRequest.abort (by assumption)
  case skipExceeded => exact NoEarlyRequest.abort (by assumption)
  case exhausted => exact NoEarlyRequest.abort (by assumption)
  all_goals exact h

theorem NoEarlyRequest.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (h : NoEarlyRequest c)
    (flight : LocalFlight w k cfg c messages d effects) : NoEarlyRequest d := by
  induction flight with
  | last _ _ _ order checked _ _ =>
    exact h.commit order (earlyFacts_of_checks checked) (eoed_of_checks checked)
  | more _ _ _ _ _ _ _ order checked _ _ _ ih =>
    exact ih (h.commit order (earlyFacts_of_checks checked) (eoed_of_checks checked))

theorem NoEarlyRequest.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (h : NoEarlyRequest c)
    (step : Step w k cfg c input d effects) : NoEarlyRequest d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact NoEarlyRequest.abort (by assumption)
  case send =>
    rename_i sent _ _ _ _ order checked _ _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((h.same same).commit ((nextPhase_same same _ _).trans order)
        ((earlyFacts_of_checks checked).same same) (by rw [same]; exact eoed_of_checks checked))
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight flight).same same)
  case abortNegotiation => exact NoEarlyRequest.abort (by assumption)
  case invalidSelectedBinder => exact NoEarlyRequest.abort (by assumption)
  case invalidSelectedBinderFlight => exact NoEarlyRequest.abort (by assumption)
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
  case truncatedEnd => exact NoEarlyRequest.erase c
  case transportFailure => exact NoEarlyRequest.erase c
  case internalFailure => exact NoEarlyRequest.abort (by assumption)
  all_goals exact h

theorem Reachable.noEarlyRequest {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : NoEarlyRequest e.connection := by
  induction reach with
  | initial => exact NoEarlyRequest.start _
  | step _ transition ih =>
    cases transition
    case input => exact ih.step ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-- Fable's "Not verified" item: no reachable state is at
`.clientCertificate`. -/
theorem reachable_not_clientCertificate {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : e.connection.phase ≠ .clientCertificate :=
  reach.noEarlyRequest.2.2.2

/-- RFC 8446 sections 4.2.10 and 4.3.2: a reachable state never holds both
accepted early data and a main-handshake CertificateRequest. -/
theorem reachable_no_early_request {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) :
    ¬ (e.connection.earlyAccepted = true ∧ e.connection.initialRequest.isSome) := by
  rintro ⟨accepted, request⟩
  have h := reach.noEarlyRequest
  have psk := h.1 accepted
  rw [h.2.1 request] at psk
  cases psk

#print axioms reachable_not_clientCertificate
#print axioms reachable_no_early_request

end TlsEngine
