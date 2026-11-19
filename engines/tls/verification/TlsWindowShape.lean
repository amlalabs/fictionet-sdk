import TlsNoEarlyRequest

/-! # The phase says which Finished messages are in

The first part of Fable's `ClientMessagesInv`: a reachable endpoint between
the server's Finished and the client's is at `.clientStart`,
`.clientVerify` or `.clientFinished` (`.clientCertificate` is unreachable,
TlsNoEarlyRequest.lean) and has no post-handshake response. Before
`.clientStart` neither Finished is in; at `.connected` both are (RFC 8446
sections 2, 4.4.4 and 4.6.2). `WindowShape` holds of every reachable state,
on both sides.
-/

namespace TlsEngine

/-- The phases before the server's Finished. -/
def BeforeServerFinished (p : Phase) : Prop :=
  p = .start ∨ p = .answerHello ∨ p = .retryHello ∨ p = .encryptedExtensions ∨
    p = .serverAuth ∨ p = .serverCertificate ∨ p = .serverVerify ∨ p = .serverFinished

/-- The phases between the server's Finished and the client's. -/
def InClientWindow (p : Phase) : Prop :=
  p = .clientStart ∨ p = .clientCertificate ∨ p = .clientVerify ∨ p = .clientFinished

def WindowShape (c : State) : Prop :=
  (BeforeServerFinished c.phase → c.serverFinished = false ∧ c.clientFinished = false) ∧
  (InClientWindow c.phase → c.serverFinished = true ∧ c.clientFinished = false) ∧
  (c.phase = .connected → c.serverFinished = true ∧ c.clientFinished = true) ∧
  (c.phase ≠ .connected → c.response = none)

theorem WindowShape.start (now : Nat) : WindowShape ({ nowMs := now } : State) := by
  simp [WindowShape, BeforeServerFinished, InClientWindow]

theorem WindowShape.erase (c : State) : WindowShape (erase c) := by
  simp [WindowShape, BeforeServerFinished, InClientWindow, TlsEngine.erase]

theorem WindowShape.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : WindowShape d := by
  rw [abort.erased]
  exact WindowShape.erase c

theorem WindowShape.same {c d : State} (same : SameButWrite c d) (h : WindowShape c) :
    WindowShape d := by
  rw [same]
  exact h

theorem WindowShape.bumpRead {cfg : Config} {c : State} (h : WindowShape c) :
    WindowShape (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_serverFinished (ch : ClientHello) :
    (installEarly w k cfg c ch).serverFinished = c.serverFinished := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_response (ch : ClientHello) :
    (installEarly w k cfg c ch).response = c.response := by
  unfold installEarly; split <;> rfl
@[simp] theorem installHandshake_serverFinished (sh : ServerHello) :
    (installHandshake w k cfg c sh).serverFinished = c.serverFinished := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installHandshake_response (sh : ServerHello) :
    (installHandshake w k cfg c sh).response = c.response := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installApplication_serverFinished (m : Body) :
    (installApplication w k cfg c m).serverFinished = true := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_clientFinished (m : Body) :
    (installApplication w k cfg c m).clientFinished = c.clientFinished := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_response (m : Body) :
    (installApplication w k cfg c m).response = c.response := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem setTraffic_serverFinished (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).serverFinished = c.serverFinished := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_response (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).response = c.response := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_serverFinished (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).serverFinished = c.serverFinished := by
  unfold startResponse; split <;> rfl

end Fields

theorem WindowShape.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (h : WindowShape c) (order : nextPhase w c s m = some p) :
    WindowShape (commitMessage w k cfg c s m p) := by
  obtain ⟨hBefore, hWindow, hConnected, hResponse⟩ := h
  unfold WindowShape
  rw [commitMessage_phase,
    commitMessage_proj State.serverFinished (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.clientFinished (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.response (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, BeforeServerFinished, InClientWindow] at order hBefore hWindow hConnected hResponse
  all_goals
    simp only [applyMessage, apply_ite State.serverFinished, apply_ite State.clientFinished,
      apply_ite State.response, installEarly_serverFinished, installEarly_clientFinished,
      installEarly_response, installHandshake_serverFinished, installHandshake_clientFinished,
      installHandshake_response, installApplication_serverFinished,
      installApplication_clientFinished, installApplication_response,
      setTraffic_serverFinished, setTraffic_clientFinished, setTraffic_response,
      startResponse_serverFinished, startResponse_clientFinished, hph]
  all_goals (try obtain ⟨_, _, rfl⟩ := order)
  all_goals (repeat' split) <;> simp_all [BeforeServerFinished, InClientWindow]

/-! ## Every step -/

theorem WindowShape.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : WindowShape c)
    (consumed : Consume w k cfg c bytes d effects work) : WindowShape d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih (h.commit ‹nextPhase _ _ _ _ = some _›)
  | malformed _ _ _ _ _ _ _ _ abort => exact WindowShape.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact WindowShape.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact WindowShape.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact WindowShape.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact WindowShape.abort abort

theorem WindowShape.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : WindowShape c) (delivered : Deliver w k cfg c kind bytes d effects) :
    WindowShape d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact WindowShape.erase c
  case rejected => exact WindowShape.abort (by assumption)
  case canceledRejected => exact WindowShape.abort (by assumption)
  all_goals exact h

theorem WindowShape.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : WindowShape c)
    (received : ReceiveRecord w k cfg c r d effects) : WindowShape d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact WindowShape.deliver
      (WindowShape.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h) delivered
  case badHeader => exact WindowShape.abort (by assumption)
  case badMac => exact WindowShape.abort (by assumption)
  case badInner => exact WindowShape.abort (by assumption)
  case skipExceeded => exact WindowShape.abort (by assumption)
  case exhausted => exact WindowShape.abort (by assumption)
  all_goals exact h

theorem WindowShape.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (h : WindowShape c)
    (flight : LocalFlight w k cfg c messages d effects) : WindowShape d := by
  induction flight with
  | last _ _ _ order => exact h.commit order
  | more _ _ _ _ _ _ _ order _ _ _ _ ih => exact ih (h.commit order)

theorem WindowShape.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (h : WindowShape c)
    (step : Step w k cfg c input d effects) : WindowShape d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact WindowShape.abort (by assumption)
  case send =>
    rename_i sent _ _ _ _ order _ _ _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((h.same same).commit ((nextPhase_same same _ _).trans order))
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight flight).same same)
  case abortNegotiation => exact WindowShape.abort (by assumption)
  case invalidSelectedBinder => exact WindowShape.abort (by assumption)
  case invalidSelectedBinderFlight => exact WindowShape.abort (by assumption)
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
  case truncatedEnd => exact WindowShape.erase c
  case transportFailure => exact WindowShape.erase c
  case internalFailure => exact WindowShape.abort (by assumption)
  all_goals exact h

theorem Reachable.windowShape {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : WindowShape e.connection := by
  induction reach with
  | initial => exact WindowShape.start _
  | step _ transition ih =>
    cases transition
    case input => exact ih.step ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-- RFC 8446 sections 2 and 4.4.4: a reachable endpoint that holds the
server's Finished and not the client's is at `.clientStart`,
`.clientVerify` or `.clientFinished`, and has no post-handshake response. -/
theorem reachable_window {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (server : e.connection.serverFinished = true)
    (client : e.connection.clientFinished = false) :
    (e.connection.phase = .clientStart ∨ e.connection.phase = .clientVerify ∨
      e.connection.phase = .clientFinished) ∧ e.connection.response = none := by
  obtain ⟨before, _, connected, response⟩ := reach.windowShape
  have notCert := reachable_not_clientCertificate reach
  cases hph : e.connection.phase <;>
    simp_all [BeforeServerFinished, InClientWindow]

#print axioms Reachable.windowShape
#print axioms reachable_window

end TlsEngine
