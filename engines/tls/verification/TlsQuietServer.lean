import TlsQuietWalk

/-! # The server twin of `quiet_reachable`: where it fails as planned

Decision 17's server twin: a live server walk state in its own turn
(`LocalTurn`: `.answerHello` through `.serverFinished`) reaches, by own events
alone, a state that owes QUIC nothing. As planned it is false after a
ServerHello that selected no PSK when the server has no credential to
authenticate with:

- `SentServerHello` does not read `cfg.credentials`, so a server may send a
  ServerHello that selects no PSK although no credential is usable
  (`UsableCredential` is read only by `LocalAbortAllowed`, at
  `.answerHello`).
- From `.serverAuth` with no PSK selected, the next own messages are an
  optional CertificateRequest and then a Certificate (RFC 8446 section 2,
  Figure 1; `nextPhase`). A server Certificate needs a configured
  credential (`SentCertificate`), and a Finished at `.serverAuth` needs a
  selected PSK.
- A QUIC walk has no own event that fails the connection (`EventStep`: a
  refusal answers a delivered message only), while the stream engine has
  `Step.abortNegotiation` and `Step.internalFailure`.

`serverAuth_stuck`: with no configured credential, a server in that window
stays in it under every path of own events, and no state on such a path is
`QuietAfter` any history. The supervisor decides the fix (board, "Needs a
decision").
-/

namespace TlsEngine

noncomputable section

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- A live server past a ServerHello that selected no PSK, before its
Certificate. -/
def ServerAuthWindow (c : State) : Prop :=
  c.failed = false ∧ (c.phase = .serverAuth ∨ c.phase = .serverCertificate) ∧
    c.selectedPsk = none ∧ c.serverFinished = false ∧ c.clientFinished = false

/-- RFC 8446 section 4.4.2: a server Certificate carries a configured
credential's chain. -/
theorem no_server_certificate (server : cfg.side = .server) (none_ : cfg.credentials = [])
    {now : Nat} {c : State} {cert : Certificate} :
    ¬ SenderChecks w k cfg now c cfg.side (.certificate cert) := by
  rw [server]
  simp [SenderChecks, SentCertificate, none_]

/-- One own event keeps a server with no credential in the window. -/
theorem ServerAuthWindow.eventStep (server : cfg.side = .server) (none_ : cfg.credentials = [])
    {c d : State} {ev : QuicEvent} (h : ServerAuthWindow c) (own : ev.Own)
    (step : EventStep w k cfg c ev d) : ServerAuthWindow d := by
  obtain ⟨running, phase, psk, sfin, cfin⟩ := h
  cases step with
  | took => exact absurd own id
  | refused => exact absurd own id
  | aborted _ allowed =>
    rcases phase with ph | ph <;> simp [LocalAbortAllowed, ph] at allowed
  | secret => exact ⟨running, phase, psk, sfin, cfin⟩
  | @sent m p _ _ order _ sender =>
    have keep {α : Type} (f : State → α)
        (t : ∀ (u : State) (bytes : Bytes), f { u with transcript := bytes } = f u)
        (q : ∀ (u : State) (p : Phase) (b : Bool), f { u with phase := p, firstServerMessage := b } = f u) :
        f (commitMessage w k cfg c cfg.side m p) = f (applyMessage w k cfg c cfg.side m) :=
      commitMessage_proj f t q w k cfg c cfg.side m p
    rw [server] at order sender keep
    cases m with
    | certificateRequest cr =>
      have toCert : p = .serverCertificate := by
        rcases phase with ph | ph <;> simp [nextPhase, ph, psk] at order
        exact order.symm
      refine ⟨by rw [server, commit_failed]; exact running, by
        rw [server, commitMessage_phase, toCert]; exact Or.inr rfl, ?_, ?_, ?_⟩
      · rw [server, keep State.selectedPsk (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp only [applyMessage]
        split <;> exact psk
      · rw [server, keep State.serverFinished (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp only [applyMessage]
        split <;> exact sfin
      · rw [server, keep State.clientFinished (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp only [applyMessage]
        split <;> exact cfin
    | certificate cert =>
      exact absurd (by rw [← server] at sender; exact sender) (no_server_certificate server none_)
    | finished v =>
      rcases phase with ph | ph <;> simp [nextPhase, ph, psk] at order
    | keyUpdate r =>
      rcases phase with ph | ph <;> simp [nextPhase, ph, sfin] at order
    | newSessionTicket t =>
      rcases phase with ph | ph <;> simp [nextPhase, ph, sfin, cfin] at order
    | _ => rcases phase with ph | ph <;> simp [nextPhase, ph] at order

/-- The counterexample to the server twin as planned: a server with no
configured credential, live after a ServerHello that selected no PSK and
before its Certificate, stays in that window under every path of own
events, and no state on the path owes QUIC nothing (`LocalTurn` holds). -/
theorem serverAuth_stuck (server : cfg.side = .server) (none_ : cfg.credentials = [])
    {c d : State} {events : List QuicEvent} (h : ServerAuthWindow c)
    (path : EventPath w k cfg c events d) (own : ∀ ev ∈ events, ev.Own) (past : List QuicEvent) :
    ServerAuthWindow d ∧ ¬ QuietAfter cfg past d := by
  have window : ServerAuthWindow d := by
    induction path with
    | nil => exact h
    | cons step _ ih =>
      exact ih (h.eventStep server none_ (own _ (List.mem_cons_self ..)) step)
        (fun ev mem => own ev (List.mem_cons_of_mem _ mem))
  refine ⟨window, fun quiet => ?_⟩
  obtain ⟨running, phase, _, _, _⟩ := window
  have notConnected : d.phase ≠ .connected := by rcases phase with ph | ph <;> simp [ph]
  apply quiet.1 running notConnected
  rcases phase with ph | ph <;> simp [LocalTurn, server, ph]

#print axioms serverAuth_stuck

end

end TlsEngine
