import TlsQuietWalk

/-! # The client window of `quiet_reachable` in a QUIC mode with 0-RTT

`quiet_client_position` takes `noZeroRtt`, the mode of the service. With
0-RTT allowed, two cases:

- The server did not accept early data (`earlyAccepted = false`: no offer,
  or an EncryptedExtensions without early_data, RFC 8446 section 4.2.10).
  Then the client window is as without 0-RTT: `quiet_client_position_early`
  takes that fact of the position in place of the mode.
- The server accepted early data. RFC 9001 section 8.3: "Clients MUST NOT
  send the EndOfEarlyData message", and the client's Finished follows the
  server's Finished directly. The engine's message order (`nextPhase`) has
  the stream form of RFC 8446 section 2: at `.clientStart` with early data
  accepted and not ended, the only next message is EndOfEarlyData, and a
  QUIC walk has no level for it (`messageLevel`). So no own event moves
  the client, and it never becomes quiet (`earlyAccepted_stuck`).
-/

namespace TlsEngine

noncomputable section

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- `quiet_client_position` in any mode, at a position where early data was
not accepted. -/
theorem quiet_client_position_early (svc : QuicTlsService w)
    (supported : Supported w svc.k svc.cfg) (client : svc.cfg.side = .client) {p : Nat}
    {c : State} (at_ : svc.states[p]? = some c)
    (owes : c.serverFinished = true ∧ c.clientFinished = false) (running : c.failed = false)
    (refused : c.earlyAccepted = false) :
    ∃ events d, EventPath w svc.k svc.cfg c events d ∧
      OwnEvents w svc.k svc.cfg c (svc.events.take p) events ∧
      QuietAfter svc.cfg (svc.events.take p ++ events) d ∧
      d.clientFinished = true ∧ d.failed = false ∧
      ∀ pre l m post, events = pre ++ .sent l m :: post → l ≠ .initial →
        ∃ s, QuicEvent.secret l true s ∈ svc.events.take p ++ pre := by
  refine quiet_client_position_of svc supported client at_ owes running ?_
  rintro ⟨accepted, _⟩
  rw [refused] at accepted
  cases accepted

/-- A live client at `.clientStart` holding early data accepted and not
ended takes no own event other than reporting a secret: its only next
message is EndOfEarlyData, which has no QUIC level (RFC 9001 section 8.3),
and only a server aborts at a hello. -/
theorem EventStep.earlyAccepted_same (client : cfg.side = .client) {c d : State}
    {ev : QuicEvent} (phase : c.phase = .clientStart) (accepted : c.earlyAccepted = true)
    (own : ev.Own) (step : EventStep w k cfg c ev d) : d = c := by
  cases step with
  | took => exact absurd own id
  | refused => exact absurd own id
  | secret => rfl
  | aborted _ allowed => simp [LocalAbortAllowed, client] at allowed
  | @sent m p _ _ order _ _ _ level =>
    rw [client] at order
    cases m <;> simp [nextPhase, phase, accepted] at order <;>
      simp [stateLevel, messageLevel] at level

/-- RFC 9001 section 8.3 against the engine's message order: a live client
walk state between the server's Finished and its own, with early data
accepted and not ended, keeps that state under every path of own events,
and no state on the path is `QuietAfter` any history. -/
theorem earlyAccepted_stuck (client : cfg.side = .client) {c d : State}
    {events : List QuicEvent} (inv : ClientMessagesInv w k cfg c) (running : c.failed = false)
    (accepted : c.earlyAccepted = true) (pending : c.earlyEnded = false)
    (path : EventPath w k cfg c events d) (own : ∀ ev ∈ events, ev.Own) (past : List QuicEvent) :
    d = c ∧ ¬ QuietAfter cfg past d := by
  have phase : c.phase = .clientStart := inv.2.2.1 accepted pending
  have same : d = c := by
    induction path with
    | nil => rfl
    | @cons c' d' e' ev evs step _ ih =>
      have first := step.earlyAccepted_same client phase accepted (own ev (List.mem_cons_self ..))
      subst first
      exact ih inv running accepted pending (fun x mem => own x (List.mem_cons_of_mem _ mem)) phase
  refine ⟨same, fun quiet => ?_⟩
  subst same
  apply quiet.1 running (by simp [phase])
  simp [LocalTurn, client, phase]

#print axioms quiet_client_position_early
#print axioms EventStep.earlyAccepted_same
#print axioms earlyAccepted_stuck

end

end TlsEngine
