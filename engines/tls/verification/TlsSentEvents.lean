import TlsServerFor

/-! # The NewSessionTicket and KeyUpdate cases of `Tls.SentHandshakeEventOk`

Every handshake message an engine logs as its own was committed by a local
send, alone or in a flight, in a state whose checks and sender checks held.
That gives the KeyUpdate case of `Tls.SentHandshakeEventOk` directly. The
NewSessionTicket case also needs the ticket's nonce to be new on the
connection; `Running.serverNonces` keeps a server's nonces equal to those
of the tickets in its log, with no repeats. The EndOfEarlyData case of
`Tls.SentHandshakeEventOk` is `True`.
-/

namespace TlsEngine

/-- Every message of a local flight was checked in the state that
committed it. -/
theorem LocalFlightL.checked {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {obs : List Obs}
    (flight : LocalFlightL w k cfg c messages d effects obs) {e : Tls.HandshakeEvent}
    (mem : e ∈ obsEvents obs) :
    e = messageEvent cfg.side e.body ∧ ∃ c', Good (handshakeChecks w k cfg c' cfg.side e.body) ∧
      SenderChecks w k cfg c'.nowMs c' cfg.side e.body ∧ w.encodable e.body := by
  induction flight with
  | last c m phase _ checked sent encodable =>
    rw [committed_events, List.mem_singleton] at mem
    subst mem
    exact ⟨rfl, c, checked, sent, encodable⟩
  | more c d m rest phase effects obs _ _ checked sent encodable _ ih =>
    unfold obsEvents at mem
    rw [List.filterMap_append] at mem
    rcases List.mem_append.mp mem with here | later
    · have : e ∈ obsEvents (committedObs w cfg c cfg.side m) := here
      rw [committed_events, List.mem_singleton] at this
      subst this
      exact ⟨rfl, c, checked, sent, encodable⟩
    · exact ih later

/-- A message a step logged as this endpoint's own was committed by a local
send whose checks and sender checks held, and the step leaves the
connection running. -/
theorem StepL.localChecked {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) {e : Tls.HandshakeEvent}
    (mem : e ∈ obsEvents obs) (own : e.fromServer = fromServerOf cfg) :
    d.failed = false ∧ e = messageEvent cfg.side e.body ∧
      ∃ c', Good (handshakeChecks w k cfg c' cfg.side e.body) ∧
        SenderChecks w k cfg c'.nowMs c' cfg.side e.body ∧ w.encodable e.body := by
  have notPeer : ∀ obs' : List Obs, (∀ o ∈ obs', o.FromPeer cfg) → e ∉ obsEvents obs' := by
    intro obs' peer mem'
    have := peer _ (obsEvents_mem mem')
    simp only [Obs.FromPeer, own] at this
    cases h : fromServerOf cfg <;> simp [h] at this
  rcases step.peer_or_sends with peer | ⟨m, rfl, rfl⟩ | ⟨messages, planned, semantic, rfl, flight⟩
  · exact absurd mem (notPeer obs peer)
  · cases step with
    | send _ _ _ _ running _ _ _ checked senderOk encodable chunks _ _ _ _ emit =>
      rw [committed_events, List.mem_singleton] at mem
      subst mem
      refine ⟨emit.failed.trans (by rw [commit_failed, chunks.sameView.failed, running]), rfl, c,
        checked, senderOk, encodable⟩
    | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      exact absurd mem (notPeer _ abort.fromPeer)
  · cases step with
    | sendFlight _ _ _ _ _ _ running _ _ flight' _ _ _ _ _ emit =>
      obtain ⟨isMsg, c', checked, senderOk, encodable⟩ := flight.checked mem
      refine ⟨emit.failed.trans ?_, isMsg, c', checked, senderOk, encodable⟩
      simp only [sentFlight]
      rw [flight'.notFailed, running]
    | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      exact absurd mem (notPeer _ abort.fromPeer)

/-- A message at index `i` of a run's log that is this endpoint's own was
logged by an earlier step `m`, whose state after it is running, and its
checks and sender checks held when it was committed. -/
theorem LabeledRun.ownEvent {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    {n i : Nat} {e : Tls.HandshakeEvent} (at_ : (hist (r.trace n))[i]? = some e)
    (own : e.fromServer = fromServerOf cfg) :
    ∃ m, m < n ∧ (r.states (m + 1)).failed = false ∧ (hist (r.trace (m + 1)))[i]? = some e ∧
      hist (r.trace (m + 1)) <+: hist (r.trace n) ∧
      ∃ c', Good (handshakeChecks w k cfg c' cfg.side e.body) ∧
        SenderChecks w k cfg c'.nowMs c' cfg.side e.body ∧ w.encodable e.body := by
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  have mem : e ∈ obsEvents (r.labels m) := List.mem_of_getElem? atM
  obtain ⟨running, _, c', checked, senderOk, encodable⟩ := (r.labeled m).localChecked mem own
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  refine ⟨m, lt, running, ?_, by rw [succ]; exact pre, c', checked, senderOk, encodable⟩
  rw [succ, List.getElem?_append_right le]
  exact atM

/-! ## KeyUpdate -/

/-- Spec done check 2, the KeyUpdate case of `Tls.SentHandshakeEventOk`
(RFC 8446 section 4.6.3): every KeyUpdate this endpoint logged carries
update_not_requested or update_requested. -/
theorem LabeledRun.keyUpdateEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) {n i : Nat} {q : UInt8}
    (at_ : (hist (r.trace n))[i]? = some ⟨fromServerOf cfg, .keyUpdate q⟩) :
    q = Tls.KeyUpdateRequest.updateNotRequested ∨ q = Tls.KeyUpdateRequest.updateRequested := by
  obtain ⟨_, _, _, _, _, c', checked, _, _⟩ := r.ownEvent at_ rfl
  have checked' : Good (handshakeChecks w k cfg c' cfg.side (.keyUpdate q)) := checked
  have h : q = 0 ∨ q = 1 :=
    checked_of checked' (p := q = 0 ∨ q = 1) (a := 47) (by simp [messageChecks])
  simpa [Tls.KeyUpdateRequest.updateNotRequested, Tls.KeyUpdateRequest.updateRequested] using h

#print axioms LabeledRun.keyUpdateEventOk

/-! ## NewSessionTicket -/

/-- RFC 8446 sections 4.2 and 4.6.1: an extension with a valid
NewSessionTicket body is early_data, in scope and allowed there. -/
theorem extBodyValid_nst {t : UInt16} {d : Bytes} (h : Tls.ExtBodyValid .nst t d) :
    Tls.InScope t ∧ Tls.AllowedIn .nst t := by
  have types : t = 42 := by
    unfold Tls.ExtBodyValid at h
    simp only [reduceCtorEq, false_and, and_false, false_or, or_false, true_and, or_self] at h
    simp only [Tls.ExtType.earlyData] at h
    exact h.1
  subst types
  exact ⟨by unfold Tls.InScope; decide, by unfold Tls.AllowedIn; decide⟩

/-- The protocol reads earlier nonces with the same filter. -/
theorem ticketNoncesOf_eq (history : List Tls.HandshakeEvent) :
    ticketNoncesOf history = history.filterMap fun prior => match prior.fromServer, prior.body with
      | true, .newSessionTicket t => some t.ticketNonce
      | _, _ => none := rfl

/-- In a list whose server nonces do not repeat, a ticket's nonce is not
among those of the tickets before it. -/
theorem nonce_fresh {history : List Tls.HandshakeEvent} {i : Nat} {t : NewSessionTicket}
    (nd : (ticketNoncesOf history).Nodup) (at_ : history[i]? = some ⟨true, .newSessionTicket t⟩) :
    t.ticketNonce ∉ ticketNoncesOf (history.take i) := by
  have split : history = history.take i ++ ⟨true, .newSessionTicket t⟩ :: history.drop (i + 1) := by
    obtain ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp at_
    conv => lhs; rw [← List.take_append_drop i history]
    rw [List.drop_eq_getElem_cons lt, get]
  rw [split] at nd
  unfold ticketNoncesOf at nd ⊢
  rw [List.filterMap_append, List.filterMap_cons] at nd
  simp only at nd
  intro mem
  exact (List.nodup_append.mp nd).2.2 _ mem _ List.mem_cons_self rfl

/-- Spec done check 2, the NewSessionTicket case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.2 and 4.6.1): every
NewSessionTicket a server logged meets `Tls.NewSessionTicketOk` against
the nonces of the tickets logged before it. -/
theorem LabeledRun.newSessionTicketEventOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) (server : cfg.side = .server)
    {n i : Nat} {t : NewSessionTicket}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .newSessionTicket t⟩) :
    Tls.NewSessionTicketOk (ticketNoncesOf ((hist (r.trace n)).take i)) t := by
  have own : (⟨true, .newSessionTicket t⟩ : Tls.HandshakeEvent).fromServer = fromServerOf cfg := by
    simp [fromServerOf, server]
  obtain ⟨m, _, running, atM, pre, c', checked, senderOk, encodable⟩ := r.ownEvent at_ own
  have run := (r.agree pskLimits (m + 1)).running running
  obtain ⟨eq, nd⟩ := run.serverNonces server
  rw [← eq] at nd
  have fresh := nonce_fresh nd atM
  have lenLt : i < (hist (r.trace (m + 1))).length := (List.getElem?_eq_some_iff.mp atM).1
  have takeEq : (hist (r.trace n)).take i = (hist (r.trace (m + 1))).take i := by
    obtain ⟨rest, hrest⟩ := pre
    rw [← hrest, List.take_append_of_le_length (Nat.le_of_lt lenLt)]
  obtain ⟨lifetime, _, _, _, _, bodies⟩ := senderOk
  have nodup : (extTypes t.extensions).Nodup := checked_of checked (a := 47)
    (by simp [messageChecks, extChecks])
  refine ⟨by simpa [Tls.Body.syn] using encodable.1, nodup, lifetime, by rw [takeEq]; exact fresh,
    fun e he => Or.inl ⟨(extBodyValid_nst (bodies e he)).2, fun _ => bodies e he⟩⟩

#print axioms LabeledRun.newSessionTicketEventOk

end TlsEngine
