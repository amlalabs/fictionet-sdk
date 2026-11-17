import DhcpEngineSpec

namespace DhcpEngineSpec.ClientSemantic

/-- RFC 2131 section 3.1 step 3: a selecting request copies the seconds
field of the original discovery, including after a same-transaction retry. -/
theorem retry_preserves_discovery_seconds (c : ClientConfig) (r : Entropy)
    (s : ClientState) (phase : s.phase = .selecting)
    (policy : c.retransmissionIdentifiers = .reuse) :
    (retryClient c r s).discoverSecs = s.discoverSecs := by
  simp [retryClient, phase, policy, scheduleRetry, emitClient]

/-- The old retry rule replaced the original discovery seconds with
elapsed time even when the transaction identifier was reused. -/
def formerRetryDiscovery (s : ClientState) : ClientState :=
  { s with discoverSecs := elapsedSeconds s, discoverDestination := 0xffffffff }

theorem former_selection_seconds (c : ClientConfig) (offer : Message) :
    (clientMessage c (formerRetryDiscovery
      ({ now := 4000, startedAt := 0, discoverSecs := 0 } : ClientState))
      (.select offer)).secs = 4 := by
  simp [clientMessage, formerRetryDiscovery, elapsedSeconds]

/-- No conforming selecting request can use the old retry value when
the original discovery carried zero seconds. The predicate is the
protocol's own Table 5 and section 3.1 send contract. -/
theorem former_selection_rejected (htype : UInt8) (hw : Dhcp.Bytes)
    (offer m : Dhcp.Message) (dst : Dhcp.IPv4) (retry : Bool)
    (seconds : m.secs = 4) :
    ¬ Dhcp.ClientSendMust htype hw (.requestSelecting offer 0 dst retry) m := by
  intro ok
  have original := ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [seconds] at original
  contradiction

#print axioms retry_preserves_discovery_seconds
#print axioms former_selection_seconds
#print axioms former_selection_rejected

/-- RFC 2131 Table 5 permits zero when the process duration cannot be
represented in the sixteen-bit seconds field. -/
theorem overflow_seconds_zero (s : ClientState)
    (overflow : 65535 < (s.now - s.startedAt) / 1000) :
    elapsedSeconds s = 0 := by
  simp [elapsedSeconds, Nat.not_le_of_lt overflow]

/-- Saturation invented an elapsed value different from the true
duration. Keep its first overflow case as a concrete counterexample. -/
def formerElapsedSeconds (s : ClientState) : UInt16 :=
  UInt16.ofNat (min ((s.now - s.startedAt) / 1000) 65535)

theorem former_overflow_seconds :
    formerElapsedSeconds { now := 65536000 } = 65535 ∧
    elapsedSeconds { now := 65536000 } = 0 := by
  decide

theorem former_overflow_rejected (htype : UInt8) (hw : Dhcp.Bytes)
    (known : Option Dhcp.IPv4) (s t : Dhcp.ClientState) (e : Dhcp.ClientEvent)
    (addr server : Dhcp.IPv4) (m : Dhcp.Message) (b : Dhcp.Bytes) (d : Dhcp.Dest)
    (clock : t.processStartedAt = 0) (time : e.time = 65536000)
    (seconds : m.secs = 65535) :
    ¬ Dhcp.ClientStepOk htype hw known s e t
      [(.requestRenewing addr server, m, b, d)] := by
  intro ok
  have elapsed := (ok.2.2.2 (.requestRenewing addr server, m, b, d)
    (List.mem_singleton_self _)).2.2.2.2.2.2
  simp only [clock, time, seconds, Nat.sub_zero] at elapsed
  change (65535 : UInt16) = 0 ∨ 65535 = 65536 at elapsed
  rcases elapsed with h | h <;> contradiction

#print axioms overflow_seconds_zero
#print axioms former_overflow_seconds
#print axioms former_overflow_rejected

private theorem means_session_fields {w : Dhcp.Message} {m : Message}
    (meaning : Interface.Means w m) :
    w.opts 61 = m.clientId ∧ w.opts 55 = m.prl ∧ w.msgType = some m.msgType := by
  rcases meaning with ⟨parameters, parsed, _⟩
  cases kind : w.msgType with
  | none => simp [Interface.ofWire, kind] at parsed
  | some t =>
    have identity := congrArg (Option.map Message.clientId) parsed
    have requested := congrArg (Option.map Message.prl) parsed
    have messageType := congrArg (Option.map Message.msgType) parsed
    simp only [Interface.ofWire, kind, Option.map_some, Option.some.injEq] at identity requested messageType
    exact ⟨identity, requested, by rw [messageType]⟩

private theorem clientMessage_clientId (c : ClientConfig) (s : ClientState) (kind : ClientSend) :
    (clientMessage c s kind).clientId = c.clientId := by
  cases kind <;> rfl

/-- The whole session rule for chronological emissions. The history
premise says that after emitting discovery the client records that fact
in every later emission state, as `emitClient` does. No wire option or
per-message protocol obligation is assumed in place of this history. -/
theorem session_of_client_emissions (c : ClientConfig)
    (emissions : List (ClientState × ClientSend × Dhcp.Message))
    (meaning : ∀ e ∈ emissions, Interface.Means e.2.2 (clientMessage c e.1 e.2.1))
    (history : ∀ i j, i < j → ∀ (hi : i < emissions.length) (hj : j < emissions.length),
      emissions[i].2.1 = .discover → emissions[j].1.discoverSent = true) :
    Dhcp.ClientSessionMust (emissions.map (·.2.2)) := by
  intro i j before hi hj
  have hi' : i < emissions.length := by simpa using hi
  have hj' : j < emissions.length := by simpa using hj
  have a := means_session_fields (meaning emissions[i] (List.getElem_mem hi'))
  have b := means_session_fields (meaning emissions[j] (List.getElem_mem hj'))
  simp only [List.getElem_map]
  constructor
  · intro id old
    rw [a.1] at old
    rw [b.1]
    simpa only [clientMessage_clientId] using old
  · intro discovered requested old later
    have discoverKind : emissions[i].2.1 = .discover := by
      rw [a.2.2] at discovered
      cases kind : emissions[i].2.1 <;>
        simp_all [clientMessage]
    have recorded := history i j before hi' hj' discoverKind
    rw [a.2.1] at old
    rw [b.2.1]
    rw [discoverKind] at old
    have oldList : c.prl = some requested := by simpa [clientMessage] using old
    rw [b.2.2] at later
    cases kind : emissions[j].2.1 <;>
      simp_all [clientMessage]

#print axioms session_of_client_emissions

private theorem timer_discovery_monotone {c : ClientConfig} {r : Entropy}
    {s t : ClientState} (step : ClientTimer c r s t) (sent : s.discoverSent = true) :
    t.discoverSent = true := by
  cases step <;> first
    | exact sent
    | (repeat' first
        | split
        | simp only [beginRenewal, chooseOffer, startClient, retryClient,
            giveUpClient, restartClient, newTransaction,
            emitClient, scheduleRetry, scheduleRenewal]
       all_goals simp_all)

private theorem pump_discovery_monotone {c : ClientConfig} {r : Entropy}
    {s t : ClientState} (step : ClientPump c r s t) :
    s.discoverSent = true → t.discoverSent = true := by
  induction step with
  | done => exact id
  | full => exact id
  | step timer _ ih => intro sent; exact ih (timer_discovery_monotone timer sent)

private theorem advance_discovery_monotone {c : ClientConfig} {r : Entropy}
    {s t : ClientState} {ms : Nat} (step : ClientAdvance c r ms s t)
    (sent : s.discoverSent = true) : t.discoverSent = true := by
  cases step with
  | current pump => exact pump_discovery_monotone pump sent

private theorem input_discovery_monotone {c : ClientConfig} {r : Entropy}
    {s t : ClientState} {m : Message} (step : ClientInputStep c r s m t)
    (sent : s.discoverSent = true) : t.discoverSent = true := by
  cases step <;> first
    | exact sent
    | (repeat' first
        | split
        | simp only [acceptAck, expireClient, restartClient]
       all_goals exact sent)

private theorem boot_discovery (r : Entropy) (s : ClientState) (saved : Option Lease) :
    (bootClient r s saved).discoverSent = s.discoverSent := by
  cases saved with
  | none => rfl
  | some old =>
    dsimp only [bootClient]
    split <;> rfl

private theorem operation_discovery_monotone {c : ClientConfig} {r : Entropy}
    {s t : ClientState} {a : ClientAction} {o : ClientObservation}
    (step : ClientOperation c r s a o t) (sent : s.discoverSent = true) :
    t.discoverSent = true := by
  cases step with
  | tick advance => exact advance_discovery_monotone advance sent
  | receive pump _ input =>
    exact input_discovery_monotone input (pump_discovery_monotone pump sent)
  | fullReceive pump _ => exact pump_discovery_monotone pump sent
  | clear pump _ _ _ =>
    simpa only [bindClient] using pump_discovery_monotone pump sent
  | conflict pump _ _ _ =>
    simpa [declineClient, restartClient, emitClient] using pump_discovery_monotone pump sent
  | fullProbe pump _ _ _ => exact pump_discovery_monotone pump sent
  | staleProbe pump _ => exact pump_discovery_monotone pump sent
  | boot pump _ _ =>
    simpa only [boot_discovery] using pump_discovery_monotone pump sent
  | changed pump _ =>
    simpa only [boot_discovery] using pump_discovery_monotone pump sent
  | inform pump _ _ _ =>
    simpa [startInform, newTransaction, scheduleRetry, emitClient] using
      pump_discovery_monotone pump sent
  | early pump _ _ _ =>
    simpa [beginRenewal, newTransaction, scheduleRenewal, emitClient] using
      pump_discovery_monotone pump sent
  | release pump _ _ =>
    simpa [releaseClient, emitClient] using pump_discovery_monotone pump sent
  | busy pump _ => exact pump_discovery_monotone pump sent
  | drainEmpty => exact sent
  | drain => exact sent

/-- Actual engine transitions never forget that discovery occurred.
This discharges the history preservation part of the session invariant
for timers, incoming messages, commands, probes and output drains. -/
theorem transition_discovery_monotone {c : ClientConfig} {r : Entropy}
    {s t : ClientState} {a : ClientAction} {o : ClientObservation}
    (step : ClientTransition c r s a o t) (sent : s.discoverSent = true) :
    t.discoverSent = true := by
  cases step with
  | step operation pump =>
    exact pump_discovery_monotone pump (operation_discovery_monotone operation sent)

#print axioms transition_discovery_monotone

end DhcpEngineSpec.ClientSemantic
