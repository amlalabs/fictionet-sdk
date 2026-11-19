import TlsSecondHello

/-! # The second ClientHello of a run meets `Tls.SecondClientHelloOk`

Spec done check 2, the second-ClientHello case of `Tls.SentHandshakeEventOk`
(RFC 8446 sections 4.1.2 and 4.1.4). `SentHello.secondClientHelloOk`
(TlsSecondHello) has hypotheses about the state: its saved first hello and
retry, what the retry's checks established, and the first hello's own
checks and time. `LabeledRun.secondClientHelloOk` reads them all off a run:

- the saved retry is the history's HelloRetryRequest (`Running.retry_eq`);
- the first hello was sent by an earlier step, found by searching back
  through the handshake log (`LabeledRun.firstHelloStep`), since only a
  local ClientHello send puts a client's hello in the log
  (`StepL.helloSent`);
- the clock never runs backwards (`Run.nowMs_mono`), so the first hello's
  time is at most the second's.
-/

namespace TlsEngine

/-! ## The clock never runs backwards -/

/-- The clock reads at least `t`. -/
def Later (t : Nat) (c : State) : Prop := t ≤ c.nowMs

theorem Later.erase {t : Nat} {c : State} (h : Later t c) : Later t (erase c) := h

theorem Later.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} {t : Nat} (abort : Abort w k cfg c a d effects) (h : Later t c) :
    Later t d := by
  rw [abort.erased]
  exact h

theorem Later.same {t : Nat} {c d : State} (same : SameButWrite c d) (h : Later t c) :
    Later t d := by
  rw [same]
  exact h

theorem applyMessage_later (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) {t : Nat} (h : Later t c) : Later t (applyMessage w k cfg c s m) := by
  cases m <;>
    simp only [applyMessage, installHandshake, startResponse, installEarly, installApplication,
      setTraffic] <;>
    (repeat' split) <;> exact h

theorem Later.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {phase : Phase} {t : Nat} (h : Later t c) :
    Later t (commitMessage w k cfg c s m phase) :=
  (commitMessage_proj (Later t) (fun _ _ => rfl) (fun _ _ _ => rfl)
    w k cfg c s m phase).mpr (applyMessage_later w k cfg c s m h)

theorem Later.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work t : Nat} (h : Later t c)
    (consumed : Consume w k cfg c bytes d effects work) : Later t d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih h.commit
  | malformed _ _ _ _ _ _ _ _ abort => exact Later.abort abort h
  | unknown _ _ _ _ _ _ _ _ abort => exact Later.abort abort h
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact Later.abort abort h
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact Later.abort abort h
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact Later.abort abort h

theorem Later.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect} {t : Nat}
    (h : Later t c) (delivered : Deliver w k cfg c kind bytes d effects) : Later t d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact h.erase
  case rejected => exact Later.abort (by assumption) h
  case canceledRejected => exact Later.abort (by assumption) h
  all_goals exact h

theorem Later.bumpRead {cfg : Config} {c : State} {t : Nat} (h : Later t c) :
    Later t (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

theorem Later.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} {t : Nat} (h : Later t c)
    (received : ReceiveRecord w k cfg c r d effects) : Later t d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact Later.deliver (Later.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h)
      delivered
  case badHeader => exact Later.abort (by assumption) h
  case badMac => exact Later.abort (by assumption) h
  case badInner => exact Later.abort (by assumption) h
  case skipExceeded => exact Later.abort (by assumption) h
  case exhausted => exact Later.abort (by assumption) h
  all_goals exact h

theorem Later.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {t : Nat} (h : Later t c)
    (flight : LocalFlight w k cfg c messages d effects) : Later t d := by
  induction flight with
  | last => exact h.commit
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih h.commit

/-- No engine step moves the clock back. -/
theorem Later.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} {t : Nat} (h : Later t c)
    (step : Step w k cfg c input d effects) : Later t d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact Later.abort (by assumption) h
  case send =>
    rename_i chunks _ _ emit
    exact emit.preserve _ (fun _ _ h => h) (h.same chunks.same).commit
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight flight).same same)
  case abortNegotiation => exact Later.abort (by assumption) h
  case invalidSelectedBinder => exact Later.abort (by assumption) h
  case invalidSelectedBinderFlight => exact Later.abort (by assumption) h
  case application =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    exact h.same record.same
  case earlyApplication =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case close =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case cancelClose =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case cancel =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := h.same record.same
    exact after
  case truncatedEnd => exact h.erase
  case transportFailure => exact h.erase
  case internalFailure => exact Later.abort (by assumption) h
  case tick => exact Nat.le_add_right_of_le h
  all_goals exact h

/-- Along a run the clock never decreases. -/
theorem Run.nowMs_mono {w : Codec} {k : Crypto} {cfg : Config} (r : Run w k cfg) {m n : Nat}
    (le : m ≤ n) : (r.states m).nowMs ≤ (r.states n).nowMs := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Later.step ih (r.step _)

#print axioms Run.nowMs_mono

/-! ## Which steps put a client's ClientHello in the log -/

theorem handshake_mem_obsEvents {e : Tls.HandshakeEvent} {obs : List Obs}
    (mem : Obs.handshake e ∈ obs) : e ∈ obsEvents obs :=
  List.mem_filterMap.mpr ⟨_, mem, rfl⟩

/-- A step's log events come from the peer, or the step is a local send. -/
theorem StepL.peer_or_sends {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) :
    (∀ o ∈ obs, o.FromPeer cfg) ∨
    (∃ m, input = .send m ∧ obs = committedObs w cfg c cfg.side m) ∨
    (∃ messages planned semantic, input = .sendFlight messages ∧
      LocalFlightL w k cfg c messages planned semantic obs) := by
  cases step with
  | receive _ _ _ _ _ _ _ _ _ received => exact Or.inl received.fromPeer
  | malformedRecord _ _ _ _ _ _ _ _ _ abort => exact Or.inl abort.fromPeer
  | send sent m => exact Or.inr (Or.inl ⟨m, rfl, rfl⟩)
  | sendFlight planned sent messages _ _ _ _ _ _ flight _ =>
    exact Or.inr (Or.inr ⟨messages, planned, _, rfl, flight⟩)
  | abortNegotiation _ _ _ _ _ _ abort => exact Or.inl abort.fromPeer
  | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact Or.inl abort.fromPeer
  | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort => exact Or.inl abort.fromPeer
  | internalFailure _ _ _ _ abort => exact Or.inl abort.fromPeer
  | tick =>
    refine Or.inl fun o mem => ?_
    unfold tickObs at mem
    simp only [List.mem_map] at mem
    obtain ⟨_, _, rfl⟩ := mem
    trivial
  | transportFailure =>
    refine Or.inl fun o mem => ?_
    split at mem <;> simp at mem
    rcases mem with rfl | rfl <;> trivial
  | _ => exact Or.inl (by simp_all [Obs.FromPeer])

/-- At a client, a step's log events are server messages, or the step is a
local send. -/
theorem StepL.serverSide_or_sends {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) (client : cfg.side = .client) :
    (∀ o ∈ obs, o.ServerSide) ∨
    (∃ m, input = .send m ∧ obs = committedObs w cfg c cfg.side m) ∨
    (∃ messages planned semantic, input = .sendFlight messages ∧
      LocalFlightL w k cfg c messages planned semantic obs) :=
  step.peer_or_sends.imp_left fun peer o mem => (peer o mem).serverSide client

theorem LocalFlightL.helloMem {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} {obs : List Obs}
    (flight : LocalFlightL w k cfg c messages d effects obs) (client : cfg.side = .client)
    {ch : ClientHello} (mem : Obs.handshake ⟨false, .clientHello ch⟩ ∈ obs) :
    .clientHello ch ∈ messages := by
  induction flight with
  | last c m phase =>
    have e := handshake_mem_obsEvents mem
    rw [committed_events, client, messageEvent_client, List.mem_singleton] at e
    cases e
    exact List.mem_singleton_self _
  | more c d m rest phase effects obs _ _ _ _ _ _ ih =>
    rcases List.mem_append.mp mem with here | later
    · have e := handshake_mem_obsEvents here
      rw [committed_events, client, messageEvent_client, List.mem_singleton] at e
      cases e
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

/-- RFC 8446 section 4.1.2: at a client, only a local ClientHello send puts
the client's ClientHello in the handshake log. -/
theorem StepL.helloSent {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) (client : cfg.side = .client)
    {ch : ClientHello} (mem : Obs.handshake ⟨false, .clientHello ch⟩ ∈ obs) :
    SendsHello input ch := by
  rcases step.serverSide_or_sends client with side | ⟨m, rfl, rfl⟩ |
    ⟨messages, planned, semantic, rfl, flight⟩
  · have := side _ mem
    simp [Obs.ServerSide] at this
  · have e := handshake_mem_obsEvents mem
    rw [committed_events, client, messageEvent_client, List.mem_singleton] at e
    cases e
    exact Or.inl rfl
  · exact Or.inr (by rw [flight.flight.helloOnly client (flight.helloMem client mem)])

#print axioms StepL.helloSent

/-! ## The step that sent the first ClientHello -/

theorem headHello_pushAll_or (s : List Bytes) (tr : List Tls.RuntimeStep) (obs : List Obs) :
    Tls.headHello (pushAll s tr obs) =
      (Tls.headHello tr).or (Tls.historyClientHellos (obsEvents obs)).head? := by
  unfold Tls.headHello
  rw [show Tls.runtimeHistory (pushAll s tr obs) = hist tr ++ obsEvents obs from hist_pushAll s tr obs]
  unfold Tls.historyClientHellos
  rw [List.filterMap_append, List.head?_append]

theorem hello_of_head {obs : List Obs} {ch : ClientHello}
    (head : (Tls.historyClientHellos (obsEvents obs)).head? = some ch) :
    Obs.handshake ⟨false, .clientHello ch⟩ ∈ obs := by
  have mem := List.mem_of_head? head
  unfold Tls.historyClientHellos at mem
  obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp mem
  obtain ⟨fs, body⟩ := e
  cases fs <;> cases body <;> simp at ex
  subst ex
  unfold obsEvents at he
  obtain ⟨o, ho, oe⟩ := List.mem_filterMap.mp he
  cases o <;> simp at oe
  subst oe
  exact ho

theorem LabeledRun.trace_succ {w : Codec} {k : Crypto} {cfg : Config} (r : LabeledRun w k cfg)
    (n : Nat) : r.trace (n + 1) = pushAll (secretsOf (r.states (n + 1))) (r.trace n) (r.labels n) :=
  rfl

/-- RFC 8446 section 4.1.2: a client run whose log holds a first ClientHello
`ch` sent it at an earlier step, whose log held no ClientHello yet. -/
theorem LabeledRun.firstHelloStep {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (client : cfg.side = .client) :
    ∀ {n : Nat} {ch : ClientHello}, Tls.headHello (r.trace n) = some ch →
      ∃ m, m < n ∧ SendsHello (r.inputs m) ch ∧ Tls.headHello (r.trace m) = none
  | 0, ch, head => by
    simp [LabeledRun.trace, Tls.headHello, Tls.runtimeHistory, Tls.historyClientHellos] at head
  | n + 1, ch, head => by
    rw [r.trace_succ, headHello_pushAll_or] at head
    cases h : Tls.headHello (r.trace n) with
    | some x =>
      rw [h, Option.some_or, Option.some.injEq] at head
      subst head
      obtain ⟨m, lt, sends, none_⟩ := r.firstHelloStep client h
      exact ⟨m, Nat.lt_succ_of_lt lt, sends, none_⟩
    | none =>
      rw [h, Option.none_or] at head
      exact ⟨n, Nat.lt_succ_self n, (r.labeled n).helloSent client (hello_of_head head), h⟩

/-! ## The saved retry is the history's -/

/-- RFC 8446 section 4.1.4: a running engine's saved HelloRetryRequest is
the one in its history. -/
theorem Running.retry_eq {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {tr : List Tls.RuntimeStep} (run : Running w k cfg c tr)
    (retryRandom : w.retryRandom = Tls.helloRetryRequestRandom) :
    c.retry = Tls.historyRetry (hist tr) := by
  cases h : c.retry with
  | some hrr =>
    obtain ⟨found, _⟩ := run.retryOk hrr h
    unfold Tls.historyRetry
    rw [← retryRandom]
    exact found.symm
  | none =>
    unfold Tls.historyRetry
    symm
    rw [List.find?_eq_none]
    intro x mem
    have inHist : (⟨true, .serverHello x⟩ : Tls.HandshakeEvent) ∈ hist tr := by
      unfold Tls.historyServerHellos at mem
      obtain ⟨e, he, ex⟩ := List.mem_filterMap.mp mem
      obtain ⟨fs, body⟩ := e
      cases fs <;> cases body <;> simp at ex
      subst ex; exact he
    have := run.noRetry h x inHist
    rw [retryRandom] at this
    simpa using this

/-! ## The second ClientHello of a run -/

/-- Spec done check 2, the second-ClientHello case of
`Tls.SentHandshakeEventOk` (RFC 8446 sections 4.1.2, 4.1.4, 4.2.2, 4.2.8,
4.2.10, 4.2.11 and 9.2): when step `n` of a run sends a ClientHello (alone
or as a flight) and the history before it holds the HelloRetryRequest
`hrr`, the first ClientHello `ch1` of the history was sent by an earlier
step `m`, and the hello meets `Tls.SecondClientHelloOk` for the client
policy at the time of step `m`, with each kept ticket's age taken at the
time of step `n`. Nothing about the state is assumed. -/
theorem LabeledRun.secondClientHelloOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n : Nat} {ch : ClientHello}
    {hrr : ServerHello} (input : SendsHello (r.inputs n) ch)
    (retried : Tls.historyRetry (hist (r.trace n)) = some hrr) :
    ∃ m ch1, m < n ∧ SendsHello (r.inputs m) ch1 ∧ Tls.headHello (r.trace m) = none ∧
      (Tls.historyClientHellos (hist (r.trace n))).head? = some ch1 ∧
      Tls.SecondClientHelloOk
        (senderPolicy w k cfg r.supported.records (r.states m).nowMs (some ch1))
        (retryAges w cfg (r.states m).nowMs (r.states n).nowMs ch1) ch1 hrr ch := by
  obtain ⟨running, ⟨_, order⟩, checked, sent, encodable⟩ := (r.step n).helloChecked input
  have client := (nextPhase_clientHello order).1
  have run := (r.agree pskLimits n).running running
  have retry : (r.states n).retry = some hrr :=
    (run.retry_eq r.supported.retryRandom).trans retried
  obtain ⟨_, ch1, first, facts⟩ := run.retryOk hrr retry
  have head : Tls.headHello (r.trace n) = some ch1 := run.firstHello.symm.trans first
  obtain ⟨m, lt, sendsM, noneM⟩ := r.firstHelloStep client head
  obtain ⟨runningM, _, checkedM, sentM, encodableM⟩ := (r.step m).helloChecked sendsM
  have runM := (r.agree pskLimits m).running runningM
  have firstM : (r.states m).firstHello = none := runM.firstHello.trans noneM
  have retryM : (r.states m).retry = none := by
    cases h : (r.states m).retry with
    | none => rfl
    | some x =>
      obtain ⟨_, y, fy, _⟩ := runM.retryOk x h
      rw [firstM] at fy
      cases fy
  have ok1 := SentHello.clientHelloOk r.supported (r.sharesGenerated m) firstM retryM
    checkedM sentM encodableM
  exact ⟨m, ch1, lt, sendsM, noneM, head, SentHello.secondClientHelloOk r.supported
    (r.sharesGenerated n) first retry facts (run.firstOffer ch1 first client) ok1
    (r.toRun.nowMs_mono (Nat.le_of_lt lt)) checked sent encodable⟩

#print axioms LabeledRun.secondClientHelloOk

end TlsEngine
