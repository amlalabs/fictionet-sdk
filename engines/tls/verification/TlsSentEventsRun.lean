import TlsEventIndex
import TlsClientCertificateEvent

/-! # Every message a run sends meets `Tls.SentHandshakeEventOk`

Spec done check 2, the last conjunct of `Tls.ConnectionRunOk`, by log
index: every own message at index `i` of a run's log meets
`Tls.SentHandshakeEventOk` for the history before it, under the run's one
client policy (`LabeledRun.clientPolicy`), one server policy per answer
(`LabeledRun.serverFor`) and the ticket ages of its second hello
(`LabeledRun.ages`). The environment agrees with the engine
(`EngineEnvironment`), its signing and certificate services agree with the
engine's (`SigningEnvironment`, `CertificateEnvironment`), and its key
schedule is this run's (`KeysAgree`).

The first conjunct is `LabeledRun.eachEvent`. The protocol's message order
fixes each body's sender, which closes the bodies the endpoint never sends
(a client's ServerHello, a server's post-handshake Finished); each other body
is one of the event theorems.
-/

namespace TlsEngine

/-! ## The run's key schedule -/

/-- `env.keys` is the key schedule of this run (RFC 8446 section 7.1), at
each own and each received Finished the log holds before step `n`: the
handshake traffic secret of a main Finished, and the client application
traffic secret of a post-handshake Finished, are those the engine held
before the step that sent or received it. -/
structure KeysAgree (w : Codec) (k : Crypto) (cfg : Config) (env : Tls.HandshakeEnvironment)
    (r : LabeledRun w k cfg) (n : Nat) : Prop where
  handshake : ∀ m i v, m < n → (hist (r.trace m)).length ≤ i →
    i < (hist (r.trace (m + 1))).length →
    (hist (r.trace n))[i]? = some ⟨fromServerOf cfg, .finished v⟩ →
    ¬ Tls.MainComplete ((hist (r.trace n)).take i) →
    baseHandshakeKey env.keys cfg.side = handshakeSecretOf (r.states m) cfg.side
  application : ∀ m i v, m < n → (hist (r.trace m)).length ≤ i →
    i < (hist (r.trace (m + 1))).length →
    (hist (r.trace n))[i]? = some ⟨fromServerOf cfg, .finished v⟩ →
    Tls.MainComplete ((hist (r.trace n)).take i) →
    env.keys.clientApplication (Tls.historyKeyUpdates false ((hist (r.trace n)).take i)) =
      (r.states m).clientApplicationSecret
  peerHandshake : ∀ m i v, m < n → (hist (r.trace m)).length ≤ i →
    i < (hist (r.trace (m + 1))).length →
    (hist (r.trace n))[i]? = some ⟨!fromServerOf cfg, .finished v⟩ →
    ¬ Tls.MainComplete ((hist (r.trace n)).take i) →
    baseHandshakeKey env.keys cfg.side.peer = handshakeSecretOf (r.states m) cfg.side.peer
  peerApplication : ∀ m i v, m < n → (hist (r.trace m)).length ≤ i →
    i < (hist (r.trace (m + 1))).length →
    (hist (r.trace n))[i]? = some ⟨!fromServerOf cfg, .finished v⟩ →
    Tls.MainComplete ((hist (r.trace n)).take i) →
    env.keys.clientApplication (Tls.historyKeyUpdates false ((hist (r.trace n)).take i)) =
      (r.states m).clientApplicationSecret

/-! ## Every own message -/

theorem client_of_own {cfg : Config} (own : false = fromServerOf cfg) : cfg.side = .client := by
  unfold fromServerOf at own
  cases h : cfg.side
  · rfl
  · rw [h] at own; cases own

theorem server_of_own {cfg : Config} (own : true = fromServerOf cfg) : cfg.side = .server := by
  unfold fromServerOf at own
  cases h : cfg.side
  · rw [h] at own; cases own
  · rfl

/-- Spec done check 2, `Tls.SentHandshakeEventOk` for every own message
(RFC 8446 sections 4 to 4.6): the message at index `i` of the log before
step `n`, sent by this endpoint, is a permitted next message after the
history before it and meets its sender rules, under the run's client
policy, server policy per answer and ticket ages, in every handshake
environment that agrees with the engine, whose signing and certificate
services are the engine's, and whose key schedule is this run's. -/
theorem LabeledRun.sentEventsOk {w : Codec} {k : Crypto} {cfg : Config}
    (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg) {n i : Nat} {e : Tls.HandshakeEvent}
    (env : Tls.HandshakeEnvironment) (agrees : EngineEnvironment w k cfg env)
    (signing : SigningEnvironment k cfg env) (certs : CertificateEnvironment k cfg env)
    (keys : KeysAgree w k cfg env r n)
    (at_ : (hist (r.trace n))[i]? = some e) (own : e.fromServer = fromServerOf cfg) :
    Tls.SentHandshakeEventOk env r.clientPolicy r.serverFor r.ages
      ((hist (r.trace n)).take i) e := by
  obtain ⟨before, after, replay, next⟩ := r.eachEvent n i e at_
  refine ⟨⟨before, after, replay, next⟩, ?_⟩
  obtain ⟨fs, body⟩ := e
  simp only at own
  cases fs with
  | false =>
    have client := client_of_own own
    cases body with
    | clientHello ch => exact r.clientHelloEventOk pskLimits client at_ env agrees
    | serverHello sh => cases next
    | encryptedExtensions ee => cases next
    | certificateRequest cr => cases next
    | certificate c =>
      obtain ⟨_, _, _, _, h⟩ := r.clientCertificateEventOk client at_
      exact h env signing certs
    | certificateVerify cv =>
      obtain ⟨_, _, _, _, h⟩ := r.clientVerifyEventOk client at_
      exact h env agrees signing
    | finished v =>
      by_cases main : Tls.MainComplete ((hist (r.trace n)).take i)
      · obtain ⟨m, lt, le, lt', h⟩ := r.postFinishedEventOk client at_ main
        exact h env agrees (keys.application m i v lt le lt' (own ▸ at_) main)
      · rw [own] at at_
        obtain ⟨m, lt, le, lt', h⟩ := r.finishedEventOk at_ main
        have done := h env agrees (keys.handshake m i v lt le lt' at_ main)
        rw [← own] at done
        exact done
    | newSessionTicket t => cases next
    | keyUpdate q =>
      rw [own] at at_
      exact r.keyUpdateEventOk at_
    | endOfEarlyData => trivial
  | true =>
    have server := server_of_own own
    cases body with
    | clientHello ch => cases next
    | serverHello sh =>
      obtain ⟨ch, last, bound, reply⟩ := r.serverHelloEventAt pskLimits server at_
      exact ⟨ch, last, bound env agrees, reply⟩
    | encryptedExtensions ee =>
      obtain ⟨ch, sh, last, lastSh, notRetry, bound, reply⟩ :=
        r.encryptedExtensionsEventAt pskLimits server at_
      exact ⟨ch, sh, last, lastSh, notRetry, bound env agrees, reply⟩
    | certificateRequest cr =>
      obtain ⟨_, _, _, _, h⟩ := r.certificateRequestEventOk server at_
      exact h env
    | certificate c =>
      obtain ⟨_, _, _, _, h⟩ := r.serverCertificateEventOk server at_
      exact h env signing certs
    | certificateVerify cv =>
      obtain ⟨_, _, _, _, h⟩ := r.serverVerifyEventOk server at_
      exact h env agrees signing
    | finished v =>
      have main : ¬ Tls.MainComplete ((hist (r.trace n)).take i) := by
        intro done
        have conn := replay.mainComplete_iff.mp done
        cases next with
        | serverFinished _ stage => rw [conn] at stage; cases stage
      rw [own] at at_
      obtain ⟨m, lt, le, lt', h⟩ := r.finishedEventOk at_ main
      have done := h env agrees (keys.handshake m i v lt le lt' at_ main)
      rw [← own] at done
      exact done
    | newSessionTicket t => exact r.newSessionTicketEventOk pskLimits server at_
    | keyUpdate q =>
      rw [own] at at_
      exact r.keyUpdateEventOk at_
    | endOfEarlyData => trivial

#print axioms LabeledRun.sentEventsOk

/-! ## Meeting `KeysAgree` on a run -/

section Keys

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- An input that sends the Finished `v`: alone or in a flight. -/
def SendsFinished (i : Input) (v : Bytes) : Prop :=
  i = .send (.finished v) ∨ ∃ messages, i = .sendFlight messages ∧ .finished v ∈ messages

/-- A step that logs its own Finished sends it. -/
theorem StepL.ownFinished {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c input d effects obs) {v : Bytes}
    (mem : ⟨fromServerOf cfg, .finished v⟩ ∈ obsEvents obs) : SendsFinished input v := by
  rcases step.peer_or_sends with peer | ⟨m, rfl, rfl⟩ | ⟨messages, planned, semantic, rfl, flight⟩
  · have := peer _ (obsEvents_mem mem)
    simp only [Obs.FromPeer] at this
    cases h : fromServerOf cfg <;> simp [h] at this
  · rw [committed_events, List.mem_singleton] at mem
    simp only [messageEvent, Tls.HandshakeEvent.mk.injEq] at mem
    exact Or.inl (by rw [mem.2])
  · rw [flight.events, List.mem_map] at mem
    obtain ⟨x, hx, ex⟩ := mem
    simp only [messageEvent, Tls.HandshakeEvent.mk.injEq] at ex
    exact Or.inr ⟨messages, rfl, by rw [← ex.2]; exact hx⟩

/-- The step `m` whose events reach index `i` of the log, when that index
holds an own Finished, sends it, and the history before it is the log
before `m` and `m`'s events before it. -/
theorem LabeledRun.finishedStep (r : LabeledRun w k cfg) {n m i : Nat} {v : Bytes} (lt : m < n)
    (le : (hist (r.trace m)).length ≤ i) (lt' : i < (hist (r.trace (m + 1))).length)
    (at_ : (hist (r.trace n))[i]? = some ⟨fromServerOf cfg, .finished v⟩) :
    SendsFinished (r.inputs m) v ∧
      (hist (r.trace n)).take i =
        hist (r.trace m) ++ (obsEvents (r.labels m)).take (i - (hist (r.trace m)).length) := by
  have succ : hist (r.trace (m + 1)) = hist (r.trace m) ++ obsEvents (r.labels m) := by
    rw [r.trace_succ, hist_pushAll]
  have pre : hist (r.trace m) ++ obsEvents (r.labels m) <+: hist (r.trace n) :=
    succ ▸ r.hist_prefix (by omega)
  have jlt : i - (hist (r.trace m)).length < (obsEvents (r.labels m)).length := by
    rw [succ, List.length_append] at lt'; omega
  have atM : (obsEvents (r.labels m))[i - (hist (r.trace m)).length]? =
      some ⟨fromServerOf cfg, .finished v⟩ := by
    obtain ⟨t, ht⟩ := pre
    rw [← ht, List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right le] at at_
    exact at_
  exact ⟨(r.labeled m).ownFinished (List.mem_of_getElem? atM),
    take_of_eventStep le jlt pre⟩

/-- RFC 8446 sections 4 and 4.4.4: a server's own Finished comes before the
client's, so the history before it is not complete. -/
theorem LabeledRun.serverFinished_open (r : LabeledRun w k cfg) {n i : Nat} {v : Bytes}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .finished v⟩) :
    ¬ Tls.MainComplete ((hist (r.trace n)).take i) := by
  obtain ⟨before, after, replay, next⟩ := r.eachEvent n i _ at_
  intro done
  have conn := replay.mainComplete_iff.mp done
  cases next with
  | serverFinished _ stage => rw [conn] at stage; cases stage

/-- A server run meets the `application` clause of `KeysAgree` for any
keys: it sends no Finished once the main handshake is complete. -/
theorem LabeledRun.serverApplication (r : LabeledRun w k cfg) (server : cfg.side = .server)
    (env : Tls.HandshakeEnvironment) (n : Nat) :
    ∀ m i v, m < n → (hist (r.trace m)).length ≤ i →
      i < (hist (r.trace (m + 1))).length →
      (hist (r.trace n))[i]? = some ⟨fromServerOf cfg, .finished v⟩ →
      Tls.MainComplete ((hist (r.trace n)).take i) →
      env.keys.clientApplication (Tls.historyKeyUpdates false ((hist (r.trace n)).take i)) =
        (r.states m).clientApplicationSecret := by
  intro m i v _ _ _ at_ done
  have own : fromServerOf cfg = true := by simp [fromServerOf, server]
  rw [own] at at_
  exact absurd done (r.serverFinished_open at_)

/-- A client run meets the `peerApplication` clause of `KeysAgree` for any
keys: the server sends no Finished once the main handshake is complete. -/
theorem LabeledRun.clientPeerApplication (r : LabeledRun w k cfg) (client : cfg.side = .client)
    (env : Tls.HandshakeEnvironment) (n : Nat) :
    ∀ m i v, m < n → (hist (r.trace m)).length ≤ i →
      i < (hist (r.trace (m + 1))).length →
      (hist (r.trace n))[i]? = some ⟨!fromServerOf cfg, .finished v⟩ →
      Tls.MainComplete ((hist (r.trace n)).take i) →
      env.keys.clientApplication (Tls.historyKeyUpdates false ((hist (r.trace n)).take i)) =
        (r.states m).clientApplicationSecret := by
  intro m i v _ _ _ at_ done
  have peer : (!fromServerOf cfg) = true := by simp [fromServerOf, client]
  rw [peer] at at_
  exact absurd done (r.serverFinished_open at_)

/-- A server Finished event. -/
def ServerFinishedEvent : Tls.HandshakeEvent → Bool
  | ⟨true, .finished _⟩ => true
  | _ => false

/-- The stages after the server's main Finished
(`Tls.HandshakeProgress.serverFinished`), as a test. -/
def finishedStage : Tls.HandshakeStage → Bool
  | .endOfEarlyData | .clientCertificate | .clientVerify | .clientFinished | .connected => true
  | _ => false

/-- RFC 8446 sections 4 and 4.4.4: a replayed history holds one server
Finished once the server's Finished is in it, and none before. -/
theorem _root_.Tls.HandshakeHistory.serverFinishedCount {history : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (replay : Tls.HandshakeHistory history s) :
    (history.filter ServerFinishedEvent).length = if finishedStage s.stage then 1 else 0 := by
  induction replay with
  | start => rfl
  | step history s next e _ step ih =>
    rw [List.filter_append, List.length_append, ih]
    cases step with
    | serverFinished v stage =>
      have after : finishedStage s.afterServerFinished = true := by
        unfold Tls.HandshakeProgress.afterServerFinished
        split <;> (try split) <;> rfl
      rw [stage, after]; rfl
    | encryptedExtensions ee early stage _ =>
      rw [stage]; cases s.psk <;> rfl
    | endOfEarlyData stage =>
      rw [stage]; cases s.certRequested <;> rfl
    | clientCertificate c stage =>
      rw [stage]
      by_cases h : c.certificateList = [] <;> simp [h, finishedStage, ServerFinishedEvent]
    | serverCertificate c stage =>
      rcases stage with h | h <;> rw [h] <;> rfl
    | _ => simp_all [ServerFinishedEvent, finishedStage]

#print axioms Tls.HandshakeHistory.serverFinishedCount

/-- The step `m` that logged a server Finished at index `i` starts from a
state before the server's Finished and ends in one after it. -/
theorem LabeledRun.serverFinishedStep (r : LabeledRun w k cfg) {n m i : Nat} {v : Bytes}
    (lt : m < n) (le : (hist (r.trace m)).length ≤ i) (lt' : i < (hist (r.trace (m + 1))).length)
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .finished v⟩)
    (running : (r.states m).failed = false) (running' : (r.states (m + 1)).failed = false) :
    finishedStage (stageOf (r.states m)) = false ∧
      finishedStage (stageOf (r.states (m + 1))) = true := by
  obtain ⟨before, after, replay, next⟩ := r.eachEvent n i _ at_
  have stage : before.stage = .serverFinished := by cases next; assumption
  have none_ : (((hist (r.trace n)).take i).filter ServerFinishedEvent).length = 0 := by
    rw [replay.serverFinishedCount, stage]
    rfl
  have pre : hist (r.trace m) <+: (hist (r.trace n)).take i := by
    obtain ⟨t, ht⟩ := r.hist_prefix (Nat.le_of_lt lt) (m := m)
    rw [← ht, List.take_append, List.take_of_length_le le]
    exact List.prefix_append _ _
  have atM1 : (hist (r.trace (m + 1)))[i]? = some ⟨true, .finished v⟩ := by
    obtain ⟨t, ht⟩ := r.hist_prefix (show m + 1 ≤ n by omega) (m := m + 1)
    rw [← ht, List.getElem?_append_left lt'] at at_
    exact at_
  have some_ : 0 < ((hist (r.trace (m + 1))).filter ServerFinishedEvent).length := by
    apply List.length_pos_of_mem
    rw [List.mem_filter]
    exact ⟨List.mem_of_getElem? atM1, rfl⟩
  constructor
  · have := (pre.filter ServerFinishedEvent).length_le
    rw [r.historyProgress m running |>.serverFinishedCount, none_] at this
    change (if finishedStage (stageOf (r.states m)) then 1 else 0) ≤ 0 at this
    cases h : finishedStage (stageOf (r.states m))
    · rfl
    · simp [h] at this
  · have count := (r.historyProgress (m + 1) running').serverFinishedCount
    rw [count] at some_
    change 0 < (if finishedStage (stageOf (r.states (m + 1))) then 1 else 0) at some_
    cases h : finishedStage (stageOf (r.states (m + 1)))
    · simp [h] at some_
    · rfl

/-- A run whose state at `n` is running and before the server's Finished
logs no server Finished before step `n`. -/
theorem LabeledRun.noServerFinished (r : LabeledRun w k cfg) {n : Nat}
    (running : (r.states n).failed = false) (before : finishedStage (stageOf (r.states n)) = false)
    {i : Nat} {v : Bytes} (at_ : (hist (r.trace n))[i]? = some ⟨true, .finished v⟩) : False := by
  have count := (r.historyProgress n running).serverFinishedCount
  change _ = (if finishedStage (stageOf (r.states n)) then 1 else 0) at count
  rw [before] at count
  have mem : (⟨true, .finished v⟩ : Tls.HandshakeEvent) ∈ (hist (r.trace n)).filter ServerFinishedEvent :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? at_, rfl⟩
  rw [List.length_eq_zero_iff.mp count] at mem
  cases mem

/-- A run whose state at `n` is running and before connection logs no
client Finished before step `n` (RFC 8446 section 4.4.4). -/
theorem LabeledRun.noClientFinished (r : LabeledRun w k cfg) {n : Nat}
    (running : (r.states n).failed = false) (before : (r.states n).phase ≠ .connected)
    {i : Nat} {v : Bytes} (at_ : (hist (r.trace n))[i]? = some ⟨false, .finished v⟩) : False := by
  have done : Tls.MainComplete (hist (r.trace n)) :=
    ⟨_, List.mem_of_getElem? at_, rfl, rfl⟩
  have conn := (r.historyProgress n running).mainComplete_iff.mp done
  exact before ((stageOf_connected _).mp conn)

/-- A run that sends no Finished and logs no peer Finished before step `n`
meets `KeysAgree` for any keys. -/
theorem LabeledRun.keysAgree_of_noFinished (r : LabeledRun w k cfg) (env : Tls.HandshakeEnvironment)
    (n : Nat) (none_ : ∀ m v, m < n → ¬ SendsFinished (r.inputs m) v)
    (noPeer : ∀ (i : Nat) (v : Bytes), (hist (r.trace n))[i]? = some (⟨!fromServerOf cfg, .finished v⟩ : Tls.HandshakeEvent) → False) :
    KeysAgree w k cfg env r n where
  handshake m _ v lt le lt' at_ _ := absurd (r.finishedStep lt le lt' at_).1 (none_ m v lt)
  application m _ v lt le lt' at_ _ := absurd (r.finishedStep lt le lt' at_).1 (none_ m v lt)
  peerHandshake _ i v _ _ _ at_ _ := (noPeer i v at_).elim
  peerApplication _ i v _ _ _ at_ _ := (noPeer i v at_).elim

/-- The environment contracts other than `KeysAgree` do not read the keys. -/
theorem EngineEnvironment.withKeys {env : Tls.HandshakeEnvironment}
    (h : EngineEnvironment w k cfg env) (keys : Tls.BaseKeys) :
    EngineEnvironment w k cfg { env with keys } :=
  ⟨h.hashFns, h.knownPskHash, h.knownPskTicket, h.binderKey, h.clientPskHash, h.statelessServer⟩

theorem SigningEnvironment.withKeys {env : Tls.HandshakeEnvironment}
    (h : SigningEnvironment k cfg env) (keys : Tls.BaseKeys) :
    SigningEnvironment k cfg { env with keys } :=
  ⟨h.signs, h.keyCompatible, h.chains, h.sigScheme, h.beginsPath⟩

theorem CertificateEnvironment.withKeys {env : Tls.HandshakeEnvironment}
    (h : CertificateEnvironment k cfg env) (keys : Tls.BaseKeys) :
    CertificateEnvironment k cfg { env with keys } :=
  ⟨h.owns, h.available, h.validChain, h.signerKeyParameters, h.usesSha1, h.signingAllowed,
    h.oidRecognized,
    h.matchesFilter⟩

/-- A step that sends a message other than a ServerHello logs it alone. -/
theorem StepL.sent_events {c d : State} {m : Body} {effects : List Effect} {obs : List Obs}
    (step : StepL w k cfg c (.send m) d effects obs) (notHello : ∀ sh, m ≠ .serverHello sh) :
    obsEvents obs = [messageEvent cfg.side m] := by
  cases step with
  | send => exact committed_events _ _ _ _ _
  | invalidSelectedBinder => exact absurd rfl (notHello _)

end Keys

end TlsEngine
