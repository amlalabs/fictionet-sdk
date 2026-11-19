import TlsFinished

/-! # Sender events by log index

`Tls.ConnectionRunOk` reads each own message by its index `i` in the log,
with the history before it, `(hist (r.trace n)).take i`. The ClientHello,
ServerHello and EncryptedExtensions theorems are stated by the step that
sent the message. This file joins the two: each of those messages is the
first event its step logged, so the history before it is the log before the
step (`LabeledRun.take_of_head`).

It also fixes the run's client policy and ticket ages (RFC 8446 sections
4.1.2 and 4.2.11.1). `LabeledRun.helloStep j` is the step that logged the
run's ClientHello number `j`. The protocol's replay counts the hellos: one
before a HelloRetryRequest, two after (`Tls.HandshakeHistory.helloCount`),
so a run has at most one second hello. `LabeledRun.clientPolicy` is the
engine's policy at the time of the first hello, and `LabeledRun.ages` the
ticket ages at the time of the second. Every policy the engine builds is
bound to the connection in an environment that agrees with it
(`SentHello.clientBound`).
-/

namespace TlsEngine

/-! ## The protocol's replay counts the ClientHellos -/

theorem historyClientHellos_snoc (history : List Tls.HandshakeEvent) (e : Tls.HandshakeEvent) :
    Tls.historyClientHellos (history ++ [e]) = Tls.historyClientHellos history ++
      (match e.fromServer, e.body with
        | false, .clientHello ch => [ch]
        | _, _ => []) := by
  unfold Tls.historyClientHellos
  rw [List.filterMap_append]
  obtain ⟨fs, body⟩ := e
  cases fs <;> cases body <;> simp

/-- RFC 8446 sections 4.1.2 and 4.1.4: a replayed history holds one
ClientHello once the first is sent, and one more after a HelloRetryRequest. -/
theorem _root_.Tls.HandshakeHistory.helloCount {history : List Tls.HandshakeEvent}
    {s : Tls.HandshakeProgress} (replay : Tls.HandshakeHistory history s) :
    (Tls.historyClientHellos history).length =
      (if s.retried then 1 else 0) + (if s.stage = .clientHello then 0 else 1) := by
  induction replay with
  | start => rfl
  | step history s next e _ step ih =>
    rw [historyClientHellos_snoc, List.length_append, ih]
    cases step with
    | clientHello ch post stage _ => simp [stage]
    | retry sh stage notRetried _ => simp [stage, notRetried]
    | serverHello sh psk stage _ _ => simp [stage]
    | encryptedExtensions ee early stage _ => simp [stage]; split <;> simp
    | request cr stage => simp [stage]
    | serverCertificate c stage => rcases stage with h | h <;> simp [h]
    | serverVerify cv stage => simp [stage]
    | serverFinished v stage =>
      have ne : s.afterServerFinished ≠ .clientHello := by
        unfold Tls.HandshakeProgress.afterServerFinished
        split <;> (try split) <;> decide
      simp [stage, ne]
    | endOfEarlyData stage => simp [stage]; split <;> simp
    | clientCertificate c stage => simp [stage]; split <;> simp
    | clientVerify cv stage => simp [stage]
    | clientFinished v stage => simp [stage]
    | ticket => simp
    | serverKeyUpdate => simp
    | clientKeyUpdate => simp
    | postRequest => simp
    | postCertificate => simp
    | postVerify => simp
    | postFinished => simp

#print axioms Tls.HandshakeHistory.helloCount

/-- RFC 8446 sections 4.1.2 and 4.1.4: before a client's ClientHello, the
history holds no hello when it holds no HelloRetryRequest, and one when it
holds one. -/
theorem _root_.Tls.HandshakeHistory.hellosBefore {history : List Tls.HandshakeEvent}
    {s next : Tls.HandshakeProgress} {ch : ClientHello} (replay : Tls.HandshakeHistory history s)
    (step : s.Next ⟨false, .clientHello ch⟩ next) :
    (Tls.historyClientHellos history).length =
      if (Tls.historyRetry history).isSome then 1 else 0 := by
  have stage : s.stage = .clientHello := by cases step; assumption
  rw [replay.helloCount, replay.retried, stage]
  simp

/-! ## The step that logged a run's ClientHello number `j` -/

section HelloStep

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- ClientHellos in the log before step `m`. -/
def LabeledRun.helloCount (r : LabeledRun w k cfg) (m : Nat) : Nat :=
  (Tls.historyClientHellos (hist (r.trace m))).length

theorem LabeledRun.helloCount_mono (r : LabeledRun w k cfg) {m n : Nat} (le : m ≤ n) :
    r.helloCount m ≤ r.helloCount n := by
  unfold LabeledRun.helloCount Tls.historyClientHellos
  exact ((r.hist_prefix le).filterMap _).length_le

open Classical in
/-- The step that logged the run's ClientHello number `j` (0 is the first,
1 the one after a HelloRetryRequest), if the run has one. -/
noncomputable def LabeledRun.helloStep (r : LabeledRun w k cfg) (j : Nat) : Option Nat :=
  if h : ∃ m, r.helloCount m = j ∧ j < r.helloCount (m + 1) then some h.choose else none

/-- The count never falls, so one step crosses `j`. -/
theorem LabeledRun.helloStep_eq (r : LabeledRun w k cfg) {m j : Nat}
    (at_ : r.helloCount m = j) (grows : j < r.helloCount (m + 1)) : r.helloStep j = some m := by
  have h : ∃ m, r.helloCount m = j ∧ j < r.helloCount (m + 1) := ⟨m, at_, grows⟩
  unfold LabeledRun.helloStep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨at', grows'⟩ := h.choose_spec
  congr 1
  rcases Nat.lt_trichotomy h.choose m with lt | eq | gt
  · have := r.helloCount_mono (show h.choose + 1 ≤ m by omega)
    omega
  · exact eq
  · have := r.helloCount_mono (show m + 1 ≤ h.choose by omega)
    omega

/-- RFC 8446 sections 4.1.2 and 4.2.11.1: the client policy of the run, at
the time its first ClientHello was sent. A run with no ClientHello has the
policy of no hello; `Tls.ConnectionRunOk` reads it only at a hello. -/
noncomputable def LabeledRun.clientPolicy (r : LabeledRun w k cfg) : Tls.ClientPolicy :=
  match r.helloStep 0 with
  | some m => senderPolicy w k cfg r.supported.records (r.states m).nowMs
      (Tls.headHello (r.trace (m + 1)))
  | none => senderPolicy w k cfg r.supported.records (r.states 0).nowMs none

/-- RFC 8446 section 4.1.2: each offered ticket's age when the second
ClientHello was sent. `Tls.ConnectionRunOk` reads it only at a second
hello. -/
noncomputable def LabeledRun.ages (r : LabeledRun w k cfg) : Nat → Nat :=
  match r.helloStep 0, r.helloStep 1 with
  | some m, some n =>
    match Tls.headHello (r.trace (m + 1)) with
    | some ch1 => retryAges w cfg (r.states m).nowMs (r.states n).nowMs ch1
    | none => fun _ => 0
  | _, _ => fun _ => 0

end HelloStep

/-! ## The events of a step that sends a hello -/

section Events

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- RFC 8446 section 4.1.2: at a client, a step whose log events include the
client's ClientHello sent it, alone or as a flight of one, and logged only
it. -/
theorem StepL.clientHelloSent {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) (client : cfg.side = .client)
    {ch : ClientHello} (mem : ⟨false, .clientHello ch⟩ ∈ obsEvents obs) :
    SendsHello input ch ∧ obsEvents obs = [⟨false, .clientHello ch⟩] := by
  have obsMem := obsEvents_mem mem
  refine ⟨step.helloSent client obsMem, ?_⟩
  rcases step.peer_or_sends with peer | ⟨m, rfl, rfl⟩ | ⟨messages, planned, semantic, rfl, flight⟩
  · have := peer _ obsMem
    simp [Obs.FromPeer, fromServerOf, client] at this
  · rw [committed_events, client, messageEvent_client] at mem ⊢
    rw [List.mem_singleton] at mem
    rw [mem]
  · rw [flight.flight.helloOnly client (flight.helloMem client obsMem)] at flight
    rw [flight.events, client]
    simp [messageEvent_client]

/-- RFC 8446 sections 4 and 4.3.1: in a server flight, EncryptedExtensions
is the first message and no other. -/
theorem LocalFlight.encryptedExtensions_head {c d : State} {messages : List Body}
    {effects : List Effect} (flight : LocalFlight w k cfg c messages d effects)
    (server : cfg.side = .server) (shape : Shape c) {ee : List Extension} {j : Nat}
    (at_ : messages[j]? = some (.encryptedExtensions ee)) : j = 0 := by
  cases flight with
  | last _ m _ _ =>
    cases j with
    | zero => rfl
    | succ j => simp at at_
  | more _ _ m rest p _ nb order _ _ _ rest' =>
    cases j with
    | zero => rfl
    | succ j =>
      exfalso
      have h : .encryptedExtensions ee ∈ rest := List.mem_of_getElem? (by simpa using at_)
      rw [server] at order
      obtain ⟨_, later⟩ := serverNonBoundary_rank shape nb order
      obtain ⟨c', q, le, order'⟩ := rest'.ranked _ h
      rw [commitMessage_phase] at le
      rw [server] at order'
      have := (nextPhase_encryptedExtensions order').2.1
      rw [this] at le
      have three : Phase.encryptedExtensions.rank = 3 := rfl
      rcases later with ⟨es, rfl⟩ | later
      · obtain ⟨_, _, rfl⟩ := nextPhase_encryptedExtensions order
        have four : Phase.serverAuth.rank = 4 := rfl
        omega
      · omega

/-- RFC 8446 sections 4 and 4.3.1: at a server, a step whose log events
include its EncryptedExtensions sent it, alone or first in a flight, and
logged it first and once. -/
theorem StepL.encryptedExtensionsSent {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) (server : cfg.side = .server)
    (shape : c.failed = false → Shape c) {ee : List Extension} {j : Nat}
    (at_ : (obsEvents obs)[j]? = some ⟨true, .encryptedExtensions ee⟩) :
    SendsEncryptedExtensions input ee ∧ j = 0 := by
  have mem := List.mem_of_getElem? at_
  have obsMem := obsEvents_mem mem
  rcases step.peer_or_sends with peer | ⟨m, rfl, rfl⟩ | ⟨messages, planned, semantic, rfl, flight⟩
  · have := peer _ obsMem
    simp [Obs.FromPeer, fromServerOf, server] at this
  · rw [committed_events, server, messageEvent_server] at at_
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Tls.HandshakeEvent.mk.injEq,
        true_and] at at_
      subst at_
      exact ⟨Or.inl rfl, rfl⟩
    | succ j => simp at at_
  · rw [flight.events, server, List.getElem?_map] at at_
    obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.mp at_
    rw [messageEvent_server] at ex
    cases ex
    have running : c.failed = false := by
      cases step with
      | sendFlight _ _ _ _ _ _ running => exact running
      | invalidSelectedBinderFlight _ _ _ _ running => exact running
    exact ⟨Or.inr ⟨messages, rfl, List.mem_of_getElem? hx⟩,
      flight.flight.encryptedExtensions_head server (shape running) hx⟩

end Events

/-! ## The history before a message its step logged first -/

section Bridge

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- The event at index `i` of the log was logged by step `m` at offset `j`
of its events, and the history before it is the log before step `m` and the
step's events before it. -/
theorem LabeledRun.logAt (r : LabeledRun w k cfg) {n i : Nat} {e : Tls.HandshakeEvent}
    (at_ : (hist (r.trace n))[i]? = some e) :
    ∃ m j, m < n ∧ (obsEvents (r.labels m))[j]? = some e ∧
      (hist (r.trace n)).take i = hist (r.trace m) ++ (obsEvents (r.labels m)).take j := by
  obtain ⟨m, lt, le, atM, pre⟩ := r.eventStep at_
  exact ⟨m, _, lt, atM, take_of_eventStep le (List.getElem?_eq_some_iff.mp atM).1 pre⟩

/-- RFC 8446 section 4.1.2: an own ClientHello at index `i` was sent by a
step `m` before which the log is the history before it. -/
theorem LabeledRun.helloAt (r : LabeledRun w k cfg) (client : cfg.side = .client)
    {n i : Nat} {ch : ClientHello} (at_ : (hist (r.trace n))[i]? = some ⟨false, .clientHello ch⟩) :
    ∃ m, m < n ∧ SendsHello (r.inputs m) ch ∧ (hist (r.trace n)).take i = hist (r.trace m) ∧
      hist (r.trace (m + 1)) = hist (r.trace m) ++ [⟨false, .clientHello ch⟩] := by
  obtain ⟨m, j, lt, atM, take⟩ := r.logAt at_
  obtain ⟨sends, single⟩ := (r.labeled m).clientHelloSent client (List.mem_of_getElem? atM)
  rw [single] at atM take
  have zero : j = 0 := by cases j <;> simp_all
  subst zero
  refine ⟨m, lt, sends, by simpa using take, ?_⟩
  rw [r.trace_succ, hist_pushAll, single]

/-- RFC 8446 section 4.1.3: a server's own ServerHello at index `i` was
sent by a step `m` that answered with it, and the log before `m` is the
history before it. -/
theorem LabeledRun.serverHelloAt (r : LabeledRun w k cfg) (server : cfg.side = .server)
    {n i : Nat} {sh : ServerHello} (at_ : (hist (r.trace n))[i]? = some ⟨true, .serverHello sh⟩) :
    ∃ m, m < n ∧ r.Answers m sh ∧ (hist (r.trace n)).take i = hist (r.trace m) := by
  obtain ⟨m, j, lt, atM, take⟩ := r.logAt at_
  have shape : (r.states m).failed = false → Shape (r.states m) := fun f => ((r.replays m).2 f).2.1
  have a : r.Answers m sh := List.mem_of_getElem? atM
  obtain ⟨_, single, _⟩ := (r.labeled m).serverHelloSent server shape a
  rw [single] at atM take
  have zero : j = 0 := by cases j <;> simp_all
  subst zero
  exact ⟨m, lt, a, by simpa using take⟩

/-- RFC 8446 sections 4 and 4.3.1: a server's own EncryptedExtensions at
index `i` was sent by a step `m` before which the log is the history before
it. -/
theorem LabeledRun.encryptedExtensionsAt (r : LabeledRun w k cfg) (server : cfg.side = .server)
    {n i : Nat} {ee : List Extension}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .encryptedExtensions ee⟩) :
    ∃ m, m < n ∧ SendsEncryptedExtensions (r.inputs m) ee ∧
      (hist (r.trace n)).take i = hist (r.trace m) := by
  obtain ⟨m, j, lt, atM, take⟩ := r.logAt at_
  have shape : (r.states m).failed = false → Shape (r.states m) := fun f => ((r.replays m).2 f).2.1
  obtain ⟨sends, zero⟩ := (r.labeled m).encryptedExtensionsSent server shape atM
  subst zero
  exact ⟨m, lt, sends, by simpa using take⟩

#print axioms LabeledRun.helloAt
#print axioms LabeledRun.serverHelloAt
#print axioms LabeledRun.encryptedExtensionsAt

end Bridge

/-! ## The client policy is bound to the connection -/

section ClientBound

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem offeredIdentities_ext {ch : ClientHello} {x : PskIdentity}
    (mem : x ∈ offeredIdentities w ch) :
    ∃ o, ExtIs w ch.exts 41 (.offeredPsks o) ∧ x ∈ o.identities := by
  unfold offeredIdentities at mem
  split at mem
  · rename_i o h
    obtain ⟨d, hd, dec⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨o, ⟨d, hd, dec⟩, mem⟩
  · simp at mem

/-- RFC 8446 sections 4.2.11 and 4.2.11.2: the policy of a ClientHello the
engine sent is bound to the connection (`Tls.ClientPolicy.Bound`) in every
handshake environment that agrees with the engine: its hash functions are
the environment's, and each offered PSK's binder key and hash are those
the environment holds for its identity. -/
theorem SentHello.clientBound {c : State} {ch : ClientHello} (supported : Supported w k cfg)
    (sent : SentHello w k cfg c.nowMs c ch) {env : Tls.HandshakeEnvironment}
    (agrees : EngineEnvironment w k cfg env) :
    (senderPolicy w k cfg supported.records c.nowMs (some ch)).Bound env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, psksOk, _⟩ := sent
  refine ⟨by rw [agrees.hashFns]; rfl, fun i origin hi => ?_⟩
  have hi' : ((offeredPsks w cfg c.nowMs (some ch))[i]?).map (originAt c.nowMs) = some origin := by
    simpa [senderPolicy, List.getElem?_map] using hi
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hi'
  have mem : p ∈ offeredPsks w cfg c.nowMs (some ch) := List.mem_of_getElem? hp
  simp only [offeredPsks, List.mem_filter, List.mem_filterMap] at mem
  obtain ⟨⟨x, xMem, byId⟩, _⟩ := mem
  have byOwn : pskByIdentity cfg p.identity = some p := by
    rw [(pskByIdentity_identity byId).1]; exact byId
  refine ⟨?_, fun info hinfo => ?_⟩
  · show (match (offeredPsks w cfg c.nowMs (some ch))[i]? with
      | some p => derive w k p.hash (extract k p.hash (zeros p.hash) p.secret)
          (if p.external then "ext binder" else "res binder") []
      | none => []) = env.binderKey (originAt c.nowMs p).identity
    rw [hp, originAt_identity, agrees.binderKey]
    dsimp only
    rw [byOwn]
    rfl
  · rw [originAt_identity, agrees.clientPskHash _ _ byOwn]
    obtain ⟨o, eo, xo⟩ := offeredIdentities_ext xMem
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp xo
    obtain ⟨q, byIdq, _, th, _⟩ := psksOk o eo j x hj
    rw [byId] at byIdq
    cases byIdq
    rw [originAt_info c.nowMs supported.records.suiteHash th] at hinfo
    cases hinfo
    rfl

#print axioms SentHello.clientBound

end ClientBound

/-! ## The run's client policy and ticket ages -/

section Policy

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem LabeledRun.sendsHello_client (r : LabeledRun w k cfg) {m : Nat} {ch : ClientHello}
    (sends : SendsHello (r.inputs m) ch) : cfg.side = .client := by
  obtain ⟨_, ⟨_, order⟩, _⟩ := (r.step m).helloChecked sends
  exact (nextPhase_clientHello order).1

/-- A step that sends a ClientHello logs it alone. -/
theorem StepL.sendsHello_events {c d : State} {input : Input} {effects : List Effect}
    {obs : List Obs} (step : StepL w k cfg c input d effects obs) (client : cfg.side = .client)
    {ch : ClientHello} (sends : SendsHello input ch) :
    obsEvents obs = [⟨false, .clientHello ch⟩] := by
  rcases sends with rfl | rfl
  · rw [step.sendHello_obs, committed_events, client, messageEvent_client]
  · cases step with
    | sendFlight _ _ _ _ _ _ _ _ _ flight =>
      rw [flight.events, client]
      simp [messageEvent_client]

theorem LabeledRun.helloLogged (r : LabeledRun w k cfg) {m : Nat} {ch : ClientHello}
    (sends : SendsHello (r.inputs m) ch) :
    hist (r.trace (m + 1)) = hist (r.trace m) ++ [⟨false, .clientHello ch⟩] := by
  rw [r.trace_succ, hist_pushAll, (r.labeled m).sendsHello_events (r.sendsHello_client sends) sends]

/-- RFC 8446 sections 4.1.2 and 4.1.4: a step that sends a ClientHello
finds no hello in the log when the log holds no HelloRetryRequest and one
when it holds one, and adds one. -/
theorem LabeledRun.hellosAt (r : LabeledRun w k cfg) {m : Nat} {ch : ClientHello}
    (sends : SendsHello (r.inputs m) ch) :
    r.helloCount m = (if (Tls.historyRetry (hist (r.trace m))).isSome then 1 else 0) ∧
      r.helloCount (m + 1) = r.helloCount m + 1 := by
  have logged := r.helloLogged sends
  have at_ : (hist (r.trace (m + 1)))[(hist (r.trace m)).length]? =
      some ⟨false, .clientHello ch⟩ := by
    rw [logged]; simp
  obtain ⟨before, after, replay, step⟩ := r.eachEvent (m + 1) _ _ at_
  rw [logged, List.take_left' rfl] at replay
  refine ⟨replay.hellosBefore step, ?_⟩
  unfold LabeledRun.helloCount
  rw [logged, historyClientHellos_snoc]
  simp

/-- RFC 8446 sections 4.1.2 and 4.2.11.1: the step that sent the run's
first ClientHello fixes the run's client policy, at its time. -/
theorem LabeledRun.clientPolicy_eq (r : LabeledRun w k cfg) {m : Nat} {ch : ClientHello}
    (sends : SendsHello (r.inputs m) ch) (none_ : Tls.headHello (r.trace m) = none) :
    r.helloStep 0 = some m ∧ Tls.headHello (r.trace (m + 1)) = some ch ∧
      r.clientPolicy = senderPolicy w k cfg r.supported.records (r.states m).nowMs (some ch) := by
  have empty : Tls.historyClientHellos (hist (r.trace m)) = [] :=
    List.head?_eq_none_iff.mp none_
  have zero : r.helloCount m = 0 := by unfold LabeledRun.helloCount; rw [empty]; rfl
  have step0 : r.helloStep 0 = some m :=
    r.helloStep_eq zero (by rw [(r.hellosAt sends).2, zero]; omega)
  have head : Tls.headHello (r.trace (m + 1)) = some ch := by
    show (Tls.historyClientHellos (hist (r.trace (m + 1)))).head? = some ch
    rw [r.helloLogged sends, historyClientHellos_snoc, empty]
    rfl
  refine ⟨step0, head, ?_⟩
  unfold LabeledRun.clientPolicy
  rw [step0]
  simp only
  rw [head]

/-- RFC 8446 section 4.1.2: the step that sent the run's second ClientHello
fixes the run's ticket ages, between the first hello's time and its own. -/
theorem LabeledRun.ages_eq (r : LabeledRun w k cfg) {m0 m2 : Nat} {ch1 ch : ClientHello}
    (s0 : SendsHello (r.inputs m0) ch1) (none0 : Tls.headHello (r.trace m0) = none)
    (s2 : SendsHello (r.inputs m2) ch) (retried : (Tls.historyRetry (hist (r.trace m2))).isSome) :
    r.helloStep 1 = some m2 ∧
      r.ages = retryAges w cfg (r.states m0).nowMs (r.states m2).nowMs ch1 := by
  obtain ⟨step0, head, _⟩ := r.clientPolicy_eq s0 none0
  obtain ⟨one, grows⟩ := r.hellosAt s2
  simp only [retried, ite_true] at one
  have step1 : r.helloStep 1 = some m2 := r.helloStep_eq one (by omega)
  refine ⟨step1, ?_⟩
  unfold LabeledRun.ages
  rw [step0, step1]
  simp only
  rw [head]

#print axioms LabeledRun.clientPolicy_eq
#print axioms LabeledRun.ages_eq

end Policy

/-! ## The three hello events by log index -/

section Events

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Spec done check 2, the ClientHello case of `Tls.SentHandshakeEventOk`
by log index (RFC 8446 sections 4.1.2, 4.1.4, 4.2.11 and 4.2.11.2): an own
ClientHello at index `i` of a client run's log, with the history before it,
meets `Tls.ClientHelloOk` when that history holds no HelloRetryRequest and
`Tls.SecondClientHelloOk` when it holds one, under the run's client policy
and ticket ages, and the policy is bound to the connection in every
handshake environment that agrees with the engine. -/
theorem LabeledRun.clientHelloEventOk (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg)
    (client : cfg.side = .client) {n i : Nat} {ch : ClientHello}
    (at_ : (hist (r.trace n))[i]? = some ⟨false, .clientHello ch⟩)
    (env : Tls.HandshakeEnvironment) (agrees : EngineEnvironment w k cfg env) :
    r.clientPolicy.Bound env ∧
      (match Tls.historyRetry ((hist (r.trace n)).take i) with
       | none => Tls.ClientHelloOk r.clientPolicy ch
       | some hrr => ∃ first,
           (Tls.historyClientHellos ((hist (r.trace n)).take i)).head? = some first ∧
           Tls.SecondClientHelloOk r.clientPolicy r.ages first hrr ch) := by
  obtain ⟨m, _, sends, take, _⟩ := r.helloAt client at_
  rw [take]
  cases hr : Tls.historyRetry (hist (r.trace m)) with
  | none =>
    have zero := (r.hellosAt sends).1
    rw [hr] at zero
    have none0 : Tls.headHello (r.trace m) = none := by
      show (Tls.historyClientHellos (hist (r.trace m))).head? = none
      rw [List.head?_eq_none_iff, ← List.length_eq_zero_iff]
      exact zero
    obtain ⟨_, _, pol⟩ := r.clientPolicy_eq sends none0
    obtain ⟨_, _, _, sent, _⟩ := (r.step m).helloChecked sends
    rw [pol]
    exact ⟨SentHello.clientBound r.supported sent agrees, r.firstClientHelloOk pskLimits sends hr⟩
  | some hrr =>
    obtain ⟨m0, ch1, _, s0, none0, head, ok⟩ := r.secondClientHelloOk pskLimits sends hr
    obtain ⟨_, _, pol⟩ := r.clientPolicy_eq s0 none0
    obtain ⟨_, ages⟩ := r.ages_eq s0 none0 sends (by rw [hr]; rfl)
    obtain ⟨_, _, _, sent0, _⟩ := (r.step m0).helloChecked s0
    rw [pol, ages]
    exact ⟨SentHello.clientBound r.supported sent0 agrees, ch1, head, ok⟩

#print axioms LabeledRun.clientHelloEventOk

/-- Spec done check 2, the ServerHello case of `Tls.SentHandshakeEventOk`
by log index: `LabeledRun.serverHelloEventOk` with the history before the
ServerHello at index `i`. -/
theorem LabeledRun.serverHelloEventAt (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg)
    (server : cfg.side = .server) {n i : Nat} {sh : ServerHello}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .serverHello sh⟩) :
    ∃ ch, (Tls.historyClientHellos ((hist (r.trace n)).take i)).getLast? = some ch ∧
      (∀ env, EngineEnvironment w k cfg env →
        (r.serverFor (Tls.historyRetry ((hist (r.trace n)).take i)).isSome).Bound env
          ((hist (r.trace n)).take i) ch) ∧
      ((sh.IsRetry ∧
          Tls.ServerReplyOk (r.serverFor (Tls.historyRetry ((hist (r.trace n)).take i)).isSome)
            (Tls.historyRetry ((hist (r.trace n)).take i)) ch (.retry sh)) ∨
        (¬ sh.IsRetry ∧ ∃ ee,
          Tls.ServerReplyOk (r.serverFor (Tls.historyRetry ((hist (r.trace n)).take i)).isSome)
            (Tls.historyRetry ((hist (r.trace n)).take i)) ch (.hello sh ee))) := by
  obtain ⟨m, _, a, take⟩ := r.serverHelloAt server at_
  rw [take]
  exact r.serverHelloEventOk pskLimits server a

#print axioms LabeledRun.serverHelloEventAt

/-- Spec done check 2, the EncryptedExtensions case of
`Tls.SentHandshakeEventOk` by log index:
`LabeledRun.encryptedExtensionsEventOk` with the history before the
EncryptedExtensions at index `i`. -/
theorem LabeledRun.encryptedExtensionsEventAt (r : LabeledRun w k cfg) (pskLimits : PskLimits cfg)
    (server : cfg.side = .server) {n i : Nat} {ee : List Extension}
    (at_ : (hist (r.trace n))[i]? = some ⟨true, .encryptedExtensions ee⟩) :
    ∃ ch sh, (Tls.historyClientHellos ((hist (r.trace n)).take i)).getLast? = some ch ∧
      (Tls.historyServerHellos ((hist (r.trace n)).take i)).getLast? = some sh ∧ ¬ sh.IsRetry ∧
      (∀ env, EngineEnvironment w k cfg env →
        (r.serverFor (Tls.historyRetry ((hist (r.trace n)).take i)).isSome).Bound env
          ((hist (r.trace n)).take i) ch) ∧
      Tls.ServerReplyOk (r.serverFor (Tls.historyRetry ((hist (r.trace n)).take i)).isSome)
        (Tls.historyRetry ((hist (r.trace n)).take i)) ch (.hello sh ee) := by
  obtain ⟨m, _, sends, take⟩ := r.encryptedExtensionsAt server at_
  rw [take]
  exact r.encryptedExtensionsEventOk pskLimits sends

#print axioms LabeledRun.encryptedExtensionsEventAt

end Events

end TlsEngine
