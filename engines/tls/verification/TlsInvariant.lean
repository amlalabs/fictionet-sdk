import TlsEngineFacts

/-! # TLS endpoint: what every reachable state keeps

One invariant, proved once over every transition of `TlsEngineSpec`, that
the memory bound and the no-deadlock proofs both read from:

* `KeysKnown`: before ServerHello nothing is protected, and afterwards the
  negotiated suite is one the cryptographic service implements;
* a failed connection has closed its read side;
* `StateBounded`: each part of the state that input can grow is under its
  limit from `Config`.
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! ## Reading a field of the state after a message is committed -/

theorem commitMessage_phase (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) :
    (commitMessage w k cfg c s m phase).phase = phase := rfl

/-- A property of the state that ignores the transcript, the phase and the
first-server-message flag reads the same before and after they are recorded. -/
theorem commitMessage_proj {α : Sort _} (f : State → α)
    (transcript : ∀ (u : State) (bytes : Bytes), f { u with transcript := bytes } = f u)
    (phased : ∀ (u : State) (p : Phase) (b : Bool),
      f { u with phase := p, firstServerMessage := b } = f u)
    (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (phase : Phase) :
    f (commitMessage w k cfg c s m phase) = f (applyMessage w k cfg c s m) := by
  unfold commitMessage
  simp only
  rw [phased]
  split_ifs <;> first | rfl | exact transcript _ _

/-- What the checks of an accepted message give the invariant: a ServerHello
names a suite the service implements, and a CertificateRequest arrives with
room left for its context. -/
def CommitFacts (k : Crypto) (cfg : Config) (c : State) (m : Body) : Prop :=
  (∀ sh, m = .serverHello sh → (k.suite sh.cipherSuite).isSome) ∧
  (∀ cr, m = .certificateRequest cr → c.requestContexts.length < cfg.requestLimit)

theorem commitFacts_of_checks {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} (checked : Good (handshakeChecks w k cfg c s m)) : CommitFacts k cfg c m := by
  constructor
  · rintro sh rfl
    exact checked ((k.suite sh.cipherSuite).isSome, 47)
      (by simp [handshakeChecks, messageChecks, commonHelloChecks])
  · rintro cr rfl
    exact checked (c.requestContexts.length < cfg.requestLimit, 80)
      (by simp [handshakeChecks, messageChecks, requestChecks])

/-! ## Keys -/

/-- The phases before a ServerHello is committed. -/
def EarlyPhase (p : Phase) : Prop := p = .start ∨ p = .answerHello ∨ p = .retryHello

/-- RFC 8446 sections 4.1.3 and 7.1, read at a given phase: before
ServerHello the read side is plaintext and no Finished or accepted early data
exists; afterwards the suite is implemented and the read side is protected. -/
def KeysKnownAt (k : Crypto) (phase : Phase) (c : State) : Prop :=
  (EarlyPhase phase ∧ c.read.epoch = .plaintext ∧ c.earlyAccepted = false ∧
    c.serverFinished = false ∧ c.clientFinished = false ∧ c.serverHello = none) ∨
  ((k.suite c.suite).isSome ∧ ¬ EarlyPhase phase ∧ c.read.epoch ≠ .plaintext)

def KeysKnown (k : Crypto) (c : State) : Prop := KeysKnownAt k c.phase c

set_option maxHeartbeats 1000000 in
theorem applyMessage_keysKnown (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) (known : KeysKnown k c)
    (order : nextPhase w c s m = some phase) (facts : CommitFacts k cfg c m) :
    KeysKnownAt k phase (applyMessage w k cfg c s m) := by
  unfold KeysKnown KeysKnownAt EarlyPhase at *
  cases m with
  | clientHello ch =>
    cases hp : c.phase <;> cases s <;> simp [nextPhase, hp] at order
    all_goals
      subst order
      simp [hp] at known
      simp only [applyMessage, installEarly]
      (repeat' split) <;> simp [known]
  | serverHello sh =>
    obtain ⟨info, found⟩ := Option.isSome_iff_exists.mp (facts.1 sh rfl)
    cases hp : c.phase <;> cases s <;> simp [nextPhase, hp] at order
    simp [hp] at known
    subst order
    simp only [applyMessage, installHandshake, found]
    (repeat' split) <;> simp_all
  | _ =>
    replace order := order.symm
    cases hp : c.phase <;> cases s <;> simp [nextPhase, hp] at order <;>
      simp [hp] at known <;>
      simp only [applyMessage, installApplication, setTraffic, startResponse] <;>
      (repeat' split) <;> simp_all <;> split_ifs <;> simp

theorem commitMessage_keysKnown (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) (known : KeysKnown k c)
    (order : nextPhase w c s m = some phase) (facts : CommitFacts k cfg c m) :
    KeysKnown k (commitMessage w k cfg c s m phase) := by
  have projected := commitMessage_proj (KeysKnownAt k phase) (fun _ _ => rfl) (fun _ _ _ => rfl)
    w k cfg c s m phase
  exact projected.mpr (applyMessage_keysKnown w k cfg c s m phase known order facts)

/-! ## Memory -/

/-- Every part of the connection state that input can grow, under its limit.
The pending handshake fragment is a proper prefix of one message (RFC 8446
section 4: a 24-bit length). Request contexts and tickets have the counts
`Config` sets. Key shares are one per configured group. The bytes of
rejected early data skipped so far stay within `earlySkipLimit`. -/
def StateBounded (cfg : Config) (c : State) : Prop :=
  c.incomingFragment.length < 4 + 2 ^ 24 ∧ c.outgoingFragment = [] ∧
  c.requestContexts.length ≤ cfg.requestLimit ∧
  c.requests.length ≤ c.requestContexts.length ∧
  c.ticketNonces.length ≤ cfg.ticketLimit ∧ c.tickets.length ≤ c.ticketNonces.length ∧
  (c.localShares.map Prod.fst).Nodup ∧ (∀ p ∈ c.localShares, p.1 ∈ cfg.groups) ∧
  c.earlySkipped ≤ cfg.earlySkipLimit

set_option maxHeartbeats 1000000 in
theorem applyMessage_bounded (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (bounded : StateBounded cfg c) (facts : CommitFacts k cfg c m) :
    StateBounded cfg (applyMessage w k cfg c s m) := by
  unfold StateBounded at *
  obtain ⟨incoming, outgoing, contexts, requests, nonces, tickets, distinct, known, skipped⟩ :=
    bounded
  cases m with
  | certificateRequest cr =>
    have room := facts.2 cr rfl
    simp only [applyMessage]
    split
    · refine ⟨incoming, outgoing, ?_, ?_, nonces, tickets, distinct, known, skipped⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · refine ⟨incoming, outgoing, ?_, ?_, nonces, tickets, distinct, known, skipped⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  | certificate cert =>
    simp only [applyMessage, startResponse]
    (repeat' split) <;>
      first
      | exact ⟨incoming, outgoing, contexts, requests, nonces, tickets, distinct, known, skipped⟩
      | exact ⟨incoming, outgoing, contexts,
          Nat.le_trans (List.length_filter_le _ _) requests, nonces, tickets, distinct, known,
          skipped⟩
  | newSessionTicket t =>
    simp only [applyMessage]
    split
    next room =>
      refine ⟨incoming, outgoing, contexts, requests, ?_, ?_, distinct, known, skipped⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    next =>
      exact ⟨incoming, outgoing, contexts, requests, nonces, tickets, distinct, known, skipped⟩
  | serverHello sh =>
    simp only [applyMessage, installHandshake]
    (repeat' split) <;>
      first
      | exact ⟨incoming, outgoing, contexts, requests, nonces, tickets, distinct, known, skipped⟩
      | exact ⟨incoming, outgoing, contexts, requests, nonces, tickets, List.nodup_nil,
          List.forall_mem_nil _, skipped⟩
  | _ =>
    simp only [applyMessage, installEarly, installApplication, setTraffic]
    (repeat' split) <;>
      exact ⟨incoming, outgoing, contexts, requests, nonces, tickets, distinct, known, skipped⟩

theorem commitMessage_bounded (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) (bounded : StateBounded cfg c)
    (facts : CommitFacts k cfg c m) :
    StateBounded cfg (commitMessage w k cfg c s m phase) := by
  have projected := commitMessage_proj (StateBounded cfg) (fun _ _ => rfl) (fun _ _ _ => rfl)
    w k cfg c s m phase
  exact projected.mpr (applyMessage_bounded w k cfg c s m bounded facts)

/-! ## Failure closes reading -/

/-- RFC 8446 section 6.2: a failed connection reads nothing more. -/
def FailClosed (c : State) : Prop := c.failed = true → c.readClosed = true

theorem applyMessage_failClosed (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (closed : FailClosed c) :
    FailClosed (applyMessage w k cfg c s m) := by
  unfold FailClosed at *
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;> (repeat' split) <;> exact closed

theorem commitMessage_failClosed (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) (closed : FailClosed c) :
    FailClosed (commitMessage w k cfg c s m phase) := by
  have projected := commitMessage_proj FailClosed (fun _ _ => rfl) (fun _ _ _ => rfl)
    w k cfg c s m phase
  exact projected.mpr (applyMessage_failClosed w k cfg c s m closed)

/-! ## The invariant -/

/-- What every reachable connection state keeps. -/
def Inv (k : Crypto) (cfg : Config) (c : State) : Prop :=
  KeysKnown k c ∧ FailClosed c ∧ StateBounded cfg c

theorem Inv.start (k : Crypto) (cfg : Config) (now : Nat) :
    Inv k cfg ({ nowMs := now } : State) := by
  refine ⟨Or.inl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro failed
    cases failed
  · exact ⟨by simp, rfl, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _, Nat.le_refl _,
      List.nodup_nil, List.forall_mem_nil _, Nat.zero_le _⟩

theorem Inv.erase (k : Crypto) (cfg : Config) (c : State) : Inv k cfg (erase c) := by
  refine ⟨Or.inl ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, ?_⟩
  exact ⟨by simp [TlsEngine.erase], rfl, Nat.zero_le _, Nat.le_refl _, Nat.zero_le _,
    Nat.le_refl _, List.nodup_nil, List.forall_mem_nil _, Nat.zero_le _⟩

theorem Inv.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side} {m : Body}
    {phase : Phase} (inv : Inv k cfg c) (order : nextPhase w c s m = some phase)
    (facts : CommitFacts k cfg c m) : Inv k cfg (commitMessage w k cfg c s m phase) :=
  ⟨commitMessage_keysKnown w k cfg c s m phase inv.1 order facts,
    commitMessage_failClosed w k cfg c s m phase inv.2.1,
    commitMessage_bounded w k cfg c s m phase inv.2.2 facts⟩

/-- The invariant does not read the write counters. -/
theorem Inv.same {k : Crypto} {cfg : Config} {c d : State} (same : SameButWrite c d)
    (inv : Inv k cfg c) : Inv k cfg d := by
  rw [same]
  exact inv

theorem Inv.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : Inv k cfg d := by
  rw [abort.erased]
  exact Inv.erase k cfg c

theorem bump_epoch (t : Traffic) : (bump t).epoch = t.epoch := by
  unfold bump
  split <;> rfl

theorem Inv.bumpRead {k : Crypto} {cfg : Config} {c : State} (inv : Inv k cfg c) :
    Inv k cfg (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split
  · exact inv
  · obtain ⟨known, closed, bounded⟩ := inv
    refine ⟨?_, closed, bounded⟩
    unfold KeysKnown KeysKnownAt at *
    simpa only [bump_epoch] using known

theorem Inv.receiveHandshake {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {m : Body}
    {rest : Bytes} {effects : List Effect} (inv : Inv k cfg c)
    (received : ReceiveHandshake w k cfg c m rest d effects) : Inv k cfg d := by
  cases received
  rename_i order checked _
  exact inv.commit order (commitFacts_of_checks checked)

theorem Inv.consume {w : Codec} {k : Crypto} {cfg : Config} (framing : CodecFraming w)
    {c d : State} {bytes : Bytes} {effects : List Effect} (inv : Inv k cfg c)
    (consumed : Consume w k cfg c bytes d effects) : Inv k cfg d := by
  induction consumed with
  | empty c =>
    obtain ⟨known, closed, _, rest⟩ := inv
    exact ⟨known, closed, by simp, rest⟩
  | «prefix» c bytes _ incomplete =>
    obtain ⟨known, closed, _, rest⟩ := inv
    exact ⟨known, closed, framing.2.1 bytes incomplete, rest⟩
  | message _ _ _ _ _ _ _ _ _ received _ ih => exact ih (inv.receiveHandshake received)
  | malformed _ _ _ _ _ abort => exact Inv.abort abort
  | unknown _ _ _ _ _ abort => exact Inv.abort abort
  | rejected _ _ _ _ _ _ _ _ _ abort => exact Inv.abort abort
  | boundary _ _ _ _ _ _ _ _ _ abort => exact Inv.abort abort
  | optional _ _ _ _ _ _ _ _ _ abort => exact Inv.abort abort

theorem Inv.deliver {w : Codec} {k : Crypto} {cfg : Config} (framing : CodecFraming w)
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect} (inv : Inv k cfg c)
    (delivered : Deliver w k cfg c kind bytes d effects) : Inv k cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact inv.consume framing consumed
  case application => exact inv
  case canceledData => exact inv
  case closure =>
    obtain ⟨known, _, _, rest⟩ := inv
    exact ⟨known, fun _ => rfl, by simp, rest⟩
  case canceled => exact inv
  case fatal => exact Inv.erase k cfg c
  case rejected => exact Inv.abort (by assumption)

theorem Inv.bumpedRead {k : Crypto} {cfg : Config} {c : State} (inv : Inv k cfg c) :
    Inv k cfg { c with read := bump c.read } := by
  obtain ⟨known, closed, bounded⟩ := inv
  refine ⟨?_, closed, bounded⟩
  unfold KeysKnown KeysKnownAt at *
  simpa only [bump_epoch] using known

theorem Inv.receiveRecord {w : Codec} {k : Crypto} {cfg : Config} (framing : CodecFraming w)
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (inv : Inv k cfg c)
    (received : ReceiveRecord w k cfg c r d effects) : Inv k cfg d := by
  cases received
  case ccs => exact inv
  case plain =>
    rename_i delivered
    exact inv.deliver framing delivered
  case encrypted =>
    rename_i delivered
    exact Inv.deliver framing (Inv.bumpRead (c := { c with earlySkipEnded := true }) inv) delivered
  case badHeader => exact Inv.abort (by assumption)
  case badMac => exact Inv.abort (by assumption)
  case handshakeAlert =>
    rename_i delivered
    exact Inv.deliver framing inv.bumpedRead delivered
  case badHandshakeAlert => exact Inv.abort (by assumption)
  case badInner => exact Inv.abort (by assumption)
  case skip =>
    rename_i fits
    obtain ⟨known, closed, i, o, x, q, n, t, sd, sk, _⟩ := inv
    exact ⟨known, closed, i, o, x, q, n, t, sd, sk, fits⟩
  case skipExceeded => exact Inv.abort (by assumption)
  case exhausted => exact Inv.abort (by assumption)

theorem nextPhase_same {w : Codec} {c d : State} (same : SameButWrite c d) (s : Side)
    (m : Body) : nextPhase w d s m = nextPhase w c s m := by
  rw [same]
  rfl

theorem CommitFacts.same {k : Crypto} {cfg : Config} {c d : State} {m : Body}
    (same : SameButWrite c d) (facts : CommitFacts k cfg c m) : CommitFacts k cfg d m := by
  rw [same]
  exact facts

theorem Inv.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (inv : Inv k cfg c)
    (flight : LocalFlight w k cfg c messages d effects) : Inv k cfg d := by
  induction flight with
  | last _ _ _ order checked _ _ => exact inv.commit order (commitFacts_of_checks checked)
  | more _ _ _ _ _ _ _ order checked _ _ _ ih =>
    exact ih (inv.commit order (commitFacts_of_checks checked))

/-- Every engine step keeps the invariant. -/
theorem Inv.step {w : Codec} {k : Crypto} {cfg : Config} (framing : CodecFraming w)
    {c d : State} {input : Input} {effects : List Effect} (inv : Inv k cfg c)
    (step : Step w k cfg c input d effects) : Inv k cfg d := by
  cases step
  case receive =>
    rename_i received
    exact inv.receiveRecord framing received
  case malformedRecord => exact Inv.abort (by assumption)
  case ignored => exact inv
  case send =>
    rename_i sent _ _ _ _ order checked _ _ chunks
    have same := chunks.same
    exact Inv.commit (inv.same same) ((nextPhase_same same _ _).trans order)
      ((commitFacts_of_checks checked).same same)
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _
    have after := inv.localFlight flight
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact after.same same
  case abortNegotiation => exact Inv.abort (by assumption)
  case invalidSelectedBinder => exact Inv.abort (by assumption)
  case share =>
    rename_i group _ _ member
    obtain ⟨known, closed, i, o, x, q, n, t, distinct, groups, sk⟩ := inv
    refine ⟨known, closed, i, o, x, q, n, t, ?_, ?_, sk⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨(distinct.sublist (List.filter_sublist.map _)), by simp, ?_⟩
      intro a inKept b inNew
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at inNew
      subst inNew
      obtain ⟨p, kept, rfl⟩ := List.mem_map.mp inKept
      have differs := (List.mem_filter.mp kept).2
      simpa using differs
    · intro p inShares
      rcases List.mem_append.mp inShares with kept | new
      · exact groups p (List.mem_filter.mp kept).1
      · simp only [List.mem_singleton] at new
        subst new
        exact member
  case application =>
    rename_i record
    exact inv.same record.same
  case earlyApplication =>
    rename_i record
    have after := inv.same record.same
    exact after
  case ccs => exact inv
  case close =>
    rename_i record
    obtain ⟨known, closed, i, _, rest⟩ := inv.same record.same
    exact ⟨known, closed, i, rfl, rest⟩
  case cancel =>
    rename_i record
    have after := inv.same record.same
    exact after
  case cleanEnd => exact inv
  case truncatedEnd => exact Inv.erase k cfg c
  case transportFailure => exact Inv.erase k cfg c
  case internalFailure => exact Inv.abort (by assumption)
  case tick =>
    obtain ⟨known, closed, i, o, x, q, n, t, rest⟩ := inv
    exact ⟨known, closed, i, o, x, q, n, Nat.le_trans (List.length_filter_le _ _) t, rest⟩
  case exporter => exact inv
  case earlyExporter => exact inv

/-- Every reachable endpoint keeps the invariant, and its effect queue
holds at most `Config.outputLimit` effects. -/
theorem Reachable.inv {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg)
    {e : Endpoint} (reach : Reachable w k cfg e) :
    Inv k cfg e.connection ∧ e.output.length ≤ cfg.outputLimit := by
  have framing : CodecFraming w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  induction reach with
  | initial => exact ⟨Inv.start k cfg _, Nat.zero_le _⟩
  | step _ transition ih =>
    cases transition
    case input =>
      exact ⟨ih.1.step framing ‹Step _ _ _ _ _ _ _›, ‹_ ≤ cfg.outputLimit›⟩
    case drain =>
      exact ⟨ih.1, Nat.le_trans (Nat.le_succ _) ih.2⟩
    case empty => exact ih

end

end TlsEngine
