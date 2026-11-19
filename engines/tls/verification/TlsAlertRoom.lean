import TlsMachineFits
import TlsClientBudget
import TlsKeyStabilityWriteRun
import TlsClientFlight

/-! # Decision 1: the alert key always has a record left

RFC 8446 sections 5.5, 6.1 and 6.2. Under every protected key application
data leaves two records, a handshake record one, and an alert may take the
last (`recordReserve`). A cancel needs two records under the alert key and
otherwise sends close_notify alone (`Step.cancel`, `Step.cancelClose`).

`RoomInv` holds of every reachable state: while the write side is open and
the connection has not failed, every protected write key the state holds is
below its suite's record limit, and its suite is a configured one. So the
alert key has a record left (`reachable_alert_room`), a fatal alert from a
state with an open write side is never `Abort.exhausted`
(`reachable_abort_alert`), and the two cancel constructors never both apply
(`Step.cancel_exclusive`). -/

namespace TlsEngine

noncomputable section

variable {w : Codec} {k : Crypto} {cfg : Config}

/-! ## The invariant -/

/-- The write keys a state holds, their suites and their room. -/
def RoomInv (k : Crypto) (cfg : Config) (c : State) : Prop :=
  (PastHello c → c.suite ∈ cfg.suites) ∧
  (∀ t, c.earlyWrite = some t → cfg.side = .client ∧ c.earlySuite ∈ cfg.suites) ∧
  (c.writeClosed = false → c.failed = false →
    (c.write.epoch ≠ .plaintext → ∀ info, k.suite c.suite = some info →
      c.write.sequence < info.recordLimit) ∧
    (∀ t, c.earlyWrite = some t → ∀ info, k.suite c.earlySuite = some info →
      t.sequence < info.recordLimit))

theorem RoomInv.start (k : Crypto) (cfg : Config) (now : Nat) :
    RoomInv k cfg ({ nowMs := now } : State) := by
  refine ⟨fun past => (past (Or.inl rfl)).elim, ?_, ?_⟩
  · intro t h; simp at h
  · intro _ _; exact ⟨fun h => (h rfl).elim, fun t h => by simp at h⟩

theorem RoomInv.erase (c : State) : RoomInv k cfg (erase c) := by
  refine ⟨fun past => (past (Or.inl rfl)).elim, ?_, fun _ failed => ?_⟩
  · intro t h; simp [TlsEngine.erase] at h
  cases failed

theorem RoomInv.abort {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) : RoomInv k cfg d := by
  rw [abort.erased]
  exact RoomInv.erase c

/-! ## One committed message -/

section Commit

variable {c : State} {s : Side} {m : Body} {p : Phase}

/-- The write key after a committed message: the one before with its suite,
or a new key at sequence 0, under the old suite or the ServerHello's. -/
theorem commit_write_room :
    ((commitMessage w k cfg c s m p).write = c.write ∧
      (commitMessage w k cfg c s m p).suite = c.suite) ∨
    ((commitMessage w k cfg c s m p).write.sequence = 0 ∧
      ((commitMessage w k cfg c s m p).suite = c.suite ∨
        ∃ sh info, m = .serverHello sh ∧ k.suite sh.cipherSuite = some info ∧
          (commitMessage w k cfg c s m p).suite = sh.cipherSuite)) := by
  rw [commitMessage_proj State.write (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.suite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m
  case serverHello sh =>
    simp only [applyMessage]
    by_cases retry : sh.random = w.retryRandom
    · left; simp [retry]
    · simp only [retry, ↓reduceIte]
      unfold installHandshake
      cases hs : k.suite sh.cipherSuite with
      | none => left; exact ⟨rfl, rfl⟩
      | some info => right; exact ⟨rfl, Or.inr ⟨sh, info, rfl, hs, rfl⟩⟩
  case finished v =>
    simp only [applyMessage]
    (repeat' split) <;> simp [installApplication, setTraffic] <;> split <;> simp
  case keyUpdate r =>
    simp only [applyMessage, setTraffic]
    split <;> simp
  case clientHello ch =>
    left; simp only [applyMessage, installEarly]; (repeat' split) <;> simp
  case certificate cert =>
    left; simp only [applyMessage]; (repeat' split) <;> simp
  all_goals (left; simp only [applyMessage]; try ((repeat' split) <;> simp))

/-- The early write key after a committed message: the one before with its
suite, or a new key at sequence 0 of a client's first ClientHello. -/
theorem commit_earlyWrite_room {t : Traffic}
    (h : (commitMessage w k cfg c s m p).earlyWrite = some t) :
    (c.earlyWrite = some t ∧ (commitMessage w k cfg c s m p).earlySuite = c.earlySuite) ∨
    (∃ ch q, m = .clientHello ch ∧ earlyPsk w cfg ch = some q ∧ Has ch.exts 42 ∧
      cfg.side = .client ∧ t.sequence = 0 ∧
      (commitMessage w k cfg c s m p).earlySuite = q.suite) := by
  rw [commitMessage_proj State.earlyWrite (fun _ _ => rfl) (fun _ _ _ => rfl)] at h
  rw [commitMessage_proj State.earlySuite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m
  case clientHello ch =>
    simp only [applyMessage] at h ⊢
    by_cases r : c.retry.isSome = true
    · simp only [r, ↓reduceIte] at h ⊢
      left; exact ⟨h, trivial⟩
    · simp only [r, Bool.false_eq_true, ↓reduceIte] at h ⊢
      unfold installEarly at h ⊢
      cases hq : earlyPsk w cfg ch with
      | none => simp only [hq] at h ⊢; left; exact ⟨h, trivial⟩
      | some q =>
        simp only [hq] at h ⊢
        split at h
        · rename_i cond
          right
          simp only [Option.some.injEq] at h
          exact ⟨ch, q, rfl, hq, cond.2, cond.1, by rw [← h], rfl⟩
        · cases h
  case serverHello sh =>
    left; simp only [applyMessage] at h ⊢
    by_cases r : sh.random = w.retryRandom
    · simp [r] at h
    · simp only [r, ↓reduceIte] at h ⊢
      unfold installHandshake at h ⊢
      split <;> simp_all
  case endOfEarlyData => simp [applyMessage] at h
  all_goals
    left
    simp only [applyMessage, installApplication, setTraffic, startResponse] at h ⊢
    (repeat' split) <;> simp_all

set_option maxHeartbeats 4000000 in
/-- RFC 8446 sections 4.1.3 and 4.1.4: a commit leaves the phases before the
ServerHello only by a ServerHello that is not a HelloRetryRequest. -/
theorem nextPhase_leaves_early (order : nextPhase w c s m = some p) (early : EarlyPhase c.phase)
    (later : ¬ EarlyPhase p) : ∃ sh, m = .serverHello sh ∧ sh.random ≠ w.retryRandom := by
  simp only [EarlyPhase] at early later
  cases m <;> cases s <;> rcases early with h | h | h <;> simp [nextPhase, h] at order <;>
    (try (obtain ⟨_, _, rfl⟩ := order)) <;> simp_all

/-- A real ServerHello sets the suite it names (section 7.1). -/
theorem commit_serverHello_suite {sh : ServerHello} {info : SuiteInfo} (retry : sh.random ≠ w.retryRandom)
    (known : k.suite sh.cipherSuite = some info) :
    (commitMessage w k cfg c s (.serverHello sh) p).suite = sh.cipherSuite := by
  rw [commitR_suite]
  simp only [applyMessage, retry, ↓reduceIte]
  unfold installHandshake
  rw [known]

/-- What a commit needs to keep `RoomInv`: a real ServerHello names a
configured suite, and an early key's PSK suite is configured. -/
def SuiteFacts (w : Codec) (cfg : Config) (m : Body) : Prop :=
  (∀ sh, m = .serverHello sh → sh.random ≠ w.retryRandom → sh.cipherSuite ∈ cfg.suites) ∧
  (∀ ch q, m = .clientHello ch → earlyPsk w cfg ch = some q → Has ch.exts 42 →
    cfg.side = .client → q.suite ∈ cfg.suites)

/-- One committed message keeps `RoomInv`: kept keys keep their suite and
counter, and a new key starts at sequence 0 under a configured suite. -/
theorem RoomInv.commit (supported : Supported w k cfg) (h : RoomInv k cfg c)
    (shape : WriteShape cfg c) (order : nextPhase w c s m = some p)
    (known : CommitFacts k cfg c m) (facts : SuiteFacts w cfg m) :
    RoomInv k cfg (commitMessage w k cfg c s m p) := by
  obtain ⟨s1, s2, room⟩ := h
  have shapeD := commitW_shape (k := k) order shape
  have positive : ∀ x ∈ cfg.suites, ∀ info, k.suite x = some info → 0 < info.recordLimit :=
    fun x member info found => by
      have := (supported.limits member found).1
      unfold handshakeRecords at this
      omega
  have suiteD : PastHello (commitMessage w k cfg c s m p) →
      (commitMessage w k cfg c s m p).suite ∈ cfg.suites := by
    intro pastD
    by_cases past : PastHello c
    · rw [(commitW_main order past shape).2.1]; exact s1 past
    · have early : EarlyPhase c.phase := Classical.not_not.mp past
      obtain ⟨sh, rfl, retry⟩ := nextPhase_leaves_early order early pastD
      obtain ⟨info, found⟩ := Option.isSome_iff_exists.mp (known.1 sh rfl)
      rw [commit_serverHello_suite retry found]
      exact facts.1 sh rfl retry
  refine ⟨suiteD, ?_, ?_⟩
  · intro t ht
    rcases commit_earlyWrite_room ht with ⟨old, same⟩ | ⟨ch, q, rfl, hq, has, client, _, suite⟩
    · rw [same]; exact s2 t old
    · rw [suite]; exact ⟨client, facts.2 ch q rfl hq has client⟩
  · intro closed running
    rw [commit_writeClosed] at closed
    rw [commit_failed] at running
    obtain ⟨wr, er⟩ := room closed running
    refine ⟨?_, ?_⟩
    · intro protected_ info found
      rcases commit_write_room (w := w) (k := k) (cfg := cfg) (c := c) (s := s) (m := m) (p := p) with
        ⟨same, suite⟩ | ⟨zero, _⟩
      · rw [same] at protected_ ⊢
        rw [suite] at found
        exact wr protected_ info found
      · rw [zero]
        exact positive _ (suiteD (shapeD.2.2.2.2.2.2 protected_)) info found
    · intro t ht info found
      rcases commit_earlyWrite_room ht with ⟨old, same⟩ | ⟨ch, q, rfl, hq, has, client, zero, suite⟩
      · rw [same] at found; exact er t old info found
      · rw [zero]
        rw [suite] at found
        exact positive _ (facts.2 ch q rfl hq has client) info found

end Commit

/-! ## Records -/

/-- Counter moves keep the suites and the flags. -/
theorem RoomInv.same {c d : State} (h : RoomInv k cfg c) (same : SameButWrite c d)
    (early : ∀ t, d.earlyWrite = some t → ∃ u, c.earlyWrite = some u)
    (room : c.writeClosed = false → c.failed = false →
      (d.write.epoch ≠ .plaintext → ∀ info, k.suite c.suite = some info →
        d.write.sequence < info.recordLimit) ∧
      (∀ t, d.earlyWrite = some t → ∀ info, k.suite c.earlySuite = some info →
        t.sequence < info.recordLimit)) :
    RoomInv k cfg d := by
  obtain ⟨s1, s2, _⟩ := h
  rw [same]
  refine ⟨s1, fun t ht => ?_, room⟩
  obtain ⟨u, hu⟩ := early t ht
  exact s2 u hu

/-- Section 5.5: a protected record leaves `recordReserve kind` records under
its key; an alert of a cancel leaves one more (`AlertRoom k cfg c 2`). So the
key it bumps stays below its limit. -/
theorem RoomInv.sendRecord {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (h : RoomInv k cfg c) (shape : WriteShape cfg c) (sent : SendRecord w k cfg c kind bytes d wire)
    (alert : kind = 21 → AlertRoom k cfg c 2) : RoomInv k cfg d := by
  cases sent with
  | plain => exact h
  | encrypted _ info _ found protected_ _ _ reserve =>
    have room : (recordTraffic cfg c kind).sequence + 1 < info.recordLimit := by
      by_cases a : kind = 21
      · subst a
        rcases alert rfl with plain | ⟨info', found', two⟩
        · exact absurd plain protected_
        · rw [found] at found'
          cases found'
          omega
      · have : 1 ≤ recordReserve kind := by unfold recordReserve; simp [a]; split <;> omega
        omega
    have roomC := h.2.2
    have earlyEpoch := shape.1
    have writeEpoch := shape.2.1
    rcases bumpWrite_shape cfg c kind with ⟨t, ht, rt, eq⟩ | ⟨rt, eq⟩
    · refine h.same (sameButWrite_bumpWrite cfg c kind) (fun _ _ => ⟨t, ht⟩) ?_
      intro closed running
      obtain ⟨wr, _⟩ := roomC closed running
      refine ⟨fun p info' f => by rw [eq] at p ⊢; exact wr p info' f, fun t' ht' info' f => ?_⟩
      rw [eq] at ht'
      simp only [Option.some.injEq] at ht'
      subst ht'
      have te : t.epoch = .early := earlyEpoch t ht
      rw [rt] at found protected_ room
      have suite : trafficSuite c t = c.earlySuite := by simp [trafficSuite, te]
      rw [suite, f] at found
      cases found
      rw [bump_sequence _ protected_]
      exact room
    · refine h.same (sameButWrite_bumpWrite cfg c kind)
        (fun t ht => by rw [eq] at ht; exact ⟨t, ht⟩) ?_
      intro closed running
      obtain ⟨_, er⟩ := roomC closed running
      refine ⟨fun p info' f => ?_, fun t ht => by rw [eq] at ht; exact er t ht⟩
      rw [rt] at found protected_ room
      have suite : trafficSuite c c.write = c.suite := by simp [trafficSuite, writeEpoch]
      rw [suite, f] at found
      cases found
      rw [eq]
      show (bump c.write).sequence < _
      rw [bump_sequence _ protected_]
      exact room

theorem RoomInv.sendChunks {c d : State} {bytes : Bytes} {effects : List Effect}
    (h : RoomInv k cfg c) (shape : WriteShape cfg c) (sent : SendChunks w k cfg c bytes d effects) :
    RoomInv k cfg d ∧ WriteShape cfg d := by
  induction sent with
  | done => exact ⟨h, shape⟩
  | more _ _ _ _ _ _ _ _ record _ ih =>
    exact ih (h.sendRecord shape record (fun h22 => absurd h22 (by decide)))
      ((record.writeLike.move False).shape shape)

/-! ## With the write shape and the client's record shape -/

/-- `RoomInv` with the two shapes its proof reads: `WriteShape` (the epochs
of the write keys and the phase of a protected one) and the client's
`RecordsShape` (its hello offers configured suites). -/
def RoomAll (k : Crypto) (cfg : Config) (c : State) : Prop :=
  RoomInv k cfg c ∧ WriteShape cfg c ∧ RecordsShape cfg c

theorem writeShape_erase (c : State) : WriteShape cfg (erase c) := by
  simp [WriteShape, TlsEngine.erase, IsApp]

theorem RoomAll.erase (c : State) : RoomAll k cfg (erase c) :=
  ⟨RoomInv.erase c, writeShape_erase c, RecordsShape.erase cfg c⟩

theorem RoomAll.abort {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) : RoomAll k cfg d := by
  rw [abort.erased]
  exact RoomAll.erase c

theorem nextPhase_client_serverHello {c : State} {sh : ServerHello} :
    nextPhase w c .client (.serverHello sh) = none := by
  cases h : c.phase <;> simp [nextPhase, h]

theorem nextPhase_server_clientHello {c : State} {ch : ClientHello} :
    nextPhase w c .server (.clientHello ch) = none := by
  cases h : c.phase <;> simp [nextPhase, h]

/-- An own message: a ServerHello is sent with a configured suite
(`SentServerHello`), and an early_data offer with a configured PSK suite. -/
theorem suiteFacts_own {c : State} {m : Body} (checked : Good (handshakeChecks w k cfg c cfg.side m))
    (sender : SenderChecks w k cfg c.nowMs c cfg.side m) : SuiteFacts w cfg m := by
  refine ⟨?_, fun ch q hm hq has _ => ?_⟩
  · rintro sh rfl _
    exact sender.1.2.1
  · subst hm
    exact ((shapeFacts_of_checks checked (fun _ => sender)).2 rfl ch rfl).2 has q hq

/-- A peer message: a client receives a ServerHello whose suite its own
hello offered, from configured suites; nothing else installs a key. -/
theorem suiteFacts_peer {c : State} {m : Body} {p : Phase} (shape : RecordsShape cfg c)
    (order : nextPhase w c cfg.side.peer m = some p)
    (checked : Good (handshakeChecks w k cfg c cfg.side.peer m)) : SuiteFacts w cfg m := by
  refine ⟨?_, fun ch q hm _ _ client => ?_⟩
  · rintro sh rfl _
    cases side : cfg.side
    · obtain ⟨offered, _⟩ := shape side
      have inHello := (shapeFacts_of_checks checked (fun own => absurd own (Side.peer_ne _))).1 sh rfl
      unfold helloOf at inHello
      cases hh : c.hello with
      | none => rw [hh] at inHello; simp at inHello
      | some ch => rw [hh] at inHello; exact offered ch hh _ inHello
    · rw [side] at order
      simp [Side.peer, nextPhase_client_serverHello] at order
  · subst hm
    rw [client] at order
    simp [Side.peer, nextPhase_server_clientHello] at order

theorem RoomAll.commit {c : State} {s : Side} {m : Body} {p : Phase} (supported : Supported w k cfg)
    (h : RoomAll k cfg c) (order : nextPhase w c s m = some p)
    (checked : Good (handshakeChecks w k cfg c s m)) (sender : s = cfg.side → SenderChecks w k cfg c.nowMs c s m)
    (facts : SuiteFacts w cfg m) : RoomAll k cfg (commitMessage w k cfg c s m p) :=
  ⟨h.1.commit supported h.2.1 order (commitFacts_of_checks checked) facts,
    commitW_shape order h.2.1, h.2.2.commit order (shapeFactsK_of_checks checked sender)⟩

theorem RoomAll.localFlight {c d : State} {messages : List Body} {effects : List Effect}
    (supported : Supported w k cfg) (h : RoomAll k cfg c)
    (flight : LocalFlight w k cfg c messages d effects) : RoomAll k cfg d := by
  induction flight with
  | last _ _ _ order checked sender _ =>
    exact h.commit supported order checked (fun _ => sender) (suiteFacts_own checked sender)
  | more _ _ _ _ _ _ _ order checked sender _ _ ih =>
    exact ih (h.commit supported order checked (fun _ => sender) (suiteFacts_own checked sender))

theorem RoomAll.consume {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat}
    (supported : Supported w k cfg) (h : RoomAll k cfg c)
    (consumed : Consume w k cfg c bytes d effects work) : RoomAll k cfg d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    have checked := ‹Good (handshakeChecks _ _ _ _ _ _)›
    have order := ‹nextPhase _ _ _ _ = some _›
    exact ih (h.commit supported order checked (fun own => absurd own (Side.peer_ne _))
      (suiteFacts_peer h.2.2 order checked))
  | malformed _ _ _ _ _ _ _ _ abort => exact RoomAll.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact RoomAll.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact RoomAll.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact RoomAll.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact RoomAll.abort abort

/-- Reading moves only read keys. -/
theorem RoomAll.read {c d : State} (h : RoomAll k cfg c) (fields : d = { c with
    read := d.read, earlyRead := d.earlyRead, earlySkipEnded := d.earlySkipEnded }) :
    RoomAll k cfg d := by
  obtain ⟨⟨s1, s2, room⟩, shape, rshape⟩ := h
  rw [fields]
  exact ⟨⟨s1, s2, room⟩, shape, rshape⟩

theorem RoomAll.deliver {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (supported : Supported w k cfg) (h : RoomAll k cfg c)
    (delivered : Deliver w k cfg c kind bytes d effects) : RoomAll k cfg d := by
  cases delivered
  case handshake => exact h.consume supported ‹_›
  case fatal => exact RoomAll.erase c
  case rejected => exact RoomAll.abort ‹_›
  case canceledRejected => exact RoomAll.abort ‹_›
  all_goals exact h

theorem RoomAll.bumpRead {c : State} (h : RoomAll k cfg c) : RoomAll k cfg (TlsEngine.bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

theorem RoomAll.receiveRecord {c d : State} {r : TLSPlaintext} {effects : List Effect}
    (supported : Supported w k cfg) (h : RoomAll k cfg c)
    (received : ReceiveRecord w k cfg c r d effects) : RoomAll k cfg d := by
  cases received
  case plain => exact h.deliver supported ‹_›
  case encrypted =>
    have hs : RoomAll k cfg { c with earlySkipEnded := true } := h
    exact hs.bumpRead.deliver supported ‹_›
  case badHeader => exact RoomAll.abort ‹_›
  case badMac => exact RoomAll.abort ‹_›
  case badInner => exact RoomAll.abort ‹_›
  case skipExceeded => exact RoomAll.abort ‹_›
  case exhausted => exact RoomAll.abort ‹_›
  all_goals exact h

theorem LocalFlight.writeClosed {c d : State} {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) : d.writeClosed = c.writeClosed := by
  induction flight with
  | last => exact commit_writeClosed ..
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih.trans (commit_writeClosed ..)

/-- Sections 5.1 and 5.3: a flight keeps its planned keys, or, under a key
it did not change, the counters its records moved. -/
theorem RoomAll.sentFlight {c planned sent : State} {messages : List Body}
    {semantic wire : List Effect} {bytes : Bytes} (supported : Supported w k cfg)
    (h : RoomAll k cfg c) (running : c.failed = false)
    (flight : LocalFlight w k cfg c messages planned semantic)
    (chunks : SendChunks w k cfg c bytes sent wire) :
    RoomAll k cfg (sentFlight c planned sent) := by
  have hp := h.localFlight supported flight
  obtain ⟨hs, _⟩ := h.1.sendChunks h.2.1 chunks
  obtain ⟨obs, flightL⟩ := flight.label
  have mv := flightL.writeMove running
  obtain ⟨⟨p1, p2, proom⟩, _, _⟩ := hp
  obtain ⟨_, _, sroom⟩ := hs
  have sameS := chunks.same
  have move := chunks.counters
  refine ⟨⟨p1, fun t ht => ?_, fun closed failed => ?_⟩,
    (WriteMove.sentFlight mv chunks.writeLike running).shape h.2.1,
    RecordsShape.flightSent h.2.2 (h.localFlight supported flight).2.2 move⟩
  · unfold TlsEngine.sentFlight at ht
    dsimp only at ht
    split at ht
    · rename_i plannedSome
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp plannedSome
      exact p2 u hu
    · cases ht
  · have closedP : planned.writeClosed = false := closed
    have failedP : planned.failed = false := failed
    have closedC : c.writeClosed = false := by rw [← flight.writeClosed]; exact closedP
    have closedS : sent.writeClosed = false := by
      have := sameS; unfold SameButWrite at this; rw [this]; exact closedC
    have failedS : sent.failed = false := by rw [chunks.failed]; exact running
    obtain ⟨pw, pe⟩ := proom closedP failedP
    obtain ⟨sw, se⟩ := sroom closedS failedS
    refine ⟨?_, ?_⟩
    · have wEq : (TlsEngine.sentFlight c planned sent).write =
          if planned.write.epoch = c.write.epoch then sent.write else planned.write := rfl
      have sEq : (TlsEngine.sentFlight c planned sent).suite = planned.suite := rfl
      rw [wEq, sEq]
      split
      · rename_i epochs
        intro protected_ info found
        have protC : c.write.epoch ≠ .plaintext := by rw [← move.2.1]; exact protected_
        have past : PastHello c := h.2.1.2.2.2.2.2.2 protC
        have suite : planned.suite = c.suite := (mv.main h.2.1 past).2.1
        have suiteS : sent.suite = c.suite := by
          have := sameS; unfold SameButWrite at this; rw [this]
        rw [suite, ← suiteS] at found
        exact sw protected_ info found
      · exact pw
    · intro t ht info found
      unfold TlsEngine.sentFlight at ht
      dsimp only at ht
      split at ht
      · rename_i plannedSome
        split at ht
        · rename_i cSome
          -- section 4.5: a client holding an early write key sends EndOfEarlyData
          -- alone, which drops the key, so the planned state has none.
          exfalso
          obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp cSome
          have client := (h.1.2.1 u hu).1
          obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil flight.ne_nil
          obtain ⟨q, order⟩ := flight.head_order
          have eoed := own_early_eoed h.2.2 client cSome (by rw [← client]; exact order)
          subst eoed
          obtain ⟨q', _, _, eq⟩ := flight.boundary_head rfl
          have cleared := commit_earlyWrite_cleared (w := w) (k := k) (cfg := cfg) (c := c)
            (s := cfg.side) (p := q') (m := .endOfEarlyData) (Or.inr (Or.inl rfl))
          rw [eq, cleared] at plannedSome
          cases plannedSome
        · exact pe t ht info found
      · cases ht

theorem RoomAll.emit {d d' : State} {effects emitted : List Effect} (h : RoomAll k cfg d)
    (emit : Emit d effects d' emitted) : RoomAll k cfg d' := by
  cases emit
  · exact h
  · exact h

/-- One record: the room it leaves, the write shape and the client's record
shape all survive it. -/
theorem RoomAll.sendRecord {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (h : RoomAll k cfg c) (sent : SendRecord w k cfg c kind bytes d wire)
    (alert : kind = 21 → AlertRoom k cfg c 2) : RoomAll k cfg d :=
  ⟨h.1.sendRecord h.2.1 sent alert, (sent.writeLike.move False).shape h.2.1, h.2.2.move sent.counters⟩

/-- Section 6.1: after close_notify the write side is closed, so the room
of its keys no longer matters. -/
theorem RoomAll.closeWrite {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (h : RoomAll k cfg c) (sent : SendRecord w k cfg c kind bytes d wire) (canceled : Bool) :
    RoomAll k cfg { d with writeCanceled := canceled, writeClosed := true } := by
  obtain ⟨⟨s1, s2, _⟩, shape, rshape⟩ := h
  have same := sent.same
  have move := sent.counters
  refine ⟨⟨?_, fun t ht => ?_, fun closed => by cases closed⟩,
    (show WriteShape cfg d from (sent.writeLike.move False).shape shape),
    (show RecordsShape cfg d from rshape.move move)⟩
  · unfold SameButWrite at same
    rw [same]; exact s1
  · obtain ⟨u, hu, _⟩ := move.2.2.1 t ht
    unfold SameButWrite at same
    have : d.earlySuite = c.earlySuite := by rw [same]
    show cfg.side = .client ∧ d.earlySuite ∈ cfg.suites
    rw [this]
    exact s2 u hu

/-! ## Every step -/

theorem RoomAll.step {c d : State} {input : Input} {effects : List Effect}
    (supported : Supported w k cfg) (h : RoomAll k cfg c) (step : Step w k cfg c input d effects) :
    RoomAll k cfg d := by
  cases step
  case receive => exact h.receiveRecord supported ‹_›
  case malformedRecord => exact RoomAll.abort ‹_›
  case send sent m phase _ _ _ _ _ _ _ _ chunks _ _ emit =>
    obtain ⟨room, shape⟩ := h.1.sendChunks h.2.1 chunks
    have same := chunks.same
    have hs : RoomAll k cfg sent := ⟨room, shape, h.2.2.move chunks.counters⟩
    unfold SameButWrite at same
    have order' : nextPhase w sent cfg.side m = some phase := by
      rw [same]; exact ‹nextPhase w c cfg.side m = some phase›
    have checked' : Good (handshakeChecks w k cfg sent cfg.side m) := by
      rw [same]; exact ‹Good (handshakeChecks w k cfg c cfg.side m)›
    have sender' : SenderChecks w k cfg sent.nowMs sent cfg.side m := by
      rw [same]; exact ‹SenderChecks w k cfg c.nowMs c cfg.side m›
    exact (hs.commit supported order' checked' (fun _ => sender')
      (suiteFacts_own checked' sender')).emit emit
  case sendFlight =>
    exact (h.sentFlight supported ‹_› ‹LocalFlight _ _ _ _ _ _ _› ‹SendChunks _ _ _ _ _ _ _›).emit
      ‹Emit _ _ _ _›
  case abortNegotiation => exact RoomAll.abort ‹_›
  case invalidSelectedBinder => exact RoomAll.abort ‹_›
  case invalidSelectedBinderFlight => exact RoomAll.abort ‹_›
  case application =>
    exact h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _› (fun k21 => absurd k21 (by decide))
  case earlyApplication _ _ _ _ _ _ _ record _ =>
    have after := h.sendRecord record (fun k21 => absurd k21 (by decide))
    exact after
  case close d _ _ _ record _ =>
    exact h.closeWrite record d.writeCanceled
  case cancelClose => exact h.closeWrite ‹SendRecord _ _ _ _ _ _ _ _› true
  case cancel _ _ _ _ _ room record _ =>
    have after := h.sendRecord record (fun _ => room)
    exact after
  case truncatedEnd => exact RoomAll.erase c
  case transportFailure => exact RoomAll.erase c
  case internalFailure => exact RoomAll.abort ‹_›
  all_goals exact h

theorem reachable_roomAll {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) : RoomAll k cfg e.connection := by
  induction reach with
  | initial =>
    exact ⟨RoomInv.start k cfg _, by simp [WriteShape, IsApp, initial], RecordsShape.start cfg _⟩
  | step _ transition ih =>
    cases transition with
    | input c d pending effects value step _ => exact ih.step supported step
    | drain => exact ih
    | empty => exact ih

/-! ## The top theorems -/

/-- The alert key's suite is a configured one when the key is protected, on
any state with the room invariant. -/
theorem RoomAll.alert_suite {c : State} (h : RoomAll k cfg c)
    (protected_ : (recordTraffic cfg c 21).epoch ≠ .plaintext) :
    trafficSuite c (recordTraffic cfg c 21) ∈ cfg.suites := by
  obtain ⟨⟨s1, s2, _⟩, shape, _⟩ := h
  rcases bumpWrite_shape cfg c 21 with ⟨t, ht, rt, _⟩ | ⟨rt, _⟩
  · rw [rt]; simp only [trafficSuite, shape.1 t ht, ↓reduceIte]; exact (s2 t ht).2
  · rw [rt] at protected_ ⊢
    simp only [trafficSuite, shape.2.1, ↓reduceIte]
    exact s1 (shape.2.2.2.2.2.2 protected_)

/-- RFC 8446 sections 5.5, 6.1 and 6.2: on any state with the room invariant
whose write side is open and which has not failed, the alert key has a
record left. -/
theorem RoomAll.alert_room {c : State} (supported : Supported w k cfg) (h : RoomAll k cfg c)
    (running : c.failed = false) (open_ : c.writeClosed = false) : AlertRoom k cfg c 1 := by
  obtain ⟨⟨s1, s2, room⟩, shape, _⟩ := h
  obtain ⟨wr, er⟩ := room open_ running
  by_cases plain : (recordTraffic cfg c 21).epoch = .plaintext
  · exact Or.inl plain
  right
  rcases bumpWrite_shape cfg c 21 with ⟨t, ht, rt, _⟩ | ⟨rt, _⟩
  · obtain ⟨_, member⟩ := s2 t ht
    obtain ⟨info, found, _⟩ := supported.2.2.2.2.2.2.2.2.2.2.1 _ member
    have suite : trafficSuite c t = c.earlySuite := by
      simp [trafficSuite, shape.1 t ht]
    refine ⟨info, by rw [rt, suite]; exact found, ?_⟩
    have := er t ht info found
    rw [rt]
    omega
  · rw [rt] at plain ⊢
    have member := s1 (shape.2.2.2.2.2.2 plain)
    obtain ⟨info, found, _⟩ := supported.2.2.2.2.2.2.2.2.2.2.1 _ member
    have suite : trafficSuite c c.write = c.suite := by
      simp [trafficSuite, shape.2.1]
    refine ⟨info, by rw [suite]; exact found, ?_⟩
    have := wr plain info found
    omega

/-- RFC 8446 sections 5.5, 6.1 and 6.2: on a reachable endpoint whose write
side is open and which has not failed, the alert key has a record left. -/
theorem reachable_alert_room {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) (running : e.connection.failed = false)
    (open_ : e.connection.writeClosed = false) : AlertRoom k cfg e.connection 1 :=
  (reachable_roomAll supported reach).alert_room supported running open_

/-- Sections 5.3, 5.5 and 6.2: on a state with the room invariant whose
write side is open and which has not failed, a fatal alert is sealed under
the alert key when no sealed record is held, and is not sent when one is
(decision 5). `Abort.exhausted` is never taken. -/
theorem RoomAll.abort_cases {c : State} (supported : Supported w k cfg) (h : RoomAll k cfg c)
    (running : c.failed = false) (open_ : c.writeClosed = false) {a : UInt8} {d : State}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) :
    (c.outgoing.any Effect.isWire = false ∧ ∃ sealed wire,
      SendRecord w k cfg { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩) sealed wire ∧
      effects = [.wire wire, .log a, .failed a, .closeWrite]) ∨
    (c.outgoing.any Effect.isWire = true ∧ effects = [.log a, .failed a, .closeWrite]) := by
  cases abort with
  | alert sealed _ wire _ nothing record => exact Or.inl ⟨nothing, sealed, wire, record, rfl⟩
  | held _ _ heldWire => exact Or.inr ⟨heldWire, rfl⟩
  | closed _ closed => rw [open_] at closed; cases closed
  | exhausted _ _ protected_ spent =>
    rcases h.alert_room supported running open_ with plain | ⟨info, found, room⟩
    · exact absurd plain protected_
    · exfalso
      rcases spent with big | over
      · have := (supported.limits (h.alert_suite protected_) found).2
        omega
      · have := over info found
        omega

/-- Section 6.1: a cancel sends user_canceled exactly when the alert key has
two records left, and then keeps the write side open; otherwise it sends
close_notify alone and closes it. So the two constructors never both apply. -/
theorem Step.cancel_cases {c d : State} {effects : List Effect}
    (step : Step w k cfg c .cancel d effects) :
    (AlertRoom k cfg c 2 ∧ ∃ d' wire, SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 90⟩) d' wire ∧
      d = { d' with writeCanceled := true } ∧ effects = [.wire wire]) ∨
    (¬ AlertRoom k cfg c 2 ∧ ∃ d' wire, SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d' wire ∧
      d = { d' with writeCanceled := true, writeClosed := true } ∧
      effects = [.wire wire, .closeWrite]) := by
  cases step with
  | cancel d' wire _ _ _ room record _ => exact Or.inl ⟨room, d', wire, record, rfl, rfl⟩
  | cancelClose d' wire _ _ _ room record _ => exact Or.inr ⟨room, d', wire, record, rfl, rfl⟩

/-- Two cancels from the same state take the same branch: they agree on
whether the write side closes and on the number of effects. -/
theorem Step.cancel_exclusive {c d d' : State} {effects effects' : List Effect}
    (first : Step w k cfg c .cancel d effects) (second : Step w k cfg c .cancel d' effects') :
    d.writeClosed = d'.writeClosed ∧ effects.length = effects'.length := by
  rcases first.cancel_cases with ⟨room, d1, _, r1, rfl, rfl⟩ | ⟨room, _, _, _, rfl, rfl⟩ <;>
    rcases second.cancel_cases with ⟨room', d2, _, r2, rfl, rfl⟩ | ⟨room', _, _, _, rfl, rfl⟩
  · have s1 := r1.same
    have s2 := r2.same
    unfold SameButWrite at s1 s2
    refine ⟨?_, rfl⟩
    show d1.writeClosed = d2.writeClosed
    rw [s1, s2]
  all_goals first | exact ⟨rfl, rfl⟩ | exact absurd room room' | exact absurd room' room

/-- Sections 5.3 and 6.2: a fatal alert from a reachable endpoint whose write
side is open is sent on the wire when no sealed record is held, and is not
sent when one is (decision 5); the key is never spent (`Abort.exhausted` is
never taken). -/
theorem reachable_abort_alert {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) (running : e.connection.failed = false)
    (open_ : e.connection.writeClosed = false) {a : UInt8} {d : State} {effects : List Effect}
    (abort : Abort w k cfg e.connection a d effects) :
    (e.connection.outgoing.any Effect.isWire = false ∧
      ∃ wire, effects = [.wire wire, .log a, .failed a, .closeWrite]) ∨
    (e.connection.outgoing.any Effect.isWire = true ∧
      effects = [.log a, .failed a, .closeWrite]) := by
  rcases (reachable_roomAll supported reach).abort_cases supported running open_ abort with
    ⟨nothing, _, wire, _, shape⟩ | held
  · exact Or.inl ⟨nothing, wire, shape⟩
  · exact Or.inr held

/-! ## Closing and canceling are always possible -/

/-- The alert key's suite is a configured one when the key is protected. -/
theorem reachable_alert_suite {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) (protected_ : (recordTraffic cfg e.connection 21).epoch ≠ .plaintext) :
    trafficSuite e.connection (recordTraffic cfg e.connection 21) ∈ cfg.suites :=
  (reachable_roomAll supported reach).alert_suite protected_

/-- Sections 5.2 and 6: a warning alert has a record on a reachable endpoint
that has not failed and whose write side is open, sealed with zero padding
under the alert key. -/
theorem reachable_alert_record {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) (running : e.connection.failed = false)
    (open_ : e.connection.writeClosed = false) (alert : Tls.AlertMsg) :
    ∃ d wire, SendRecord w k cfg e.connection 21 (Tls.alertG.enc alert) d wire := by
  have two : (Tls.alertG.enc alert).length = 2 := rfl
  have content : SendContentOk 21 (Tls.alertG.enc alert) := by simp [SendContentOk, two]
  by_cases plain : (recordTraffic cfg e.connection 21).epoch = .plaintext
  · exact ⟨_, _, SendRecord.plain _ 21 _ 0x0303 plain (by decide) (by omega) (Or.inl rfl) content⟩
  rcases reachable_alert_room supported reach running open_ with plain' | ⟨info, found, room⟩
  · exact absurd plain' plain
  have limit := (supported.limits (reachable_alert_suite supported reach plain) found).2
  obtain ⟨expansion, sealed⟩ := supported.aead _ info found
  have innerLength : (inner 21 (Tls.alertG.enc alert) 0).length = 3 := by simp [inner, two]
  exact ⟨_, _, SendRecord.encrypted _ 21 (Tls.alertG.enc alert) 0 info _ found plain (by decide)
    (by omega) (by rw [recordReserve_alert]; omega) (by rw [innerLength]; omega)
    (fun _ empty => by rw [empty] at two; cases two) rfl
    (by rw [sealed, innerLength]; omega) content⟩

/-- Drain the output and flush the held records, oldest first. -/
theorem quiet_path {e : Endpoint} (supported : Supported w k cfg) (running : e.connection.failed = false) :
    ∃ actions observations, Path w k cfg e actions observations
      ⟨{ e.connection with outgoing := [] }, []⟩ ∧ ∀ a ∈ actions, a = .drain ∨ a = .input .flush := by
  obtain ⟨c, output⟩ := e
  refine ⟨_, _, (Path.drain w k cfg c output).append
    (flush_path supported.room c.outgoing c running rfl), ?_⟩
  intro a mem
  simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- One input whose effects fit the queue, then a drain of them. -/
theorem input_drain_path {c d : State} {value : Input} {effects : List Effect}
    (step : Step w k cfg c value d effects) (fits : effects.length ≤ cfg.outputLimit) :
    Path w k cfg ⟨c, []⟩ (.input value :: List.replicate effects.length .drain)
      (.silent :: effects.map fun effect => .output (some effect)) ⟨d, []⟩ := by
  have t := Transition.input c d [] effects value step (by simpa using fits)
  rw [queueAfter_nil] at t
  exact Path.cons t (Path.drain w k cfg d effects)

theorem Supported.six {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg) :
    6 ≤ cfg.outputLimit := by
  have := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

/-- What a closing path shows the caller (R4, R7): its observations end with
the input's silent step, a close_notify record sealed by `c`, the state the
close was taken in, under its alert key, and the write close. -/
def ClosesWith (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (pre observations : List Observation) : Prop :=
  ∃ d wire, SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d wire ∧
    observations = pre ++ [.silent, .output (some (.wire wire)), .output (some .closeWrite)]

/-- What an ordinary cancel shows the caller (R7): a user_canceled record
sealed by `c`, the state the cancel was taken in, under its alert key, and
`c'`, the state after the cancel. -/
def CancelsWith (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (pre observations : List Observation) (c' : State) : Prop :=
  ∃ d wire, SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 90⟩) d wire ∧
    c' = { d with writeCanceled := true } ∧
    observations = pre ++ [.silent, .output (some (.wire wire))]

/-- A state that holds nothing is its own drained form. -/
theorem State.outgoing_nil_self {c : State} (empty : c.outgoing = []) :
    { c with outgoing := [] } = c := by
  cases c
  simp only at empty
  subst empty
  rfl

/-- Section 6.1: from a reachable endpoint that has not failed and whose
write side is open, draining, flushing and then `.close` sends close_notify
and closes the write side. No hypothesis beyond `Supported` and `Reachable`. -/
theorem close_enabled {e : Endpoint} (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (running : e.connection.failed = false) (open_ : e.connection.writeClosed = false) :
    ∃ actions observations e', Path w k cfg e actions observations e' ∧
      (∀ a ∈ actions, a = .drain ∨ a = .input .flush ∨ a = .input .close) ∧
      e'.connection.writeClosed = true ∧ e'.connection.failed = false ∧ e'.output = [] ∧
      e'.connection.outgoing = [] ∧
      e'.connection.writeCanceled = e.connection.writeCanceled ∧
      ∃ pre, ClosesWith w k cfg { e.connection with outgoing := [] } pre observations := by
  obtain ⟨xs, os, quiet, own⟩ := quiet_path supported running
  have reachQ := quiet.reachable reach
  obtain ⟨d, wire, record⟩ := reachable_alert_record supported reachQ running open_ ⟨1, 0⟩
  have step := Step.close { e.connection with outgoing := [] } d wire running open_ record rfl
  have tail := input_drain_path step (by have := supported.six; simp; omega)
  have same := record.same
  unfold SameButWrite at same
  refine ⟨_, _, _, quiet.append tail, ?_, rfl, ?_, rfl, ?_, ?_, os, d, wire, record, by simp⟩
  · intro a mem
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at mem
    rcases mem with mem | rfl | ⟨_, rfl⟩
    · rcases own a mem with h | h <;> simp [h]
    · simp
    · simp
  · show d.failed = false
    rw [same]
    exact running
  · show d.outgoing = []
    rw [same]
  · show d.writeCanceled = e.connection.writeCanceled
    rw [same]

/-- Section 6.1: from a reachable endpoint that has not failed, whose write
side is open and which has not canceled, draining, flushing and then
`.cancel` cancels. With two records left under the alert key it sends
user_canceled and keeps a record for close_notify; with one it sends
close_notify alone and closes. -/
theorem cancel_enabled {e : Endpoint} (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (running : e.connection.failed = false) (open_ : e.connection.writeClosed = false)
    (fresh : e.connection.writeCanceled = false) :
    ∃ actions observations e', Path w k cfg e actions observations e' ∧
      (∀ a ∈ actions, a = .drain ∨ a = .input .flush ∨ a = .input .cancel) ∧
      .input .cancel ∈ actions ∧
      e'.connection.writeCanceled = true ∧ e'.connection.failed = false ∧ e'.output = [] ∧
      ((¬ AlertRoom k cfg { e.connection with outgoing := [] } 2 ∧
          e'.connection.writeClosed = true ∧
          ∃ pre, ClosesWith w k cfg { e.connection with outgoing := [] } pre observations) ∨
        (AlertRoom k cfg { e.connection with outgoing := [] } 2 ∧
          e'.connection.writeClosed = false ∧ AlertRoom k cfg e'.connection 1 ∧
          ∃ pre, CancelsWith w k cfg { e.connection with outgoing := [] } pre observations
            e'.connection)) := by
  obtain ⟨xs, os, quiet, own⟩ := quiet_path supported running
  have reachQ := quiet.reachable reach
  have actionsOk : ∀ n (a : Action), a ∈ xs ++ (.input .cancel :: List.replicate n .drain) →
      a = .drain ∨ a = .input .flush ∨ a = .input .cancel := by
    intro n a mem
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at mem
    rcases mem with mem | rfl | ⟨_, rfl⟩
    · rcases own a mem with h | h <;> simp [h]
    · simp
    · simp
  have hasCancel : ∀ n, (Action.input .cancel) ∈ xs ++ (.input .cancel :: List.replicate n .drain) :=
    fun _ => by simp
  by_cases room : AlertRoom k cfg { e.connection with outgoing := [] } 2
  · obtain ⟨d, wire, record⟩ := reachable_alert_record supported reachQ running open_ ⟨1, 90⟩
    have step := Step.cancel { e.connection with outgoing := [] } d wire running open_ fresh room record rfl
    have tail := input_drain_path step (by have := supported.six; simp; omega)
    have path := quiet.append tail
    have same := record.same
    unfold SameButWrite at same
    have failedD : d.failed = false := by rw [same]; exact running
    have closedD : d.writeClosed = false := by rw [same]; exact open_
    refine ⟨_, _, _, path, actionsOk _, hasCancel _, rfl, failedD, rfl,
      Or.inr ⟨room, closedD, ?_, os, d, wire, record, rfl, by simp⟩⟩
    exact reachable_alert_room supported (path.reachable reach) failedD closedD
  · obtain ⟨d, wire, record⟩ := reachable_alert_record supported reachQ running open_ ⟨1, 0⟩
    have step := Step.cancelClose { e.connection with outgoing := [] } d wire running open_ fresh room record rfl
    have tail := input_drain_path step (by have := supported.six; simp; omega)
    have same := record.same
    unfold SameButWrite at same
    have failedD : d.failed = false := by rw [same]; exact running
    exact ⟨_, _, _, quiet.append tail, actionsOk _, hasCancel _, rfl, failedD, rfl,
      Or.inl ⟨room, rfl, os, d, wire, record, by simp⟩⟩

/-- Section 6.1: a cancel is always followed by a closed write side, with the
connection still up. The caller sees close_notify then the write close last;
with two records left under the alert key, user_canceled before them. Each
record is sealed by the state its input was taken in (R7): the drained
endpoint for the cancel, and for the close either the same state (one record
left, `cancelClose`) or the state after the cancel. -/
theorem cancel_then_close {e : Endpoint} (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (running : e.connection.failed = false) (open_ : e.connection.writeClosed = false)
    (fresh : e.connection.writeCanceled = false) :
    ∃ actions observations e', Path w k cfg e actions observations e' ∧
      (∀ a ∈ actions, a = .drain ∨ a = .input .flush ∨ a = .input .cancel ∨ a = .input .close) ∧
      .input .cancel ∈ actions ∧
      e'.connection.writeCanceled = true ∧ e'.connection.writeClosed = true ∧
      e'.connection.failed = false ∧ e'.output = [] ∧
      ∃ pre,
        (¬ AlertRoom k cfg { e.connection with outgoing := [] } 2 →
          ClosesWith w k cfg { e.connection with outgoing := [] } pre observations) ∧
        (AlertRoom k cfg { e.connection with outgoing := [] } 2 →
          ∃ mid cpre cobs,
            CancelsWith w k cfg { e.connection with outgoing := [] } cpre cobs mid ∧
            cobs <+: pre ∧ ClosesWith w k cfg mid pre observations) := by
  obtain ⟨xs, os, e1, p1, own1, has1, canceled, failed1, drained1, branch⟩ :=
    cancel_enabled supported reach running open_ fresh
  rcases branch with ⟨noRoom, closed, pre, closes⟩ |
    ⟨room, open1, _, pre1, d1, wire1, record1, mid1, obs1⟩
  · refine ⟨xs, os, e1, p1, fun a mem => ?_, has1, canceled, closed, failed1, drained1, pre,
      fun _ => closes, fun room => absurd room noRoom⟩
    rcases own1 a mem with h | h | h <;> simp [h]
  · obtain ⟨ys, qs, e2, p2, own2, closed2, failed2, drained2, _, kept, pre2, d2, wire2, record2,
      obs2⟩ := close_enabled supported (p1.reachable reach) failed1 open1
    have held1 : d1.outgoing = [] := congrArg State.outgoing record1.same
    have empty1 : e1.connection.outgoing = [] := by rw [mid1]; exact held1
    have closes2 : ClosesWith w k cfg { e1.connection with outgoing := [] } (os ++ pre2)
        (os ++ qs) := ⟨d2, wire2, record2, by rw [obs2]; simp⟩
    rw [State.outgoing_nil_self empty1] at closes2
    refine ⟨xs ++ ys, os ++ qs, e2, p1.append p2, fun a mem => ?_, List.mem_append_left _ has1,
      kept.trans canceled, closed2, failed2, drained2, os ++ pre2,
      fun noRoom => absurd room noRoom,
      fun _ => ⟨e1.connection, pre1, os, ⟨d1, wire1, record1, mid1, obs1⟩,
        List.prefix_append _ _, closes2⟩⟩
    rcases List.mem_append.mp mem with mem | mem
    · rcases own1 a mem with h | h | h <;> simp [h]
    · rcases own2 a mem with h | h | h <;> simp [h]

#print axioms close_enabled
#print axioms cancel_enabled
#print axioms cancel_then_close
#print axioms reachable_roomAll
#print axioms reachable_alert_room
#print axioms Step.cancel_cases
#print axioms Step.cancel_exclusive
#print axioms reachable_abort_alert

end

end TlsEngine

