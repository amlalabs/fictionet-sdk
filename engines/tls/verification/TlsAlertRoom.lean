import TlsMachineFits
import TlsClientBudget
import TlsKeyStabilityWriteRun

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

end

end TlsEngine
