import TlsClientMessages
import TlsEarlyRead

/-! # The client window's record invariant

Fable's `client_flight_enabled` decision (2026-11-18), "The client-window
invariant", second half: `ClientRecordsInv`, the write keys and their
counters. A reachable client keeps:

- **Shape** (`RecordsShape`): the suites of its own hello are configured
  ones; its handshake phases write under the handshake key of a configured
  suite (RFC 8446 sections 4.1.3 and 7.3); an early write key is an early
  key of a configured suite (section 4.2.10); it holds no early write key
  before its first hello is answered or once EndOfEarlyData or its Finished
  is sent; and an early write key after the EncryptedExtensions means early
  data was accepted (section 4.2.10).
- **Budget** (`RecordsBudget`, TlsClientBudget.lean): while the write side is
  open, the handshake key's sequence number leaves room for the messages
  still owed under it, 1025 records each (`clientOwed`), out of `3 * 1025`;
  an early write key is below its suite's record limit (section 5.5).

Records under these keys come only from handshake sends, which use the
fewest records (change A), early application records, which keep one record
in reserve (`Step.earlyApplication`), and the alerts of `.close` and
`.cancel`, which set a write flag the budget excludes. EndOfEarlyData goes
under the early key (`reachable_accepted_early_write`), so it costs the
handshake key nothing.
-/

namespace TlsEngine

noncomputable section

/-- The phases a client writes under its handshake key: from the
ServerHello to its own Finished. -/
def HsPhase (p : Phase) : Prop :=
  p = .encryptedExtensions ∨ p = .serverAuth ∨ p = .serverCertificate ∨ p = .serverVerify ∨
    p = .serverFinished ∨ p = .clientStart ∨ p = .clientCertificate ∨ p = .clientVerify ∨
    p = .clientFinished

/-- The phases after the EncryptedExtensions and before EndOfEarlyData can
have been sent: the early window, the same phases on both sides. -/
abbrev AfterEE (p : Phase) : Prop := EarlyWindow p

example (p : Phase) : AfterEE p ↔ EarlyWindow p := Iff.rfl

/-- The handshake messages a client still owes under its handshake key:
Certificate, CertificateVerify and Finished (RFC 8446 section 2, Figure 1). -/
def clientOwed : Phase → Nat
  | .clientVerify => 2
  | .clientFinished => 1
  | _ => 3

/-! ## How a record moves the write counters -/

theorem bumpWrite_shape (cfg : Config) (c : State) (kind : UInt8) :
    (∃ t, c.earlyWrite = some t ∧ recordTraffic cfg c kind = t ∧
      bumpWrite cfg c kind = { c with earlyWrite := some (bump t) }) ∨
    (recordTraffic cfg c kind = c.write ∧ bumpWrite cfg c kind = { c with write := bump c.write }) := by
  unfold bumpWrite recordTraffic writeTraffic
  cases hw : c.earlyWrite with
  | none => right; simp
  | some t =>
    by_cases early : ((kind ≠ 21 ∨ (cfg.side = .client ∧ c.earlyAccepted = true)) ∧
        cfg.side = .client ∧ c.earlyOffered = true ∧ c.retry = none ∧ c.earlyEnded = false)
    · left
      obtain ⟨k21, side, offered, retry, ended⟩ := early
      refine ⟨t, rfl, ?_, ?_⟩
      · rcases k21 with k21 | ⟨_, acc⟩ <;> simp_all
      · simp only [side, offered, retry, ended, Option.isSome_some]
        rcases k21 with k21 | ⟨_, acc⟩ <;> simp_all
    · right
      constructor
      · split_ifs <;> simp_all
      · simp only [Option.isSome_some, and_true]
        simp only [early, ↓reduceIte]

/-- What one record keeps: the write key's epoch, the epochs of the early
write key, and that no early key appears. -/
def CountersMove (c d : State) (n : Nat) : Prop :=
  SameButWrite c d ∧ d.write.epoch = c.write.epoch ∧
  (∀ t', d.earlyWrite = some t' → ∃ t, c.earlyWrite = some t ∧ t'.epoch = t.epoch) ∧
  (c.earlyWrite = none → d.earlyWrite = none) ∧
  d.write.sequence ≤ c.write.sequence + n

theorem CountersMove.refl (c : State) : CountersMove c c 0 :=
  ⟨SameButWrite.refl c, rfl, fun t h => ⟨t, h, rfl⟩, id, by omega⟩

theorem CountersMove.trans {a b c : State} {m n : Nat} (first : CountersMove a b m)
    (second : CountersMove b c n) : CountersMove a c (m + n) := by
  obtain ⟨s1, e1, t1, n1, q1⟩ := first
  obtain ⟨s2, e2, t2, n2, q2⟩ := second
  refine ⟨s1.trans s2, e2.trans e1, fun t' h => ?_, fun h => n2 (n1 h), by omega⟩
  obtain ⟨u, hu, eu⟩ := t2 t' h
  obtain ⟨v, hv, ev⟩ := t1 u hu
  exact ⟨v, hv, eu.trans ev⟩

theorem bump_sequence_le (t : Traffic) : (bump t).sequence ≤ t.sequence + 1 := by
  unfold bump; split <;> simp

theorem CountersMove.bumpWrite (cfg : Config) (c : State) (kind : UInt8) :
    CountersMove c (bumpWrite cfg c kind) 1 := by
  rcases bumpWrite_shape cfg c kind with ⟨t, ht, _, eq⟩ | ⟨_, eq⟩
  · refine ⟨sameButWrite_bumpWrite cfg c kind, by rw [eq], fun t' h => ?_, fun h => ?_, ?_⟩
    · rw [eq] at h
      simp only [Option.some.injEq] at h
      exact ⟨t, ht, by rw [← h, bump_epoch]⟩
    · rw [ht] at h; cases h
    · rw [eq]; exact Nat.le_succ _
  · refine ⟨sameButWrite_bumpWrite cfg c kind, by rw [eq, bump_epoch], fun t' h => ?_, fun h => ?_, ?_⟩
    · rw [eq] at h; exact ⟨t', h, rfl⟩
    · rw [eq]; exact h
    · rw [eq]; exact bump_sequence_le _

theorem SendRecord.counters {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes wire : Bytes} (sent : SendRecord w k cfg c kind bytes d wire) :
    CountersMove c d 1 := by
  rcases sent.frame with h | h <;> rw [h]
  · exact ⟨SameButWrite.refl c, rfl, fun t h => ⟨t, h, rfl⟩, id, by omega⟩
  · exact CountersMove.bumpWrite cfg c kind

theorem SendChunks.counters {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    CountersMove c d effects.length := by
  induction sent with
  | done c => exact CountersMove.refl c
  | more _ _ _ _ _ _ _ _ record _ ih =>
    have := record.counters.trans ih
    simpa [Nat.add_comm] using this

/-! ## The shape of the write keys -/

/-- What every reachable client keeps about its write keys, apart from
their counters. -/
def RecordsShape (cfg : Config) (c : State) : Prop :=
  cfg.side = .client →
    (∀ ch, c.hello = some ch → ∀ s ∈ ch.cipherSuites, s ∈ cfg.suites) ∧
    (c.clientFinished = true → c.phase = .connected) ∧
    (HsPhase c.phase → c.write.epoch = .handshake ∧ c.suite ∈ cfg.suites) ∧
    (∀ t, c.earlyWrite = some t → t.epoch = .early ∧ c.earlySuite ∈ cfg.suites) ∧
    (c.phase = .start ∨ c.phase = .retryHello ∨ LaterPhase c.phase → c.earlyWrite = none) ∧
    (AfterEE c.phase → c.earlyWrite.isSome → c.earlyAccepted = true)

theorem RecordsShape.start (cfg : Config) (now : Nat) :
    RecordsShape cfg ({ nowMs := now } : State) := by
  intro _
  simp [HsPhase, AfterEE, EarlyWindow]

theorem RecordsShape.erase (cfg : Config) (c : State) : RecordsShape cfg (erase c) := by
  intro _
  simp [TlsEngine.erase, HsPhase, AfterEE, EarlyWindow]

theorem RecordsShape.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : RecordsShape cfg d := by
  rw [abort.erased]
  exact RecordsShape.erase cfg c

/-- The shape survives any counter move. -/
theorem RecordsShape.move {cfg : Config} {c d : State} {n : Nat} (move : CountersMove c d n)
    (h : RecordsShape cfg c) : RecordsShape cfg d := by
  intro client
  obtain ⟨same, epoch, early, none_, _⟩ := move
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h client
  have sameFields := same
  unfold SameButWrite at sameFields
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sameFields]; exact h1
  · rw [sameFields]; exact h2
  · intro hs
    rw [sameFields] at hs ⊢
    exact ⟨epoch.trans (h3 hs).1, (h3 hs).2⟩
  · intro t' ht'
    obtain ⟨t, ht, et⟩ := early t' ht'
    rw [sameFields]
    exact ⟨et.trans (h4 t ht).1, (h4 t ht).2⟩
  · intro ph
    rw [sameFields] at ph
    exact none_ (h5 ph)
  · intro ph some_
    rw [sameFields] at ph ⊢
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨t, ht, _⟩ := early t' ht'
    exact h6 ph (by simp [ht])

theorem RecordsShape.bumpRead {cfg : Config} {c : State} (h : RecordsShape cfg c) :
    RecordsShape cfg (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

/-- What the checks and sender checks of one message give the shape. -/
def ShapeFacts (w : Codec) (cfg : Config) (c : State) (s : Side) (m : Body) : Prop :=
  (∀ sh, m = .serverHello sh → sh.cipherSuite ∈ (helloOf c).cipherSuites) ∧
  (s = cfg.side → ∀ ch, m = .clientHello ch → (∀ x ∈ ch.cipherSuites, x ∈ cfg.suites) ∧
    (Has ch.exts 42 → ∀ q, earlyPsk w cfg ch = some q → q.suite ∈ cfg.suites))

theorem ShapeFacts.same {w : Codec} {cfg : Config} {c d : State} {s : Side}
    {m : Body} (same : SameButWrite c d) (facts : ShapeFacts w cfg c s m) :
    ShapeFacts w cfg d s m := by
  rw [same]
  exact facts

/-- RFC 8446 section 4.2.10: the PSK of a sent early_data offer is the
first identity's, and its suite is one the hello offers. -/
theorem SentHello.earlySuite {w : Codec} {k : Crypto} {cfg : Config} {now : Nat} {c : State}
    {ch : ClientHello} (sent : SentHello w k cfg now c ch) (has : Has ch.exts 42) (q : Psk)
    (known : earlyPsk w cfg ch = some q) : q.suite ∈ cfg.suites := by
  unfold SentHello at sent
  have suites := sent.2.2.2.2.1
  have early := sent.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨o, p, ⟨bytes, found, parsed⟩, first, byIdentity, _, inHello, _⟩ := early has
  apply suites
  have psk : earlyPsk w cfg ch = some p := by
    have parsed' : w.extension .ch 41 bytes = some (.offeredPsks o) := parsed
    have sel : selectedIdentity w ch 0 = o.identities[0]? := by
      unfold selectedIdentity
      rw [found, Option.bind_some, parsed']
    cases hi : o.identities with
    | nil => rw [hi] at first; cases first
    | cons i is =>
      rw [hi] at first
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at first
      unfold earlyPsk
      rw [sel, hi]
      show pskByIdentity cfg i.identity = some p
      rw [first]; exact byIdentity
  rw [known] at psk
  simp only [Option.some.injEq] at psk
  rw [psk]
  exact inHello

theorem shapeFacts_of_checks {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} (checked : Good (handshakeChecks w k cfg c s m))
    (sender : s = cfg.side → SenderChecks w k cfg c.nowMs c s m) : ShapeFacts w cfg c s m := by
  refine ⟨?_, ?_⟩
  · rintro sh rfl
    exact checked (sh.cipherSuite ∈ (helloOf c).cipherSuites, 47)
      (by simp [handshakeChecks, messageChecks, commonHelloChecks])
  · rintro own ch rfl
    have sent : SentHello w k cfg c.nowMs c ch := sender own
    exact ⟨sent.2.2.2.2.1, fun has q known => sent.earlySuite has q known⟩

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_write (ch : ClientHello) :
    (installEarly w k cfg c ch).write = c.write := by
  unfold installEarly; split <;> rfl
@[simp] theorem installApplication_write_client (m : Body) (client : cfg.side = .client) :
    (installApplication w k cfg c m).write = c.write := by
  unfold installApplication setTraffic; simp [client]
@[simp] theorem installApplication_suite (m : Body) :
    (installApplication w k cfg c m).suite = c.suite := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_earlyWrite (m : Body) :
    (installApplication w k cfg c m).earlyWrite = c.earlyWrite := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_earlySuite (m : Body) :
    (installApplication w k cfg c m).earlySuite = c.earlySuite := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installApplication_hello (m : Body) :
    (installApplication w k cfg c m).hello = c.hello := by
  unfold installApplication setTraffic; dsimp only; split <;> rfl
@[simp] theorem installHandshake_earlyWrite (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyWrite = c.earlyWrite := by
  unfold installHandshake; split <;> rfl
@[simp] theorem setTraffic_earlyWrite (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlyWrite = c.earlyWrite := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_write (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).write = c.write := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_earlyWrite (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyWrite = c.earlyWrite := by
  unfold startResponse; split <;> rfl

end Fields

/-- The write key after a committed message, for a client. -/
theorem commit_write_client {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (client : cfg.side = .client) :
    (commitMessage w k cfg c s m p).write = c.write ∨
    (∃ sh info, m = .serverHello sh ∧ sh.random ≠ w.retryRandom ∧
      k.suite sh.cipherSuite = some info ∧
      (commitMessage w k cfg c s m p).write.epoch = .handshake ∧
      (commitMessage w k cfg c s m p).write.sequence = 0 ∧
      (commitMessage w k cfg c s m p).suite = sh.cipherSuite) ∨
    (s = .client ∧ ((∃ v, m = .finished v) ∨ (∃ r, m = .keyUpdate r))) := by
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
      | none => left; rfl
      | some info => right; left; exact ⟨sh, info, rfl, retry, hs, rfl, rfl, rfl⟩
  case finished v =>
    cases s
    · right; right; exact ⟨rfl, Or.inl ⟨v, rfl⟩⟩
    · left
      simp only [applyMessage, ↓reduceIte]
      split
      · rfl
      · simp [client]
  case keyUpdate r =>
    cases s
    · right; right; exact ⟨rfl, Or.inr ⟨r, rfl⟩⟩
    · left
      simp [applyMessage, setTraffic, client]
  case clientHello ch =>
    left; simp only [applyMessage]; split <;> simp
  case certificate cert =>
    left; simp only [applyMessage]; (repeat' split) <;> simp
  all_goals (left; simp only [applyMessage]; try ((repeat' split) <;> rfl))

/-- The early write key after a committed message: the one before, a new
key at sequence 0 from the first ClientHello, or none. -/
theorem commit_earlyWrite {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} {t : Traffic} (h : (commitMessage w k cfg c s m p).earlyWrite = some t) :
    c.earlyWrite = some t ∨
    (∃ ch q, m = .clientHello ch ∧ earlyPsk w cfg ch = some q ∧ Has ch.exts 42 ∧
      t.epoch = .early ∧ t.sequence = 0 ∧ (commitMessage w k cfg c s m p).earlySuite = q.suite) := by
  rw [commitMessage_proj State.earlyWrite (fun _ _ => rfl) (fun _ _ _ => rfl)] at h
  rw [commitMessage_proj State.earlySuite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m
  case clientHello ch =>
    simp only [applyMessage] at h ⊢
    split at h
    · left; simpa using h
    · rename_i retry
      simp only [retry, Bool.false_eq_true, ↓reduceIte]
      unfold installEarly at h ⊢
      cases hq : earlyPsk w cfg ch with
      | none => rw [hq] at h; left; simpa using h
      | some q =>
        rw [hq] at h
        simp only at h ⊢
        split at h
        · rename_i cond
          simp only [Option.some.injEq] at h
          right
          exact ⟨ch, q, rfl, hq, cond.2, by rw [← h], by rw [← h], rfl⟩
        · cases h
  case serverHello sh =>
    simp only [applyMessage] at h
    split at h
    · cases h
    · left; simpa using h
  case encryptedExtensions es =>
    simp only [applyMessage] at h
    split at h
    · left; exact h
    · cases h
  case finished v =>
    simp only [applyMessage] at h
    split at h
    · left; exact h
    · split at h
      · left; simpa using h
      · simp [setTraffic] at h
        split at h <;> cases h
  case endOfEarlyData =>
    simp [applyMessage] at h
  case certificate cert =>
    left; simp only [applyMessage] at h; (repeat' split at h) <;> simpa using h
  case keyUpdate r =>
    left; simp only [applyMessage, setTraffic] at h; split at h <;> exact h
  all_goals left; simp only [applyMessage] at h; (repeat' split at h) <;> exact h

/-! ## Which messages lead where (RFC 8446 section 4, `nextPhase`) -/

section Order

variable {w : Codec} {c : State} {s : Side} {m : Body} {p : Phase}

theorem nextPhase_stays_connected (order : nextPhase w c s m = some p) (h : c.phase = .connected) :
    p = .connected := by
  cases m <;> cases s <;> simp [nextPhase, h] at order <;> simp_all

theorem nextPhase_client_finished {v : Bytes} (order : nextPhase w c .client (.finished v) = some p) :
    p = .connected := by
  cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    (try obtain ⟨_, _, rfl⟩ := order) <;> rfl

theorem nextPhase_clientHello_sender {ch : ClientHello}
    (order : nextPhase w c s (.clientHello ch) = some p) : s = .client ∧ p = .answerHello := by
  cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;> exact ⟨rfl, order.symm⟩

theorem nextPhase_keyUpdate_client {r : UInt8} (order : nextPhase w c .client (.keyUpdate r) = some p) :
    c.clientFinished = true ∧ p = c.phase := by
  cases hph : c.phase <;> simp [nextPhase, hph] at order <;> exact ⟨order.1, by rw [← order.2.2]⟩

/-- Into a handshake phase only from one, or by the ServerHello. -/
theorem nextPhase_into_hs (order : nextPhase w c s m = some p) (hs : HsPhase p) :
    HsPhase c.phase ∨ ∃ sh, m = .serverHello sh ∧ sh.random ≠ w.retryRandom := by
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    (try obtain ⟨_, _, rfl⟩ := order) <;>
    simp_all [HsPhase]
  all_goals (split at hs <;> simp_all)

/-- Into the phases after the EncryptedExtensions only from one, or by it. -/
theorem nextPhase_into_afterEE (order : nextPhase w c s m = some p) (after : AfterEE p) :
    AfterEE c.phase ∨ ∃ es, m = .encryptedExtensions es := by
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    (try obtain ⟨_, _, rfl⟩ := order) <;>
    simp_all [AfterEE, EarlyWindow]
  all_goals (split at after <;> simp_all)

/-- Into the phases with no early write key: from one, by a message that
erases it, or by a client Certificate from `.clientStart` without early
data. -/
theorem nextPhase_into_late (order : nextPhase w c s m = some p)
    (late : p = .start ∨ p = .retryHello ∨ LaterPhase p) :
    (c.phase = .start ∨ c.phase = .retryHello ∨ LaterPhase c.phase) ∨
    (∃ sh, m = .serverHello sh ∧ sh.random = w.retryRandom) ∨ m = .endOfEarlyData ∨
    (∃ cert, m = .certificate cert ∧ c.phase = .clientStart ∧ c.earlyAccepted = false) ∨
    (∃ v, m = .finished v ∧ s = .client ∧ c.phase ≠ .connected) := by
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    (try obtain ⟨_, _, rfl⟩ := order) <;>
    simp_all [LaterPhase]
  all_goals (split at late <;> simp_all)

end Order

/-! ## The write fields after one committed message -/

section CommitFields

variable {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side} {m : Body} {p : Phase}

theorem commit_suite_cases :
    (commitMessage w k cfg c s m p).suite = c.suite ∨
    ∃ sh, m = .serverHello sh ∧ (commitMessage w k cfg c s m p).suite = sh.cipherSuite := by
  rw [commitMessage_proj State.suite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m
  case serverHello sh =>
    simp only [applyMessage]
    split
    · left; rfl
    · unfold installHandshake
      split
      · left; rfl
      · right; exact ⟨sh, rfl, rfl⟩
  case clientHello ch => left; simp only [applyMessage]; split <;> simp
  case certificate cert => left; simp only [applyMessage]; (repeat' split) <;> simp
  case finished v => left; simp only [applyMessage]; (repeat' split) <;> simp
  case keyUpdate r => left; simp [applyMessage]
  all_goals (left; simp only [applyMessage]; try ((repeat' split) <;> rfl))

theorem commit_earlySuite_cases :
    (commitMessage w k cfg c s m p).earlySuite = c.earlySuite ∨ ∃ ch, m = .clientHello ch := by
  rw [commitMessage_proj State.earlySuite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m
  case clientHello ch => right; exact ⟨ch, rfl⟩
  case serverHello sh => left; simp only [applyMessage]; split <;> simp
  case certificate cert => left; simp only [applyMessage]; (repeat' split) <;> simp
  case finished v => left; simp only [applyMessage]; (repeat' split) <;> simp
  case keyUpdate r => left; simp [applyMessage]
  all_goals (left; simp only [applyMessage]; try ((repeat' split) <;> rfl))

/-- The messages that erase the early write key (RFC 8446 sections 4.1.4,
4.5 and 7.1). -/
theorem commit_earlyWrite_cleared
    (cleared : (∃ sh, m = .serverHello sh ∧ sh.random = w.retryRandom) ∨ m = .endOfEarlyData ∨
      (∃ v, m = .finished v ∧ s = .client ∧ c.phase ≠ .connected)) :
    (commitMessage w k cfg c s m p).earlyWrite = none := by
  rw [commitMessage_proj State.earlyWrite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  rcases cleared with ⟨sh, rfl, retry⟩ | rfl | ⟨v, rfl, rfl, ne⟩
  · simp [applyMessage, retry]
  · simp [applyMessage]
  · simp [applyMessage, ne, setTraffic]
    split <;> rfl

theorem commit_earlyWrite_ee {es : List Extension} :
    (commitMessage w k cfg c s (.encryptedExtensions es) p).earlyWrite.isSome = true →
      Has es 42 := by
  rw [commitMessage_proj State.earlyWrite (fun _ _ => rfl) (fun _ _ _ => rfl)]
  intro h
  by_contra no
  simp [applyMessage, no] at h

end CommitFields

/-- What the checks and sender checks of one message give the shape. -/
def ShapeFactsK (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) : Prop :=
  ShapeFacts w cfg c s m ∧ ∀ sh, m = .serverHello sh → (k.suite sh.cipherSuite).isSome

theorem shapeFactsK_of_checks {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} (checked : Good (handshakeChecks w k cfg c s m))
    (sender : s = cfg.side → SenderChecks w k cfg c.nowMs c s m) : ShapeFactsK w k cfg c s m :=
  ⟨shapeFacts_of_checks checked sender, (commitFacts_of_checks checked).1⟩

theorem ShapeFactsK.same {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {s : Side}
    {m : Body} (same : SameButWrite c d) (facts : ShapeFactsK w k cfg c s m) :
    ShapeFactsK w k cfg d s m := by
  rw [same]
  exact facts

/-- One committed message keeps the shape. -/
theorem RecordsShape.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (h : RecordsShape cfg c) (order : nextPhase w c s m = some p)
    (facts : ShapeFactsK w k cfg c s m) : RecordsShape cfg (commitMessage w k cfg c s m p) := by
  intro client
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h client
  obtain ⟨⟨fSuite, fHello⟩, fKnown⟩ := facts
  -- the early write key after the message: the one before, or a new one
  have earlyKeys := fun t (ht : (commitMessage w k cfg c s m p).earlyWrite = some t) =>
    commit_earlyWrite (k := k) ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ch hch
    rw [commit_hello] at hch
    cases m
    case clientHello ch' =>
      obtain ⟨sc, _⟩ := nextPhase_clientHello_sender order
      simp only [Option.some.injEq] at hch
      subst hch
      exact (fHello (sc.trans client.symm) ch' rfl).1
    all_goals exact h1 ch hch
  · intro hcf
    rw [commitMessage_phase]
    rw [commit_clientFinished] at hcf
    cases m
    case finished v =>
      simp only at hcf
      split at hcf
      · exact nextPhase_stays_connected order ‹_›
      · split at hcf
        · rename_i ne _
          exact absurd (h2 hcf) ne
        · cases s
          · exact nextPhase_client_finished order
          · contradiction
    all_goals exact nextPhase_stays_connected order (h2 hcf)
  · rw [commitMessage_phase]
    intro hs
    rcases nextPhase_into_hs order hs with hsc | ⟨sh, rfl, retry⟩
    · have notHello : ∀ sh, m ≠ .serverHello sh := by
        rintro sh rfl
        cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order; simp_all [HsPhase]
      rcases commit_write_client (w := w) (k := k) (c := c) (s := s) (m := m) (p := p) client with
        same | ⟨sh, _, eq, _⟩ | ⟨rfl, ⟨v, rfl⟩ | ⟨r, rfl⟩⟩
      · rw [same]
        obtain ⟨epoch, member⟩ := h3 hsc
        refine ⟨epoch, ?_⟩
        rcases commit_suite_cases (w := w) (k := k) (cfg := cfg) (c := c) (s := s) (m := m) (p := p)
          with sameSuite | ⟨sh, eq, _⟩
        · rw [sameSuite]; exact member
        · exact absurd eq (notHello sh)
      · exact absurd eq (notHello sh)
      · have := nextPhase_client_finished order
        subst this
        simp [HsPhase] at hs
      · obtain ⟨cf, rfl⟩ := nextPhase_keyUpdate_client order
        have := h2 cf
        rw [this] at hs
        simp [HsPhase] at hs
    · obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp (fKnown sh rfl)
      rw [commitMessage_proj State.write (fun _ _ => rfl) (fun _ _ _ => rfl),
        commitMessage_proj State.suite (fun _ _ => rfl) (fun _ _ _ => rfl)]
      simp only [applyMessage, retry, ↓reduceIte]
      unfold installHandshake
      rw [hinfo]
      refine ⟨rfl, ?_⟩
      have member := fSuite sh rfl
      cases hh : c.hello with
      | none => simp [helloOf, hh] at member
      | some ch =>
        simp only [helloOf, hh, Option.getD_some] at member
        exact h1 ch hh _ member
  · intro t ht
    rcases earlyKeys t ht with old | ⟨ch, q, rfl, known, has, epoch, _, suite⟩
    · refine ⟨(h4 t old).1, ?_⟩
      rcases commit_earlySuite_cases (w := w) (k := k) (cfg := cfg) (c := c) (s := s) (m := m)
        (p := p) with same | ⟨ch, rfl⟩
      · rw [same]; exact (h4 t old).2
      · obtain ⟨_, rfl⟩ := nextPhase_clientHello_sender order
        have : c.phase = .start ∨ c.phase = .retryHello := by
          cases hph : c.phase <;> simp [nextPhase, hph] at order <;> simp
        rw [h5 (by rcases this with h | h <;> simp [h])] at old
        cases old
    · obtain ⟨sc, _⟩ := nextPhase_clientHello_sender order
      refine ⟨epoch, ?_⟩
      rw [suite]
      exact (fHello (sc.trans client.symm) ch rfl).2 has q known
  · rw [commitMessage_phase]
    intro late
    rcases nextPhase_into_late order late with before | cleared | cleared | ⟨cert, rfl, start, refused⟩ |
      cleared
    · cases hw : (commitMessage w k cfg c s m p).earlyWrite with
      | none => rfl
      | some t =>
        rcases earlyKeys t hw with old | ⟨ch, q, rfl, _⟩
        · rw [h5 before] at old; cases old
        · obtain ⟨_, rfl⟩ := nextPhase_clientHello_sender order
          simp [LaterPhase] at late
    · exact commit_earlyWrite_cleared (Or.inl cleared)
    · exact commit_earlyWrite_cleared (Or.inr (Or.inl cleared))
    · cases hw : (commitMessage w k cfg c s (.certificate cert) p).earlyWrite with
      | none => rfl
      | some t =>
        rcases earlyKeys t hw with old | ⟨ch, q, eq, _⟩
        · have := h6 (by simp [AfterEE, EarlyWindow, start]) (by simp [old])
          rw [refused] at this; cases this
        · cases eq
    · exact commit_earlyWrite_cleared (Or.inr (Or.inr cleared))
  · rw [commitMessage_phase]
    intro after some_
    rcases nextPhase_into_afterEE order after with before | ⟨es, rfl⟩
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp some_
      rcases earlyKeys t ht with old | ⟨ch, q, rfl, _⟩
      · have accepted := h6 before (by simp [old])
        rw [commit_earlyAccepted]
        cases m
        case serverHello sh =>
          cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order; simp_all [AfterEE, EarlyWindow]
        case encryptedExtensions es =>
          cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order; simp [AfterEE, EarlyWindow, hph] at before
        all_goals exact accepted
      · obtain ⟨_, rfl⟩ := nextPhase_clientHello_sender order
        simp [AfterEE, EarlyWindow] at after
    · rw [commit_earlyAccepted]
      have has := commit_earlyWrite_ee (k := k) (cfg := cfg) (c := c) (s := s) (p := p) some_
      simp [has]

#print axioms RecordsShape.commit
#print axioms SendChunks.counters

/-! ## The shape over every step -/

theorem RecordsShape.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : RecordsShape cfg c)
    (consumed : Consume w k cfg c bytes d effects work) : RecordsShape cfg d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    have checked := ‹Good (handshakeChecks _ _ _ _ _ _)›
    exact ih (h.commit ‹nextPhase _ _ _ _ = some _›
      (shapeFactsK_of_checks checked (fun own => absurd own (Side.peer_ne _))))
  | malformed _ _ _ _ _ _ _ _ abort => exact RecordsShape.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact RecordsShape.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact RecordsShape.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact RecordsShape.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact RecordsShape.abort abort

theorem RecordsShape.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : RecordsShape cfg c) (delivered : Deliver w k cfg c kind bytes d effects) :
    RecordsShape cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact RecordsShape.erase cfg c
  case rejected => exact RecordsShape.abort (by assumption)
  case canceledRejected => exact RecordsShape.abort (by assumption)
  all_goals exact h

theorem RecordsShape.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : RecordsShape cfg c)
    (received : ReceiveRecord w k cfg c r d effects) : RecordsShape cfg d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact RecordsShape.deliver
      (RecordsShape.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h) delivered
  case badHeader => exact RecordsShape.abort (by assumption)
  case badMac => exact RecordsShape.abort (by assumption)
  case badInner => exact RecordsShape.abort (by assumption)
  case skipExceeded => exact RecordsShape.abort (by assumption)
  case exhausted => exact RecordsShape.abort (by assumption)
  all_goals exact h

theorem RecordsShape.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (h : RecordsShape cfg c)
    (flight : LocalFlight w k cfg c messages d effects) : RecordsShape cfg d := by
  induction flight with
  | last _ _ _ order checked sender _ =>
    exact h.commit order (shapeFactsK_of_checks checked (fun _ => sender))
  | more _ _ _ _ _ _ _ order checked sender _ _ ih =>
    exact ih (h.commit order (shapeFactsK_of_checks checked (fun _ => sender)))


/-- A flight's final state keeps the shape: `sentFlight` takes the planned
state's fields, the write key of the planned epoch, and an early write key
only where the planned state has one. -/
theorem RecordsShape.flightSent {cfg : Config} {c planned sent : State} {n : Nat}
    (hc : RecordsShape cfg c) (h : RecordsShape cfg planned) (move : CountersMove c sent n) :
    RecordsShape cfg (sentFlight c planned sent) := by
  intro client
  obtain ⟨_, _, _, c4, _, _⟩ := hc client
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h client
  obtain ⟨_, epoch, early, _, _⟩ := move
  have writeEpoch : (sentFlight c planned sent).write.epoch = planned.write.epoch := by
    unfold sentFlight
    dsimp only
    split
    · rename_i same; exact epoch.trans same.symm
    · rfl
  have earlyKey : ∀ t, (sentFlight c planned sent).earlyWrite = some t →
      planned.earlyWrite.isSome = true ∧ t.epoch = .early := by
    intro t ht
    unfold sentFlight at ht
    dsimp only at ht
    split at ht
    · rename_i plannedSome
      refine ⟨plannedSome, ?_⟩
      split at ht
      · obtain ⟨u, hu, eu⟩ := early t ht
        exact eu.trans (c4 u hu).1
      · exact (h4 t ht).1
    · cases ht
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro hs
    exact ⟨writeEpoch.trans (h3 hs).1, (h3 hs).2⟩
  · intro t ht
    obtain ⟨some_, et⟩ := earlyKey t ht
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp some_
    exact ⟨et, (h4 v hv).2⟩
  · intro late
    cases ht : (sentFlight c planned sent).earlyWrite with
    | none => rfl
    | some t =>
      have := (earlyKey t ht).1
      rw [h5 late] at this
      cases this
  · intro after some_
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp some_
    exact h6 after (earlyKey t ht).1

theorem RecordsShape.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (h : RecordsShape cfg c)
    (step : Step w k cfg c input d effects) : RecordsShape cfg d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact RecordsShape.abort (by assumption)
  case send =>
    rename_i order checked sender _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((h.move chunks.counters).commit ((nextPhase_same same _ _).trans order)
        ((shapeFactsK_of_checks checked (fun _ => sender)).same same))
  case sendFlight =>
    rename_i flight chunks _ _ emit
    exact emit.preserve _ (fun _ _ h => h)
      (h.flightSent (h.localFlight flight) chunks.counters)
  case abortNegotiation => exact RecordsShape.abort (by assumption)
  case invalidSelectedBinder => exact RecordsShape.abort (by assumption)
  case invalidSelectedBinderFlight => exact RecordsShape.abort (by assumption)
  case application =>
    have after := h.move (‹SendRecord _ _ _ _ _ _ _ _›).counters
    exact after
  case earlyApplication =>
    have after := h.move (‹SendRecord _ _ _ _ _ _ _ _›).counters
    exact after
  case close =>
    have after := h.move (‹SendRecord _ _ _ _ _ _ _ _›).counters
    exact after
  case cancelClose =>
    have after := h.move (‹SendRecord _ _ _ _ _ _ _ _›).counters
    exact after
  case cancel =>
    have after := h.move (‹SendRecord _ _ _ _ _ _ _ _›).counters
    exact after
  case truncatedEnd => exact RecordsShape.erase cfg c
  case transportFailure => exact RecordsShape.erase cfg c
  case internalFailure => exact RecordsShape.abort (by assumption)
  all_goals exact h

theorem Reachable.recordsShape {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : RecordsShape cfg e.connection := by
  induction reach with
  | initial => exact RecordsShape.start cfg _
  | step _ transition ih =>
    cases transition
    case input => exact ih.step ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

#print axioms RecordsShape.step
#print axioms Reachable.recordsShape

end

end TlsEngine
