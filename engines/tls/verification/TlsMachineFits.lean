import TlsClock
import TlsClientRecords
import TlsKeyStabilityWrite

/-! # Every reachable state fits the engine's machine integers (decision 1)

Decision 1 (crm/ideas/lane-decisions-20261118.md): the domain of the engine
holds only real machine limits, the engine refuses any input that would
leave it with its state unchanged, and every run stays inside it. The Rust
engine (`rebuild/engine-tls`, engines/tls-engine/src) holds these as machine
integers:

| Field | Rust | Limit here | Why it is never passed |
| --- | --- | --- | --- |
| `nowMs` | `u64` | `< clockLimit` | `Step.tick` refuses a tick past it (`reachable_clock`) |
| record sequence numbers | `u64` plus an exhausted flag (record.rs, `Traffic::advance`) | `≤ sequenceLimit` | `SendRecord.encrypted` and `ReceiveRecord.encrypted` need `sequence < 2^64` (RFC 8446 section 5.3) |
| `earlySent`, `earlyReceived` | `u64` (send.rs, delivery.rs) | `< counterLimit` | each step stays at or below `earlyLimit`, a configured PSK's limit (section 4.2.10) |
| `earlySkipped` | `u64` (read.rs) | `< counterLimit` | `ReceiveRecord.skip` stays at or below `earlySkipLimit` |

`reachable_fits` and `Run.fits` prove it for every reachable state and every
run of a configuration that fits (`Config.Fits`). So no theorem over runs
or reachable states needs a counter hypothesis: the steps themselves keep
the counters in range. Only theorems that promise a tick is taken carry the
clock hypothesis (`reachable_no_deadlock`, `reachable_drain_then_tick`).
`randomCounter` is a spec-side index of the entropy source, not engine
state (Fable's clock decision), and is not listed. -/

namespace TlsEngine

noncomputable section

/-- Decision 1: a record sequence number is a `u64` with an exhausted flag
for the value after `2^64 - 1` (RFC 8446 section 5.3: the sequence number
"MUST NOT wrap"). -/
def sequenceLimit : Nat := 2 ^ 64

/-- The four keys' sequence numbers are in range. -/
def SeqFits (c : State) : Prop :=
  c.read.sequence ≤ sequenceLimit ∧ c.write.sequence ≤ sequenceLimit ∧
    (∀ t ∈ c.earlyRead, t.sequence ≤ sequenceLimit) ∧ (∀ t ∈ c.earlyWrite, t.sequence ≤ sequenceLimit)

/-- The counters a step can move, other than the clock. -/
def Counters (cfg : Config) (c : State) : Prop :=
  SeqFits c ∧ c.earlySent < counterLimit ∧ c.earlyReceived < counterLimit ∧
    c.earlySkipped ≤ cfg.earlySkipLimit

/-- Decision 1: a state's machine integers are in range. -/
structure State.Fits (c : State) : Prop where
  clock : c.nowMs < clockLimit
  read : c.read.sequence ≤ sequenceLimit
  write : c.write.sequence ≤ sequenceLimit
  earlyRead : ∀ t ∈ c.earlyRead, t.sequence ≤ sequenceLimit
  earlyWrite : ∀ t ∈ c.earlyWrite, t.sequence ≤ sequenceLimit
  earlySent : c.earlySent < counterLimit
  earlyReceived : c.earlyReceived < counterLimit
  earlySkipped : c.earlySkipped < counterLimit

variable {w : Codec} {k : Crypto} {cfg : Config}

/-! ## Facts -/

/-- Section 4.2.10: the early-data limit of a state is a configured PSK's. -/
theorem earlyLimit_lt (fits : cfg.Fits) (c : State) : earlyLimit w cfg c < counterLimit := by
  unfold earlyLimit earlyPsk
  cases hp : (selectedIdentity w (helloOf c) 0).bind fun i => pskByIdentity cfg i.identity with
  | none => simp [counterLimit]
  | some p =>
    obtain ⟨i, _, found⟩ := Option.bind_eq_some_iff.mp hp
    simpa using fits.earlyLimits p (pskByIdentity_identity found).2

theorem Counters.erase (c : State) : Counters cfg (erase c) := by
  simp [Counters, SeqFits, TlsEngine.erase, counterLimit, sequenceLimit]

theorem Counters.abort {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) : Counters cfg d := by
  rw [abort.erased]
  exact Counters.erase _

section Commit

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

theorem commitF_earlySent :
    (commitMessage w k cfg c s m p).earlySent = (applyMessage w k cfg c s m).earlySent :=
  commitMessage_proj (·.earlySent) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitF_earlyReceived :
    (commitMessage w k cfg c s m p).earlyReceived = (applyMessage w k cfg c s m).earlyReceived :=
  commitMessage_proj (·.earlyReceived) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitF_earlySkipped :
    (commitMessage w k cfg c s m p).earlySkipped = (applyMessage w k cfg c s m).earlySkipped :=
  commitMessage_proj (·.earlySkipped) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

end Commit

set_option maxHeartbeats 1000000 in
/-- A committed message installs keys at sequence 0 or keeps the old ones,
and moves no byte counter (RFC 8446 sections 4.6.3, 5.3 and 7). -/
theorem Counters.commit {c : State} {s : Side} {m : Body} {p : Phase} (h : Counters cfg c) :
    Counters cfg (commitMessage w k cfg c s m p) := by
  obtain ⟨⟨r, wr, er, ew⟩, sent, recv, skip⟩ := h
  simp only [Counters, SeqFits, commit_read, commitW_write, commitR_earlyRead, commitW_earlyWrite,
    commitF_earlySent, commitF_earlyReceived, commitF_earlySkipped]
  cases m <;> simp only [applyMessage, installEarly, installHandshake, installApplication,
    setTraffic, startResponse] <;> (repeat' split) <;> simp_all [sequenceLimit]

/-- Section 5.3: a protected record bumps the key it was sealed under, whose
sequence number was below `2^64`. -/
theorem Counters.sendRecord {c d : State} {kind : UInt8} {bytes wire : Bytes} (h : Counters cfg c)
    (sent : SendRecord w k cfg c kind bytes d wire) : Counters cfg d := by
  cases sent with
  | plain => exact h
  | encrypted =>
    have inRange : (recordTraffic cfg c kind).sequence < 2 ^ 64 := by assumption
    obtain ⟨⟨r, wr, er, ew⟩, s1, s2⟩ := h
    rcases bumpWrite_shape cfg c kind with ⟨t, ht, rt, eq⟩ | ⟨rt, eq⟩
    · rw [eq]
      refine ⟨⟨r, wr, er, fun t' mem => ?_⟩, s1, s2⟩
      simp only [Option.mem_def, Option.some.injEq] at mem
      subst mem
      have := bump_sequence_le t
      rw [rt] at inRange
      unfold sequenceLimit
      omega
    · rw [eq]
      refine ⟨⟨r, ?_, er, ew⟩, s1, s2⟩
      have := bump_sequence_le c.write
      rw [rt] at inRange
      show (bump c.write).sequence ≤ sequenceLimit
      unfold sequenceLimit
      omega

theorem Counters.sendChunks {c d : State} {bytes : Bytes} {effects : List Effect} (h : Counters cfg c)
    (sent : SendChunks w k cfg c bytes d effects) : Counters cfg d := by
  induction sent with
  | done => exact h
  | more _ _ _ _ _ _ _ _ record _ ih => exact ih (h.sendRecord record)

theorem Counters.emit {d d' : State} {effects emitted : List Effect} (h : Counters cfg d)
    (emit : Emit d effects d' emitted) : Counters cfg d' := by
  cases emit
  · exact h
  · exact h

/-- Section 5.3: a record opens under `readTraffic`, whose sequence number was
below `2^64`, and `bumpRead` bumps that key. -/
theorem Counters.bumpRead {c : State} (h : Counters cfg c)
    (inRange : (readTraffic cfg c).sequence < 2 ^ 64) : Counters cfg (TlsEngine.bumpRead cfg c) := by
  obtain ⟨⟨r, wr, er, ew⟩, s1, s2⟩ := h
  unfold TlsEngine.bumpRead
  unfold readTraffic at inRange
  split
  · rename_i cond
    rw [ite_eq_left_of_eq_true _ _ (eq_true cond)] at inRange
    refine ⟨⟨r, wr, fun t mem => ?_, ew⟩, s1, s2⟩
    cases he : c.earlyRead with
    | none => simp [he] at mem
    | some t0 =>
      simp only [he, Option.map_some, Option.mem_def, Option.some.injEq] at mem
      subst mem
      simp only [he, Option.getD_some] at inRange
      have := bump_sequence_le t0
      unfold sequenceLimit
      omega
  · rename_i cond
    rw [ite_eq_right_of_eq_false _ _ (eq_false cond)] at inRange
    refine ⟨⟨?_, wr, er, ew⟩, s1, s2⟩
    have := bump_sequence_le c.read
    show (bump c.read).sequence ≤ sequenceLimit
    unfold sequenceLimit
    omega

/-! ## The receive path -/

theorem Counters.consume {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat}
    (h : Counters cfg c) (consumed : Consume w k cfg c bytes d effects work) : Counters cfg d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c _ _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    obtain ⟨_, _, rfl⟩ := received.commit
    exact ih h.commit
  | malformed _ _ _ _ _ _ _ _ abort => exact Counters.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact Counters.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact Counters.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact Counters.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact Counters.abort abort

/-- Section 4.2.10: early application data counts toward the PSK's limit,
which the content checks enforce. -/
theorem Counters.deliver (fits : cfg.Fits) {c d : State} {kind : UInt8} {bytes : Bytes}
    {effects : List Effect} (h : Counters cfg c) (delivered : Deliver w k cfg c kind bytes d effects) :
    Counters cfg d := by
  cases delivered
  case handshake => exact h.consume ‹_›
  case application =>
    have checks : Good (contentChecks w cfg c 23 bytes) := by assumption
    have bound : earlyAllowed cfg c false → c.earlyReceived + bytes.length ≤ earlyLimit w cfg c :=
      checks ((23 = 23 → earlyAllowed cfg c false →
        c.earlyReceived + bytes.length ≤ earlyLimit w cfg c), 10) (by simp [contentChecks]) rfl
    have limit := earlyLimit_lt (w := w) fits c
    obtain ⟨seq, s1, s2, s3⟩ := h
    refine ⟨seq, s1, ?_, s3⟩
    dsimp only
    split
    · rename_i allowed
      exact Nat.lt_of_le_of_lt (bound allowed) limit
    · exact s2
  case fatal => exact Counters.erase _
  case rejected => exact Counters.abort ‹_›
  case canceledRejected => exact Counters.abort ‹_›
  all_goals exact h

theorem Counters.receiveRecord (fits : cfg.Fits) {c d : State} {r : TLSPlaintext}
    {effects : List Effect} (h : Counters cfg c) (received : ReceiveRecord w k cfg c r d effects) :
    Counters cfg d := by
  cases received
  case plain => exact h.deliver fits ‹_›
  case encrypted =>
    have inRange : (readTraffic cfg c).sequence < 2 ^ 64 := by assumption
    have bumped := Counters.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h inRange
    exact bumped.deliver fits ‹_›
  case badHeader => exact Counters.abort ‹_›
  case badMac => exact Counters.abort ‹_›
  case badInner => exact Counters.abort ‹_›
  case skipExceeded => exact Counters.abort ‹_›
  case exhausted => exact Counters.abort ‹_›
  case skip =>
    have budget : c.earlySkipped + r.fragment.length ≤ cfg.earlySkipLimit := by assumption
    obtain ⟨seq, s1, s2, _⟩ := h
    exact ⟨seq, s1, s2, budget⟩
  all_goals exact h

/-! ## The send path -/

theorem Counters.localFlight {c d : State} {messages : List Body} {effects : List Effect}
    (h : Counters cfg c) (flight : LocalFlight w k cfg c messages d effects) : Counters cfg d := by
  induction flight with
  | last => exact h.commit
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih h.commit

/-- Sections 5.1 and 5.3: a flight keeps either its own keys or the counters
its records moved. -/
theorem Counters.sentFlight {c planned sent : State} (hp : Counters cfg planned) (hs : Counters cfg sent) :
    Counters cfg (sentFlight c planned sent) := by
  obtain ⟨⟨_, pw, _, pe⟩, p1, p2⟩ := hp
  obtain ⟨⟨_, sw, _, se⟩, _, _⟩ := hs
  refine ⟨⟨by assumption, ?_, by assumption, fun t mem => ?_⟩, p1, p2⟩
  · show (if planned.write.epoch = c.write.epoch then sent.write else planned.write).sequence ≤
      sequenceLimit
    split
    · exact sw
    · exact pw
  · have mem' : (if planned.earlyWrite.isSome then
        (if c.earlyWrite.isSome then sent.earlyWrite else planned.earlyWrite) else none) = some t :=
      Option.mem_def.mp mem
    split at mem'
    · split at mem'
      · exact se t mem'
      · exact pe t mem'
    · cases mem'

/-! ## Every step -/

/-- Every step keeps the counters in range. -/
theorem Counters.step (fits : cfg.Fits) {c d : State} {input : Input} {effects : List Effect}
    (h : Counters cfg c) (step : Step w k cfg c input d effects) : Counters cfg d := by
  cases step
  case receive => exact h.receiveRecord fits ‹_›
  case malformedRecord => exact Counters.abort ‹_›
  case send =>
    rename_i chunks _ _ emit
    exact (h.sendChunks chunks).commit.emit emit
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight chunks _ _ emit
    exact (Counters.sentFlight (h.localFlight flight) (h.sendChunks chunks)).emit emit
  case abortNegotiation => exact Counters.abort ‹_›
  case invalidSelectedBinder => exact Counters.abort ‹_›
  case invalidSelectedBinderFlight => exact Counters.abort ‹_›
  case application => exact h.sendRecord ‹_›
  case earlyApplication bytes _ _ _ _ _ bound record _ =>
    obtain ⟨seq, _, s2⟩ := h.sendRecord record
    exact ⟨seq, Nat.lt_of_le_of_lt bound (earlyLimit_lt fits c), s2⟩
  case close =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancelClose =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancel =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case truncatedEnd => exact Counters.erase _
  case transportFailure => exact Counters.erase _
  case internalFailure => exact Counters.abort ‹_›
  all_goals exact h

/-! ## Reachable states and runs -/

theorem reachable_counters (fits : cfg.Fits) {e : Endpoint} (reach : Reachable w k cfg e) :
    Counters cfg e.connection := by
  induction reach with
  | initial => simp [Counters, SeqFits, initial, counterLimit, sequenceLimit]
  | step _ transition ih =>
    cases transition with
    | input c d pending effects value step _ => exact ih.step fits step
    | drain => exact ih
    | empty => exact ih

/-- Decision 1: every reachable state of a configuration that fits holds
its clock, sequence numbers and byte counters in their machine integers. -/
theorem reachable_fits (fits : cfg.Fits) {e : Endpoint} (reach : Reachable w k cfg e) :
    e.connection.Fits := by
  obtain ⟨⟨r, wr, er, ew⟩, sent, recv, skip⟩ := reachable_counters fits reach
  exact ⟨reachable_clock fits reach, r, wr, er, ew, sent, recv,
    Nat.lt_of_le_of_lt skip fits.earlySkip⟩

theorem Run.counters (r : Run w k cfg) (fits : cfg.Fits) (n : Nat) : Counters cfg (r.states n) := by
  induction n with
  | zero => rw [r.initial]; simp [Counters, SeqFits, counterLimit, sequenceLimit]
  | succ n ih => exact ih.step fits (r.step n)

/-- Decision 1: every state of every run of a configuration that fits. -/
theorem Run.fits (r : Run w k cfg) (fits : cfg.Fits) (n : Nat) : (r.states n).Fits := by
  obtain ⟨⟨rd, wr, er, ew⟩, sent, recv, skip⟩ := r.counters fits n
  exact ⟨r.clock fits n, rd, wr, er, ew, sent, recv, Nat.lt_of_le_of_lt skip fits.earlySkip⟩

/-! ## Witness -/

/-- Every state of the accepted handshake run fits. -/
theorem accepted_fits (n : Nat) : (HandshakeExample.acceptedRun.states n).Fits :=
  HandshakeExample.acceptedRun.fits config_fits n

#print axioms reachable_fits
#print axioms Run.fits
#print axioms accepted_fits

end

end TlsEngine
