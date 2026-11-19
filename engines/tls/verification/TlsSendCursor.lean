import TlsApplication
import TlsProgress

/-! # The send cursor (RFC 8446 section 5.1)

A handshake message is sent in records of at most 2^14 octets each, and a
Certificate can need more records than the output queue holds
(`Config.outputLimit`). A send therefore emits a prefix of its effects and
holds the rest in `State.outgoing`; `.flush` releases them, in order, a few
at a time, as the queue drains. The records are sealed when the message is
sent, with the keys and sequence numbers current then, so:

* the transcript, the sequence numbers and every key change happen once, at
  the send (`Step.flush_only`: a flush changes nothing but the held list);
* a held tail never moves under the next key epoch;
* every flush makes progress (`Step.flush_progress`) and every record keeps
  the 2^14 ceiling (`Step.wireBound`);
* while effects are held, no other record can be sent (`Step.send`,
  `Step.sendFlight`, `Step.application`, `Step.earlyApplication`,
  `Step.ccs`, `Step.close` and `Step.cancel` require an empty list), so
  records never interleave;
* the held list of one send is at most the records of that send plus three
  effects (`Step.send_outgoing_le`, `Step.sendFlight_outgoing_le`).

`send_any_limit` is the fix for the review finding: from an empty queue,
a send whose effects do not fit `outputLimit` still goes out, through
flushes and drains, and the caller observes exactly the effects of the
one-step send, in order, ending in the same state.
-/

namespace TlsEngine

noncomputable section

/-- Setting the held list to what it already is changes nothing. -/
theorem State.outgoing_self (s : State) {later : List Effect} (same : s.outgoing = later) :
    ({ s with outgoing := later } : State) = s := by
  subst same
  rfl

/-- Each record carries a nonempty fragment, so a send has at most one
record per octet. -/
theorem SendChunks.length_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    effects.length ≤ bytes.length := by
  induction sent with
  | done => simp
  | more _ _ _ chunk rest _ _ nonempty _ _ ih =>
    have : 0 < chunk.length := List.length_pos_iff.mpr nonempty
    simp only [List.length_cons, List.length_append]
    omega

theorem compatibilityEffects_length (w : Codec) (cfg : Config) (c : State) (messages : List Body) :
    (compatibilityEffects w cfg c messages).length ≤ 1 := by
  unfold compatibilityEffects
  split_ifs <;> simp

theorem messageEffects_length (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side)
    (m : Body) : (messageEffects w k cfg c s m).length ≤ 2 := by
  cases m <;> simp only [messageEffects] <;> (repeat' split) <;> simp

theorem LocalFlight.effects_length {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) : effects.length ≤ 2 * messages.length := by
  induction flight with
  | last => simpa using messageEffects_length _ _ _ _ _ _
  | more c _ m rest _ _ _ _ _ _ _ _ ih =>
    have := messageEffects_length w k cfg c cfg.side m
    simp only [List.length_append, List.length_cons]
    omega

/-- The held list after a send: at most one effect per encoded octet, plus
the compatibility record and two semantic effects. -/
theorem Step.send_outgoing_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {m : Body}
    {effects : List Effect} (step : Step w k cfg c (.send m) d effects) :
    d.outgoing.length ≤ (w.encode m).length + 3 := by
  rcases step.send_whole with ⟨_, chunks, sending, whole⟩ | none
  · have total := congrArg List.length whole
    have := sending.length_le
    have := compatibilityEffects_length w cfg c [m]
    have := messageEffects_length w k cfg c cfg.side m
    simp only [List.length_append] at total
    omega
  · rw [none]; simp

/-- The same for a flight: its encoded octets, one compatibility record and
two semantic effects per message. -/
theorem Step.sendFlight_outgoing_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (step : Step w k cfg c (.sendFlight messages) d effects) :
    d.outgoing.length ≤ (messages.flatMap w.encode).length + 1 + 2 * messages.length := by
  rcases step.sendFlight_whole with ⟨_, _, _, _, flight, sending, whole⟩ | none
  · have total := congrArg List.length whole
    have := sending.length_le
    have := compatibilityEffects_length w cfg c messages
    have := flight.effects_length
    simp only [List.length_append] at total
    omega
  · rw [none]; simp

/-- A flush changes nothing but the held list: no new record is sealed, no
sequence number moves and the transcript is untouched. -/
theorem Step.flush_only {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {effects : List Effect} (step : Step w k cfg c .flush d effects) :
    d = { c with outgoing := d.outgoing } := by
  cases step
  rfl

/-- Every flush releases at least one held effect, the oldest ones, in order. -/
theorem Step.flush_progress {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {effects : List Effect} (step : Step w k cfg c .flush d effects) :
    effects ≠ [] ∧ c.outgoing = effects ++ d.outgoing := by
  cases step
  exact ⟨‹_ ≠ []›, ‹c.outgoing = _ ++ _›⟩

/-- From an empty queue, flushing and draining one effect at a time
releases the whole held list in order, for any `outputLimit` of at least
one. -/
theorem flush_path {w : Codec} {k : Crypto} {cfg : Config} (room : 1 ≤ cfg.outputLimit) :
    ∀ (held : List Effect) (c : State), c.failed = false → c.outgoing = held →
      Path w k cfg ⟨c, []⟩ (held.flatMap fun _ => [.input .flush, .drain])
        (held.flatMap fun e => [.silent, .output (some e)]) ⟨{ c with outgoing := [] }, []⟩
  | [], c, _, empty => by
    have : ({ c with outgoing := [] } : State) = c := State.outgoing_self c empty
    rw [this]
    exact Path.nil _
  | e :: rest, c, running, held => by
    have step : Step w k cfg c .flush { c with outgoing := rest } [e] :=
      Step.flush c [e] rest running (by simp) (by simpa using held)
    have taken : Transition w k cfg ⟨c, []⟩ (.input .flush) .silent
        ⟨{ c with outgoing := rest }, [e]⟩ := by
      have t := Transition.input c { c with outgoing := rest } [] [e] .flush step
        (by simp [running]; omega)
      simpa [running] using t
    have drained : Transition w k cfg ⟨{ c with outgoing := rest }, [e]⟩ .drain
        (.output (some e)) ⟨{ c with outgoing := rest }, []⟩ :=
      Transition.drain _ e []
    have tail := flush_path (w := w) (k := k) room rest { c with outgoing := rest } running rfl
    exact Path.cons taken (Path.cons drained tail)

/-- RFC 8446 section 5.1, review finding S10: a send goes out whatever the
size of the output queue. Given the one-step send of `m` from an endpoint
with an empty queue and nothing held, the same input taken with every
effect held, then one flush and one drain per effect, reaches the same
state, and the caller observes exactly the one-step send's effects, in
order. Only `outputLimit ≥ 1` is needed. -/
theorem send_any_limit {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {m : Body}
    {effects : List Effect} (room : 1 ≤ cfg.outputLimit)
    (step : Step w k cfg c (.send m) d effects) (quiet : c.outgoing = [])
    (whole : d.outgoing = []) (running : d.failed = false) :
    Path w k cfg ⟨c, []⟩ (.input (.send m) :: effects.flatMap fun _ => [.input .flush, .drain])
      (.silent :: effects.flatMap fun e => [.silent, .output (some e)]) ⟨d, []⟩ := by
  have heldStep : Step w k cfg c (.send m) { d with outgoing := effects } [] := by
    cases step
    case send =>
      obtain ⟨sent, phase, chunkEffects, order, chunks, fewest, emit⟩ : ∃ sent phase chunkEffects,
          nextPhase w c cfg.side m = some phase ∧
          SendChunks w k cfg c (w.encode m) sent chunkEffects ∧
          chunkEffects.length ≤ ((w.encode m).length + 16383) / 16384 ∧
          Emit (commitMessage w k cfg sent cfg.side m phase)
            (chunkEffects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m)
            d effects :=
        ⟨_, _, _, ‹_›, ‹_›, ‹_›, ‹_›⟩
      have empty : (commitMessage w k cfg sent cfg.side m phase).outgoing = [] := by
        rw [commitMessage_outgoing, chunks.outgoing, quiet]
      have full := emit.whole empty
      rw [whole, List.append_nil] at full
      obtain ⟨_, _, same, _⟩ := emit.split
      have target : ({ d with outgoing := effects } : State) =
          { commitMessage w k cfg sent cfg.side m phase with outgoing := effects } := by
        rw [same]
      rw [target]
      refine Step.send c sent m phase chunkEffects ‹c.failed = false› ‹c.writeClosed = false› ‹c.writeCanceled = false›
        order ‹Good _› ‹SenderChecks _ _ _ _ _ _ _› ‹w.encodable m› chunks fewest quiet _ _ ?_
      rw [full]
      by_cases none : effects = []
      · subst none
        have shape : ({ commitMessage w k cfg sent cfg.side m phase with outgoing := [] } : State) =
            commitMessage w k cfg sent cfg.side m phase :=
          State.outgoing_self _ empty
        rw [shape]
        exact Emit.all _ _
      · have h := Emit.held (commitMessage w k cfg sent cfg.side m phase) [] effects none
        rw [List.nil_append] at h
        exact h
    case invalidSelectedBinder =>
      have erased := (‹Abort _ _ _ _ _ _ _›).erased
      rw [erased] at running
      cases running
  have first : Transition w k cfg ⟨c, []⟩ (.input (.send m)) .silent
      ⟨{ d with outgoing := effects }, []⟩ := by
    have t := Transition.input c { d with outgoing := effects } [] [] (.send m) heldStep
      (by simp)
    simpa using t
  have rest := flush_path (w := w) (k := k) room effects { d with outgoing := effects } running rfl
  have shape : ({ { d with outgoing := effects } with outgoing := [] } : State) = d :=
    State.outgoing_self d whole
  rw [shape] at rest
  exact Path.cons first rest

/-! ## Records of at most 2^14 octets (RFC 8446 section 5.1)

"The length MUST NOT exceed 2^14 bytes": every record carries at most
16,384 octets of the message, so a message of `n` octets needs at least
`⌈n / 2^14⌉` records, and under a protected write key it always has a send
in exactly that many. -/

/-- A record carries at most 2^14 octets of content. -/
theorem SendRecord.fragment_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes wire : Bytes} (sent : SendRecord w k cfg c kind bytes d wire) :
    bytes.length ≤ 16384 := by
  cases sent with
  | plain => assumption
  | encrypted =>
    have fits := ‹(inner _ _ _).length ≤ 16385›
    simp only [inner, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at fits
    omega

/-- A send needs at least one record per 2^14 octets. -/
theorem SendChunks.records_needed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    bytes.length ≤ 16384 * effects.length := by
  induction sent with
  | done => simp
  | more _ _ _ chunk rest _ _ _ record _ ih =>
    have := record.fragment_le
    simp only [List.length_append, List.length_cons]
    omega

/-- `bumpWrite` moves exactly the key `writeTraffic` reads. -/
theorem writeTraffic_bumpWrite (cfg : Config) (c : State) :
    writeTraffic cfg (bumpWrite cfg c 22) = bump (writeTraffic cfg c) := by
  by_cases early : cfg.side = .client ∧ c.earlyOffered = true ∧ c.retry = none ∧
      c.earlyEnded = false ∧ c.earlyWrite.isSome
  · unfold writeTraffic bumpWrite
    obtain ⟨side, offered, retry, ended, some⟩ := early
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp some
    simp [side, offered, retry, ended, ht]
  · have early' : ¬ (((22 : UInt8) ≠ 21 ∨ (cfg.side = .client ∧ c.earlyAccepted = true)) ∧
        cfg.side = .client ∧ c.earlyOffered = true ∧
        c.retry = none ∧ c.earlyEnded = false ∧ c.earlyWrite.isSome) := fun h => early h.2
    have hb : bumpWrite cfg c 22 = { c with write := bump c.write } := by
      unfold bumpWrite; simp only [early', ↓reduceIte]
    rw [hb]
    unfold writeTraffic
    dsimp only
    simp only [early, ↓reduceIte]

/-- `bumpWrite` moves exactly the key `recordTraffic` seals a record of
that kind with, alerts included (section 5.3; Appendices A.1 and A.2). -/
theorem recordTraffic_bumpWrite (cfg : Config) (c : State) (kind : UInt8) :
    recordTraffic cfg (bumpWrite cfg c kind) kind = bump (recordTraffic cfg c kind) := by
  unfold recordTraffic bumpWrite writeTraffic
  cases hw : c.earlyWrite <;> split_ifs <;> simp_all

/-- The suite a record is sealed under does not move with the counters. -/
theorem trafficSuite_bumpWrite (cfg : Config) (c : State) (kind : UInt8) (t : Traffic) :
    trafficSuite (bumpWrite cfg c kind) t = trafficSuite c t := by
  unfold bumpWrite
  split <;> rfl

theorem bump_sequence (t : Traffic) (protected_ : t.epoch ≠ .plaintext) :
    (bump t).sequence = t.sequence + 1 := by
  unfold bump; simp [protected_]

/-- RFC 8446 section 5.1: under a protected write key with room for its
records and one more (the alert reserve, `recordReserve 22`), a handshake
message of any length has a send in records of 2^14
octets, `⌈n / 2^14⌉` of them, each sealed with the next sequence number.
The state after it is the write key moved once per record. -/
theorem SendChunks.exists_records {w : Codec} {k : Crypto} {cfg : Config} (aead : AeadServicesOk k)
    {info : SuiteInfo} (limit : info.recordLimit ≤ 2 ^ 64) :
    ∀ (n : Nat) (bytes : Bytes) (c : State), bytes.length ≤ 16384 * n →
      k.suite (trafficSuite c (writeTraffic cfg c)) = some info →
      (writeTraffic cfg c).epoch ≠ .plaintext →
      (writeTraffic cfg c).sequence + (bytes.length + 16383) / 16384 < info.recordLimit →
      ∃ effects, SendChunks w k cfg c bytes
          ((fun s => bumpWrite cfg s 22)^[(bytes.length + 16383) / 16384] c) effects ∧
        effects.length = (bytes.length + 16383) / 16384
  | n, [], c, _, _, _, _ => ⟨[], SendChunks.done c, rfl⟩
  | 0, b :: bs, c, short, _, _, _ => by simp at short
  | n + 1, b :: bs, c, short, suite, protected_, room => by
    have record_ : recordTraffic cfg c 22 = writeTraffic cfg c := by simp [recordTraffic]
    set bytes := b :: bs with hbytes
    set chunk := bytes.take 16384
    set rest := bytes.drop 16384
    have split : bytes = chunk ++ rest := (List.take_append_drop _ _).symm
    have chunkLen : chunk.length ≤ 16384 := by simp [chunk]
    have restLen : rest.length = bytes.length - 16384 := by simp [rest]
    have pos : 0 < bytes.length := by simp [hbytes]
    have count : (bytes.length + 16383) / 16384 = (rest.length + 16383) / 16384 + 1 := by
      rw [restLen]; omega
    have chunkNe : chunk ≠ [] := by
      simp [chunk, hbytes]
    obtain ⟨expansion, sealLen⟩ :=
      aead (trafficSuite c (recordTraffic cfg c 22)) info (by rw [record_]; exact suite)
    have record : SendRecord w k cfg c 22 chunk (bumpWrite cfg c 22)
        (w.recordBytes ⟨23, 0x0303, k.aeadSeal (trafficSuite c (recordTraffic cfg c 22))
          (keyBytes w k c (recordTraffic cfg c 22) info) (nonce w k c (recordTraffic cfg c 22) info)
          (w.header 23 0x0303 ((inner 22 chunk 0).length + info.expansion)) (inner 22 chunk 0)⟩) := by
      refine SendRecord.encrypted c 22 chunk 0 info _ (by rw [record_]; exact suite)
        (by rw [record_]; exact protected_) (by decide) ?_ ?_ ?_
        (fun _ => chunkNe) rfl ?_ ⟨Or.inr (Or.inl rfl), fun _ => chunkNe, fun h => absurd h (by decide)⟩
      · rw [record_]; omega
      · rw [record_, recordReserve_handshake]; omega
      · simp only [inner, List.length_append, List.length_singleton, List.length_replicate]
        omega
      · rw [sealLen]
        simp only [inner, List.length_append, List.length_singleton, List.length_replicate]
        omega
    have suite' : k.suite (trafficSuite (bumpWrite cfg c 22) (writeTraffic cfg (bumpWrite cfg c 22))) =
        some info := by
      rw [writeTraffic_bumpWrite, trafficSuite_bumpWrite]
      unfold trafficSuite at suite ⊢
      rw [bump_epoch]; exact suite
    have protected' : (writeTraffic cfg (bumpWrite cfg c 22)).epoch ≠ .plaintext := by
      rw [writeTraffic_bumpWrite, bump_epoch]; exact protected_
    have room' : (writeTraffic cfg (bumpWrite cfg c 22)).sequence + (rest.length + 16383) / 16384 <
        info.recordLimit := by
      rw [writeTraffic_bumpWrite, bump_sequence _ protected_]; omega
    obtain ⟨effects, chunks, len⟩ :=
      SendChunks.exists_records aead limit n rest (bumpWrite cfg c 22) (by rw [restLen]; omega)
        suite' protected' room'
    have more := SendChunks.more c _ _ chunk rest _ effects chunkNe record chunks
    rw [← split] at more
    have state : (fun s => bumpWrite cfg s 22)^[(bytes.length + 16383) / 16384] c =
        (fun s => bumpWrite cfg s 22)^[(rest.length + 16383) / 16384] (bumpWrite cfg c 22) := by
      rw [count, Function.iterate_succ_apply]
    rw [state]
    exact ⟨_, more, by simp [len, count]⟩

#print axioms SendRecord.fragment_le
#print axioms SendChunks.records_needed
#print axioms SendChunks.exists_records
#print axioms SendChunks.length_le
#print axioms Step.send_outgoing_le
#print axioms Step.sendFlight_outgoing_le
#print axioms Step.flush_only
#print axioms Step.flush_progress
#print axioms flush_path
#print axioms send_any_limit

end

end TlsEngine
