import TlsInvariant

/-! # TLS endpoint: no deadlock (spec done check 4)

From every reachable endpoint the engine can make progress, and it never
refuses what it does not choose. `reachable_no_deadlock`: drain the effect
queue, then any record from the transport, the transport's end, or a clock
tick is taken. Nothing is assumed about the record: every byte string has a
transition, as an accepted record, an ignored one, or a fatal alert.

Three facts carry it:

* `Step.record_exists`, `Step.transportEnd_exists`: the receive relations
  are total on states that keep the invariant. This is where the codec and
  AEAD clauses of `Supported` are used: a decoder that consumes nothing or a
  seal that overruns the record limit would leave no transition.
* `Step.record_effects`: one record adds at most `Config.ticketLimit + 6`
  effects, which `Supported` keeps within `Config.outputLimit`.
* `Path.drain`: a nonempty queue always drains.

Local sends are choices of the upper layer and are enabled by the handshake
order, so they are not total and are not part of this statement.
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! ## How many effects one record can add -/

/-- Effects the connection can still owe the queue: a ticket effect for each
ticket still storable, and the two effects of handshake completion. -/
def room (cfg : Config) (c : State) : Nat :=
  (cfg.ticketLimit - c.ticketNonces.length) + (if c.phase = .connected then 0 else 2)

theorem room_le (cfg : Config) (c : State) : room cfg c ≤ cfg.ticketLimit + 2 := by
  unfold room
  split <;> omega

theorem nextPhase_connected {w : Codec} {c : State} {s : Side} {m : Body} {phase : Phase}
    (order : nextPhase w c s m = some phase) (connected : c.phase = .connected) :
    phase = .connected := by
  replace order := order.symm
  cases m <;> cases s <;> simp only [nextPhase, connected] at order
  all_goals (try split at order)
  all_goals simp_all

theorem applyMessage_ticketNonces (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (other : ∀ t, m ≠ .newSessionTicket t) :
    (applyMessage w k cfg c s m).ticketNonces = c.ticketNonces := by
  cases m with
  | newSessionTicket t => exact absurd rfl (other t)
  | _ =>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse]
    all_goals ((repeat' split) <;> rfl)

theorem commitMessage_ticketNonces (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (s : Side) (m : Body) (phase : Phase) :
    (commitMessage w k cfg c s m phase).ticketNonces = (applyMessage w k cfg c s m).ticketNonces :=
  commitMessage_proj (fun u => u.ticketNonces) (fun _ _ => rfl) (fun _ _ _ => rfl)
    w k cfg c s m phase

/-- An accepted message pays for its effects out of `room`. -/
theorem ReceiveHandshake.room {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {m : Body}
    {rest : Bytes} {effects : List Effect} (received : ReceiveHandshake w k cfg c m rest d effects) :
    effects.length + room cfg d ≤ room cfg c := by
  cases received
  rename_i phase order _ _
  unfold TlsEngine.room
  rw [commitMessage_phase, commitMessage_ticketNonces]
  have stays := nextPhase_connected order
  have quiet : (∀ t, m ≠ .newSessionTicket t) →
      messageEffects w k cfg c cfg.side.peer m = [] →
      (messageEffects w k cfg c cfg.side.peer m).length +
        (cfg.ticketLimit - (applyMessage w k cfg c cfg.side.peer m).ticketNonces.length +
          if phase = .connected then 0 else 2) ≤
      cfg.ticketLimit - c.ticketNonces.length + if c.phase = .connected then 0 else 2 := by
    intro other silent
    rw [silent, applyMessage_ticketNonces _ _ _ _ _ _ other]
    by_cases connected : c.phase = .connected
    · simp [connected, stays connected]
    · simp only [connected, ite_false, List.length_nil, Nat.zero_add]
      split <;> omega
  cases m with
  | finished verifyData =>
    by_cases silent : messageEffects w k cfg c cfg.side.peer (.finished verifyData) = []
    · exact quiet (by intro t h; cases h) silent
    · have client : cfg.side.peer = .client ∧ c.phase ≠ .connected := by
        by_contra other
        exact silent (by simp [messageEffects, other])
      have done : phase = .connected := by
        rw [client.1] at order
        replace order := order.symm
        cases hp : c.phase <;> simp only [nextPhase, hp] at order
        all_goals (try split at order)
        all_goals simp_all
      have few : (messageEffects w k cfg c cfg.side.peer (.finished verifyData)).length ≤ 2 := by
        have shape : ∀ (P Q : Prop) (dp : Decidable P) (dq : Decidable Q) (a b : Effect),
            (@ite _ P dp ([a] ++ @ite _ Q dq [b] []) []).length ≤ 2 := by
          intro P Q dp dq a b
          by_cases p : P <;> by_cases q : Q <;> simp [p, q]
        simp only [messageEffects]
        exact shape _ _ _ _ _ _
      rw [applyMessage_ticketNonces _ _ _ _ _ _ (by intro t h; cases h)]
      simp only [done, client.2, ite_true, ite_false]
      omega
  | newSessionTicket t =>
    have same : phase = c.phase := by
      replace order := order.symm
      cases hs : cfg.side.peer <;> simp only [nextPhase, hs] at order
      all_goals (try split at order)
      all_goals simp_all
    subst same
    by_cases under : c.ticketNonces.length < cfg.ticketLimit
    · have few : (messageEffects w k cfg c cfg.side.peer (.newSessionTicket t)).length ≤ 1 := by
        simp only [messageEffects]
        split <;> simp
      have grown : (applyMessage w k cfg c cfg.side.peer (.newSessionTicket t)).ticketNonces.length =
          c.ticketNonces.length + 1 := by
        simp [applyMessage, under]
      rw [grown]
      omega
    · have none : messageEffects w k cfg c cfg.side.peer (.newSessionTicket t) = [] := by
        simp [messageEffects, under]
      have kept : (applyMessage w k cfg c cfg.side.peer (.newSessionTicket t)).ticketNonces =
          c.ticketNonces := by
        simp [applyMessage, under]
      rw [none, kept]
      simp
  | clientHello _ => exact quiet (by intro t h; cases h) rfl
  | serverHello _ => exact quiet (by intro t h; cases h) rfl
  | encryptedExtensions _ => exact quiet (by intro t h; cases h) rfl
  | certificateRequest _ => exact quiet (by intro t h; cases h) rfl
  | certificate _ => exact quiet (by intro t h; cases h) rfl
  | certificateVerify _ => exact quiet (by intro t h; cases h) rfl
  | endOfEarlyData => exact quiet (by intro t h; cases h) rfl
  | keyUpdate _ => exact quiet (by intro t h; cases h) rfl

theorem Consume.length_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {bytes : Bytes}
    {effects : List Effect} (consumed : Consume w k cfg c bytes d effects work) :
    effects.length ≤ room cfg c + 4 := by
  induction consumed with
  | empty => simp
  | «prefix» => simp
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    have paid := received.room
    simp only [List.length_append]
    omega
  | malformed _ _ _ _ _ _ _ _ abort => exact Nat.le_trans abort.length_le (Nat.le_add_left _ _)
  | unknown _ _ _ _ _ _ _ _ abort => exact Nat.le_trans abort.length_le (Nat.le_add_left _ _)
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact Nat.le_trans abort.length_le (Nat.le_add_left _ _)
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact Nat.le_trans abort.length_le (Nat.le_add_left _ _)
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact Nat.le_trans abort.length_le (Nat.le_add_left _ _)

theorem Deliver.length_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {kind : UInt8}
    {bytes : Bytes} {effects : List Effect} (delivered : Deliver w k cfg c kind bytes d effects) :
    effects.length ≤ room cfg c + 4 := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact consumed.length_le
  case rejected =>
    exact Nat.le_trans (Abort.length_le (by assumption)) (Nat.le_add_left _ _)
  case canceledRejected =>
    exact Nat.le_trans (Abort.length_le (by assumption)) (Nat.le_add_left _ _)
  all_goals
    simp only [List.length_cons, List.length_nil]
    omega

theorem room_bumpRead (cfg : Config) (c : State) : room cfg (bumpRead cfg c) = room cfg c := by
  unfold bumpRead
  split <;> rfl

theorem ReceiveRecord.length_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {r : TLSPlaintext} {effects : List Effect} (received : ReceiveRecord w k cfg c r d effects) :
    effects.length ≤ room cfg c + 4 := by
  cases received
  case ccs => simp
  case plain =>
    rename_i delivered
    exact delivered.length_le
  case encrypted =>
    rename_i delivered
    have bound := delivered.length_le
    rw [room_bumpRead] at bound
    exact bound
  case skip => simp
  all_goals
    exact Nat.le_trans (Abort.length_le (by assumption)) (Nat.le_add_left _ _)

/-- RFC 8446 sections 4.6.1 and 6.2: one record adds at most a ticket effect
per storable ticket, the two completion effects, and the four effects of a
fatal alert. -/
theorem Step.record_effects {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {wire : Bytes}
    {effects : List Effect} (step : Step w k cfg c (.record wire) d effects) :
    effects.length ≤ cfg.ticketLimit + 6 := by
  have limit := room_le cfg c
  cases step
  case receive =>
    rename_i received
    have := received.length_le
    omega
  case malformedRecord =>
    have := Abort.length_le (w := w) (k := k) (cfg := cfg) (by assumption)
    omega
  case ignored => simp

/-! ## The receive relations are total -/

/-- RFC 8446 section 5.1: every handshake byte string is consumed. A
buffer whose header promises more octets is kept; each whole message is
accepted or draws a fatal alert, and consuming the rest terminates because
every message spends at least its four-octet header. -/
theorem Consume.exists (w : Codec) (k : Crypto) (cfg : Config) (framing : CodecFraming w)
    (aead : AeadServicesOk k) :
    ∀ (n : Nat) (bytes : Bytes), bytes.length ≤ n →
      ∀ c : State, ∃ d effects work, Consume w k cfg c bytes d effects work := by
  intro n
  induction n with
  | zero =>
    intro bytes short c
    have empty : bytes = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp short)
    subst empty
    exact ⟨_, _, _, Consume.empty c⟩
  | succ n ih =>
    intro bytes short c
    by_cases empty : bytes = []
    · subst empty
      exact ⟨_, _, _, Consume.empty c⟩
    rcases frame_or_incomplete bytes with ⟨frame, rest, framed⟩ | incomplete
    swap
    · exact ⟨_, _, _, Consume.prefix c bytes empty incomplete⟩
    cases decoded : w.decode frame with
    | incomplete => exact absurd decoded (framing.2 frame framed.2)
    | malformed =>
      obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 50
      exact ⟨_, _, _, Consume.malformed c _ bytes frame rest effects framed decoded abort⟩
    | unexpected =>
      obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 10
      exact ⟨_, _, _, Consume.unknown c _ bytes frame rest effects framed decoded abort⟩
    | message m rest' =>
      obtain ⟨rfl, -⟩ := framing.whole framed decoded
      rcases fault_cases (handshakeChecks w k cfg c cfg.side.peer m) with good | ⟨a, bad⟩
      · by_cases split : boundaryMessage m = true ∧ rest ≠ []
        · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 10
          exact ⟨_, _, _,
            Consume.boundary c _ bytes frame rest m effects framed decoded split.1 split.2 abort⟩
        · have ordered : (nextPhase w c cfg.side.peer m).isSome :=
            good ((nextPhase w c cfg.side.peer m).isSome, 10) (by simp [handshakeChecks])
          obtain ⟨phase, order⟩ := Option.isSome_iff_exists.mp ordered
          have aligned : boundaryMessage m = true → rest = [] := by
            intro boundary
            by_contra more
            exact split ⟨boundary, more⟩
          have accept := ReceiveHandshake.accept (w := w) (k := k) (cfg := cfg) c m rest phase
            order good aligned
          have shorter : rest.length ≤ n := by
            have := framed.four
            omega
          obtain ⟨e, tail, work, consumed⟩ :=
            ih rest shorter (commitMessage w k cfg c cfg.side.peer m phase)
          exact ⟨e, _, _, Consume.message c _ e bytes frame rest m _ tail work framed decoded accept
            consumed⟩
      · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c a
        exact ⟨_, _, _, Consume.rejected c _ bytes frame rest m a effects framed decoded bad abort⟩

/-- RFC 8446 sections 5.1 and 6: every record content of every type is
delivered, ignored after cancellation, or rejected with a fatal alert. -/
theorem Deliver.exists (w : Codec) (k : Crypto) (cfg : Config) (framing : CodecFraming w)
    (aead : AeadServicesOk k) (c : State) (kind : UInt8) (bytes : Bytes) :
    ∃ d effects, Deliver w k cfg c kind bytes d effects := by
  by_cases alert : kind = 21
  · subst alert
    rcases fault_cases (contentChecks w cfg c 21 bytes) with good | ⟨a, bad⟩
    · have parsed : (decodeAlert bytes).isSome :=
        good (((21 : UInt8) = 21 → (decodeAlert bytes).isSome), 50) (by simp [contentChecks]) rfl
      obtain ⟨message, found⟩ := Option.isSome_iff_exists.mp parsed
      by_cases closing : message.description = 0
      · exact ⟨_, _, Deliver.closure c bytes message good found closing⟩
      by_cases canceling : message.description = 90
      · exact ⟨_, _, Deliver.canceled c bytes message good found canceling⟩
      exact ⟨_, _, Deliver.fatal c bytes message good found closing canceling⟩
    · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c a
      exact ⟨_, _, Deliver.rejected c _ 21 bytes a effects (Or.inr rfl) bad abort⟩
  · by_cases canceled : c.readCanceled = true
    · rcases fault_cases (shapeChecks c kind bytes) with good | ⟨a, bad⟩
      · exact ⟨_, _, Deliver.canceledData c kind bytes canceled alert good⟩
      · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c a
        exact ⟨_, _, Deliver.canceledRejected c _ kind bytes a effects canceled alert bad abort⟩
    have reading : c.readCanceled = false := by simpa using canceled
    rcases fault_cases (contentChecks w cfg c kind bytes) with good | ⟨a, bad⟩
    · have typed : kind = 21 ∨ kind = 22 ∨ kind = 23 :=
        good ((kind = 21 ∨ kind = 22 ∨ kind = 23), 10) (by simp [contentChecks])
      rcases typed with isAlert | handshake | application
      · exact absurd isAlert alert
      · subst handshake
        obtain ⟨d, effects, work, consumed⟩ :=
          Consume.exists w k cfg framing aead _ (c.incomingFragment ++ bytes) (Nat.le_refl _) c
        exact ⟨_, _, Deliver.handshake c d bytes effects work reading good consumed⟩
      · subst application
        exact ⟨_, _, Deliver.application c bytes good reading⟩
    · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c a
      exact ⟨_, _, Deliver.rejected c _ kind bytes a effects (Or.inl reading) bad abort⟩

theorem readTraffic_of_not_accepted (cfg : Config) (c : State) (declined : c.earlyAccepted = false) :
    readTraffic cfg c = c.read := by
  simp [readTraffic, declined]

/-- A state that keeps the invariant and reads under a key knows its suite. -/
theorem KeysKnown.suite {k : Crypto} {cfg : Config} {c : State} (known : KeysKnown k c)
    (keyed : (readTraffic cfg c).epoch ≠ .plaintext) : ∃ info, k.suite c.suite = some info := by
  rcases known with ⟨_, plain, declined, _⟩ | ⟨implemented, _⟩
  · rw [readTraffic_of_not_accepted cfg c declined] at keyed
    exact absurd plain keyed
  · exact Option.isSome_iff_exists.mp implemented

theorem KeysKnown.noServerHello {k : Crypto} {c : State} (known : KeysKnown k c)
    (plain : c.read.epoch = .plaintext) : c.serverHello = none := by
  rcases known with ⟨_, _, _, _, _, none⟩ | ⟨_, _, keyed⟩
  · exact none
  · exact absurd plain keyed

/-- RFC 8446 sections 5.1 through 5.4: every well-framed record has a
transition. It is accepted, skipped as rejected early data within the
budget, or answered with the alert its failure names. -/
theorem ReceiveRecord.exists (w : Codec) (k : Crypto) (cfg : Config) (framing : CodecFraming w)
    (aead : AeadServicesOk k) (c : State) (known : KeysKnown k c) (r : TLSPlaintext) :
    ∃ d effects, ReceiveRecord w k cfg c r d effects := by
  by_cases spent : (readTraffic cfg c).sequence ≥ 2 ^ 64
  · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 80
    exact ⟨_, _, ReceiveRecord.exhausted c _ r effects spent abort⟩
  have fresh : (readTraffic cfg c).sequence < 2 ^ 64 := by omega
  -- Skipping within or past the budget, once the record is known to be skippable.
  have skipOrFail : Skippable cfg c r → r.fragment.length ≤ 16640 →
      (c.serverHello = none ∨ c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info →
        k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
          (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none) →
      ∃ d effects, ReceiveRecord w k cfg c r d effects := by
    intro skippable short unread
    by_cases fits : c.earlySkipped + r.fragment.length ≤ cfg.earlySkipLimit
    · exact ⟨_, _, ReceiveRecord.skip c r skippable short unread fits⟩
    · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 10
      exact ⟨_, _, ReceiveRecord.skipExceeded c _ r effects skippable short unread (by omega) abort⟩
  rcases fault_cases (recordChecks cfg c r) with good | ⟨a, bad⟩
  swap
  · by_cases skippable : Skippable cfg c r ∧ r.fragment.length ≤ 16640
    · obtain ⟨skippable, short⟩ := skippable
      have declined : c.earlyAccepted = false := skippable.2.2.1
      have application : r.ctype = 23 := skippable.2.2.2.2.2.1
      have plain : c.read.epoch = .plaintext := by
        by_contra keyed
        have good : Good (recordChecks cfg c r) := by
          simp only [recordChecks, good_cons, good_nil, and_true,
            readTraffic_of_not_accepted cfg c declined, application]
          simp [keyed, short]
        rw [(fault_eq_none _).mpr good] at bad
        cases bad
      exact skipOrFail skippable short (Or.inl (known.noServerHello plain))
    · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c a
      refine ⟨_, _, ReceiveRecord.badHeader c _ r a effects bad ?_ abort⟩
      by_cases skippable' : Skippable cfg c r
      · exact Or.inr (by
          have : ¬ r.fragment.length ≤ 16640 := fun short => skippable ⟨skippable', short⟩
          omega)
      · exact Or.inl skippable'
  have checks := good
  simp only [recordChecks, good_cons, good_nil, and_true] at checks
  obtain ⟨_, sized, _, typed⟩ := checks
  by_cases ccs : r.ctype = 20
  · exact ⟨_, _, ReceiveRecord.ccs c r ccs good⟩
  by_cases plain : (readTraffic cfg c).epoch = .plaintext
  · obtain ⟨d, effects, delivered⟩ := Deliver.exists w k cfg framing aead c r.ctype r.fragment
    exact ⟨_, _, ReceiveRecord.plain c d r effects ccs good plain delivered⟩
  have application : r.ctype = 23 := (typed plain).resolve_left ccs
  have short : r.fragment.length ≤ 16640 := by
    simpa [plain, ccs] using sized
  obtain ⟨info, suite⟩ := known.suite plain
  cases opened : k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
      (nonce w k c (readTraffic cfg c) info)
      (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment with
  | some clear =>
    by_cases long : clear.length > 16385
    · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 22
      exact ⟨_, _, ReceiveRecord.badInner c _ r info clear 22 effects good application suite opened
        (by simp [long]) abort⟩
    cases parts : splitInner clear with
    | none =>
      obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 10
      exact ⟨_, _, ReceiveRecord.badInner c _ r info clear 10 effects good application suite opened
        (by simp [long, parts]) abort⟩
    | some pair =>
      obtain ⟨kind, content⟩ := pair
      obtain ⟨d, effects, delivered⟩ := Deliver.exists w k cfg framing aead
        (bumpRead cfg { c with earlySkipEnded := true }) kind content
      exact ⟨_, _, ReceiveRecord.encrypted c d r info clear content kind effects good application
        suite plain fresh opened (by omega) parts delivered⟩
  | none =>
    by_cases skippable : Skippable cfg c r
    · have declined : c.earlyAccepted = false := skippable.2.2.1
      refine skipOrFail skippable short
        (Or.inr ⟨by rw [← readTraffic_of_not_accepted cfg c declined]; exact fresh, ?_⟩)
      intro other found
      rw [suite] at found
      cases found
      rw [readTraffic_of_not_accepted cfg c declined] at opened
      exact opened
    · obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 20
      exact ⟨_, _, ReceiveRecord.badMac c _ r info effects good application suite plain skippable
        opened abort⟩

/-- RFC 8446 sections 4.4.4, 4.2.10, 5.3 and 6.2: an endpoint reads a record
unless it is in one of the windows of `ReadsRecords` (a client between the
server's Finished and its own, a server that owes its hello reply, or any
endpoint holding a record it sealed), or it has stopped reading, in which
case the record is ignored. -/
def Reading (cfg : Config) (c : State) : Prop :=
  ReadsRecords cfg c ∨ (c.failed = true ∨ c.readClosed = true)

/-- Every byte string the transport hands over as a record, when the endpoint
reads, has a step. -/
theorem Step.record_exists {w : Codec} {k : Crypto} {cfg : Config} (framing : CodecFraming w)
    (aead : AeadServicesOk k) {c : State} (inv : Inv k cfg c)
    (reads : Reading cfg c) (wire : Bytes) :
    ∃ d effects, Step w k cfg c (.record wire) d effects := by
  by_cases stopped : c.failed = true ∨ c.readClosed = true
  · exact ⟨_, _, Step.ignored c wire stopped⟩
  have reads : ReadsRecords cfg c := by
    rcases reads with reads | stops
    · exact reads
    · exact absurd stops stopped
  have running : c.failed = false := by
    by_contra failed
    exact stopped (Or.inl (by simpa using failed))
  have reading : c.readClosed = false := by
    by_contra closed
    exact stopped (Or.inr (by simpa using closed))
  cases parsed : decodeRecord wire with
  | error alert =>
    obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c alert
    exact ⟨_, _, Step.malformedRecord c _ wire alert effects running reading reads parsed abort⟩
  | ok r =>
    obtain ⟨d, effects, received⟩ := ReceiveRecord.exists w k cfg framing aead c inv.1 r
    exact ⟨_, _, Step.receive c d wire r effects running reading reads parsed received⟩

/-- The end of the transport always has a step: a clean end after the
peer's close_notify, a truncation otherwise (RFC 8446 section 6.1). -/
theorem Step.transportEnd_exists {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    (inv : Inv k cfg c) : ∃ d effects, Step w k cfg c .transportEnd d effects ∧ effects.length ≤ 3 := by
  by_cases closed : c.readClosed = true
  · exact ⟨_, _, Step.cleanEnd c closed, by simp⟩
  have reading : c.readClosed = false := by simpa using closed
  have running : c.failed = false := by
    by_contra failed
    exact closed (inv.2.1 (by simpa using failed))
  exact ⟨_, _, Step.truncatedEnd c reading running, by simp⟩

/-- A failed write side never waits for an impossible alert send. -/
theorem Step.transportFailure_exists (w : Codec) (k : Crypto) (cfg : Config) (c : State) :
    ∃ d effects, Step w k cfg c .transportFailure d effects ∧ effects.length ≤ 3 := by
  refine ⟨_, _, Step.transportFailure c, ?_⟩
  cases c.failed <;> cases c.readClosed <;> simp

/-! ## Progress at the interface -/

/-- Inputs the endpoint does not choose: what the transport delivers, and
the passing of time. -/
inductive Arrives : Input → Prop where
  | record (wire : Bytes) : Arrives (.record wire)
  | transportEnd : Arrives .transportEnd
  | transportFailure : Arrives .transportFailure
  | tick (elapsedMs : Nat) : Arrives (.tick elapsedMs)

/-- A finite run of the interface. -/
inductive Path (w : Codec) (k : Crypto) (cfg : Config) :
    Endpoint → List Action → List Observation → Endpoint → Prop where
  | nil (e : Endpoint) : Path w k cfg e [] [] e
  | cons {e e' e'' : Endpoint} {a : Action} {o : Observation} {actions : List Action}
      {observations : List Observation} :
      Transition w k cfg e a o e' → Path w k cfg e' actions observations e'' →
      Path w k cfg e (a :: actions) (o :: observations) e''

theorem Path.append {w : Codec} {k : Crypto} {cfg : Config} {e e' e'' : Endpoint}
    {xs ys : List Action} {os ps : List Observation} (first : Path w k cfg e xs os e')
    (second : Path w k cfg e' ys ps e'') : Path w k cfg e (xs ++ ys) (os ++ ps) e'' := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact Path.cons head (ih second)

theorem Path.reachable {w : Codec} {k : Crypto} {cfg : Config} {e e' : Endpoint}
    {actions : List Action} {observations : List Observation}
    (path : Path w k cfg e actions observations e') (reach : Reachable w k cfg e) :
    Reachable w k cfg e' := by
  induction path with
  | nil => exact reach
  | cons head _ ih => exact ih (Reachable.step reach head)

/-- A queue of any length drains, oldest effect first, and the connection
state does not move. -/
theorem Path.drain (w : Codec) (k : Crypto) (cfg : Config) (c : State) (pending : List Effect) :
    Path w k cfg ⟨c, pending⟩ (List.replicate pending.length .drain)
      (pending.map fun effect => .output (some effect)) ⟨c, []⟩ := by
  induction pending with
  | nil => exact Path.nil _
  | cons effect rest ih => exact Path.cons (Transition.drain c effect rest) ih

/-- Whether the endpoint reads this arrival now: every arrival except a
record it leaves in the transport (`ReadsRecords`). -/
def ReadsArrival (cfg : Config) (c : State) : Input → Prop
  | .record _ => Reading cfg c
  | _ => True

/-- With room for one record's effects, anything that arrives is taken at
once, unless it is a record the endpoint does not yet read. -/
theorem reachable_takes_arrival {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e)
    {input : Input} (arrives : Arrives input) (reads : ReadsArrival cfg e.connection input)
    (space : e.output.length + (cfg.ticketLimit + 6) ≤ cfg.outputLimit)
    (clock : ∀ elapsed, input = .tick elapsed → e.connection.nowMs + elapsed < clockLimit) :
    ∃ e', Transition w k cfg e (.input input) .silent e' := by
  have framing : CodecFraming w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have aead : AeadServicesOk k := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨inv, _⟩ := reach.inv
  obtain ⟨c, pending⟩ := e
  have admit : ∀ (d : State) (effects : List Effect), Step w k cfg c input d effects →
      effects.length ≤ cfg.ticketLimit + 6 →
      ∃ e', Transition w k cfg ⟨c, pending⟩ (.input input) .silent e' := by
    intro d effects step few
    refine ⟨_, Transition.input c d pending effects input step ?_⟩
    simp only at space
    have := queueAfter_length_le c d pending effects
    omega
  cases arrives with
  | record wire =>
    obtain ⟨d, effects, step⟩ := Step.record_exists framing aead inv reads wire
    exact admit d effects step step.record_effects
  | transportEnd =>
    obtain ⟨d, effects, step, few⟩ := Step.transportEnd_exists inv
    exact admit d effects step (by omega)
  | transportFailure =>
    obtain ⟨d, effects, step, few⟩ := Step.transportFailure_exists w k cfg c
    exact admit d effects step (by omega)
  | tick elapsed => exact admit _ _ (Step.tick c elapsed (clock elapsed rfl)) (by simp)

/-- What the endpoint does itself before an arrival it does not yet read.
Only a record reaching a client that owes its Finished flight waits; the
local step that always exists then is a fatal internal_error, after which the
record is read and ignored. The client's actual obligation to send its flight
is `Obligation`; this is the step that exists from every state. -/
def owed (cfg : Config) (c : State) (input : Input) : List Action :=
  if ReadsArrival cfg c input then [] else [.input .internalFailure]

theorem readsArrival_of_failed {cfg : Config} {c : State} (failed : c.failed = true)
    (input : Input) : ReadsArrival cfg c input := by
  cases input
  case record => exact Or.inr (Or.inl failed)
  all_goals trivial

/-- Spec done check 4. From every reachable endpoint, drain the queue and
the next arrival is taken: a record of any bytes, the transport's end, or a
clock tick. No hypothesis says the arrival is well formed or that its
effects fit. A tick is taken assuming the clock does not overflow
(decision 1): one that would pass `clockLimit` has no step. A record reaching a client between the server's Finished and its
own waits for one local step first (`owed`, RFC 8446 section 4.4.4). -/
theorem reachable_no_deadlock {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e)
    {input : Input} (arrives : Arrives input)
    (clock : ∀ elapsed, input = .tick elapsed → e.connection.nowMs + elapsed < clockLimit) :
    ∃ e', Path w k cfg e
      (List.replicate e.output.length .drain ++ owed cfg e.connection input ++ [.input input])
      ((e.output.map fun effect => .output (some effect)) ++
        (owed cfg e.connection input).map (fun _ => .silent) ++ [.silent]) e' := by
  classical
  obtain ⟨c, pending⟩ := e
  have drained := Path.drain w k cfg c pending
  have fits : cfg.ticketLimit + 6 ≤ cfg.outputLimit :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have framing : CodecFraming w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have aead : AeadServicesOk k := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have reachDrained := drained.reachable reach
  by_cases reads : ReadsArrival cfg c input
  · obtain ⟨e', taken⟩ := reachable_takes_arrival supported reachDrained arrives reads
      (by simpa using fits) clock
    refine ⟨e', ?_⟩
    simp only [owed, reads, ite_true, List.append_nil, List.map_nil]
    exact drained.append (Path.cons taken (Path.nil _))
  · have running : c.failed = false := by
      cases hf : c.failed
      · rfl
      · exact absurd (readsArrival_of_failed hf input) reads
    obtain ⟨effects, abort⟩ := Abort.exists w k cfg framing aead c 80
    have few := abort.length_le
    have failing : Transition w k cfg ⟨c, []⟩ (.input .internalFailure) .silent
        ⟨erase c, effects⟩ := by
      have t := Transition.input c (erase c) [] effects .internalFailure
        (Step.internalFailure c (erase c) effects running abort)
        (by rw [queueAfter_nil]; omega)
      simpa [queueAfter_nil] using t
    obtain ⟨wire, rfl⟩ : ∃ wire, input = .record wire := by
      cases input
      case record wire => exact ⟨wire, rfl⟩
      all_goals exact absurd trivial reads
    have taken : Transition w k cfg ⟨erase c, effects⟩ (.input (.record wire)) .silent
        ⟨erase c, effects⟩ := by
      have notFresh : ((erase c).failed && !(erase c).failed) = false := by simp [TlsEngine.erase]
      have t := Transition.input (w := w) (k := k) (cfg := cfg) (erase c) (erase c) effects []
        (.record wire)
        (Step.ignored (erase c) wire (Or.inl rfl))
        (by rw [queueAfter_of_not_fresh _ _ notFresh]; simp; omega)
      simpa [queueAfter_of_not_fresh _ _ notFresh] using t
    refine ⟨⟨erase c, effects⟩, ?_⟩
    simp only [owed, reads, ite_false, List.map_cons, List.map_nil]
    have tail := Path.cons failing (Path.cons taken (Path.nil _))
    simpa [List.append_assoc] using drained.append tail

/-- The link spec's form of the same fact: drain, then a complete tick. -/
theorem reachable_drain_then_tick {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e)
    (elapsedMs : Nat) (clock : e.connection.nowMs + elapsedMs < clockLimit) :
    ∃ e', Path w k cfg e (List.replicate e.output.length .drain ++ [.input (.tick elapsedMs)])
      ((e.output.map fun effect => .output (some effect)) ++ [.silent]) e' := by
  have clock' : ∀ elapsed, Input.tick elapsedMs = .tick elapsed →
      e.connection.nowMs + elapsed < clockLimit := by
    intro elapsed same
    cases same
    exact clock
  simpa [owed, ReadsArrival] using
    reachable_no_deadlock supported reach (Arrives.tick elapsedMs) clock'

#print axioms reachable_no_deadlock

end

end TlsEngine
