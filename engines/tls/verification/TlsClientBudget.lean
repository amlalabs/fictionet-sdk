import TlsEarlyWrite

/-! # The client window's record budget

Fable's `client_flight_enabled` decision (2026-11-18), "The client-window
invariant", second half, the counters (`ClientRecordsInv`). A reachable
client whose write side is open keeps:

- room under its handshake write key for the messages it still owes there,
  Certificate, CertificateVerify and Finished, 1025 records each
  (`clientOwed`), out of `3 * 1025` (`RecordsBudget`). Only handshake sends
  write under that key while the write side is open; each uses the fewest
  records (`Step.send`, `Step.sendFlight`), at most 1025 a message (RFC 8446
  sections 4 and 5.1), and each lowers what is owed by one;
- an early write key below its suite's record limit (section 5.5).
  `Step.earlyApplication` keeps one record of it in reserve, and the only
  handshake message sent under it is EndOfEarlyData (section 4.5), which
  erases it.

EndOfEarlyData costs the handshake key nothing: a client that sends it has
its early data accepted and not ended, so it holds the early write key and
writes under it (`EarlyWriteKept`, `reachable_accepted_early_write`).

`reachable_clientRecordsInv` gives Fable's `ClientRecordsInv` in the window.
-/

namespace TlsEngine

noncomputable section

/-! ## The budget -/

/-- Fable's `ClientRecordsInv`, the counters: while the write side is open,
the handshake key leaves 1025 records for each message still owed, out of
`3 * 1025`, and an early write key leaves a record for EndOfEarlyData and
one for an alert below its suite's record limit (`recordReserve 22`)
(RFC 8446 section 5.5). -/
def RecordsBudget (k : Crypto) (cfg : Config) (c : State) : Prop :=
  cfg.side = .client → c.writeClosed = false → c.writeCanceled = false →
    (HsPhase c.phase → c.write.sequence + 1025 * clientOwed c.phase ≤ 3 * 1025) ∧
    (∀ t, c.earlyWrite = some t → ∀ info, k.suite c.earlySuite = some info →
      t.sequence + 1 < info.recordLimit)

theorem clientOwed_le (p : Phase) : clientOwed p ≤ 3 := by
  cases p <;> simp [clientOwed]

theorem RecordsBudget.start (k : Crypto) (cfg : Config) (now : Nat) :
    RecordsBudget k cfg ({ nowMs := now } : State) := by
  intro _ _ _
  simp [HsPhase]

theorem RecordsBudget.erase (k : Crypto) (cfg : Config) (c : State) :
    RecordsBudget k cfg (erase c) := by
  intro _ closed
  simp [TlsEngine.erase] at closed

theorem RecordsBudget.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : RecordsBudget k cfg d := by
  rw [abort.erased]
  exact RecordsBudget.erase k cfg c

theorem RecordsBudget.bumpRead {k : Crypto} {cfg : Config} {c : State} (h : RecordsBudget k cfg c) :
    RecordsBudget k cfg (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

/-- `Supported`'s suite clause: room for the whole handshake under one key. -/
theorem Supported.limits {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg)
    {s : UInt16} (member : s ∈ cfg.suites) {info : SuiteInfo} (known : k.suite s = some info) :
    handshakeRecords < info.recordLimit ∧ info.recordLimit ≤ 2 ^ 64 := by
  obtain ⟨info', known', _, _, _, room, limit, _⟩ := supported.2.2.2.2.2.2.2.2.2.2.1 s member
  rw [known] at known'
  cases known'
  exact ⟨room, limit⟩

/-! ## Which messages lower what is owed -/

section Owed

variable {w : Codec} {k : Crypto} {cfg : Config} {c : State} {m : Body} {p : Phase}

/-- A client's own handshake-key message into a handshake phase comes from
one and owes one message less (RFC 8446 section 2, Figure 1). -/
theorem nextPhase_own_owed (order : nextPhase w c .client m = some p) (hs : HsPhase p)
    (fin : c.clientFinished = true → c.phase = .connected) (notEoed : m ≠ .endOfEarlyData) :
    HsPhase c.phase ∧ clientOwed p + 1 ≤ clientOwed c.phase := by
  cases m <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    (try obtain ⟨_, _, rfl⟩ := order) <;> simp_all [HsPhase, clientOwed]
  all_goals (split at hs <;> simp_all)

/-- A server's message moves a client only among phases that owe three, or
keeps the phase. -/
theorem nextPhase_peer_owed (order : nextPhase w c .server m = some p) :
    p = c.phase ∨ clientOwed c.phase = 3 := by
  cases m <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    (try obtain ⟨_, _, rfl⟩ := order) <;> simp_all [clientOwed]

/-- An own message into a handshake phase keeps the write key. -/
theorem commit_own_write (client : cfg.side = .client) (order : nextPhase w c .client m = some p)
    (hs : HsPhase p) (fin : c.clientFinished = true → c.phase = .connected) :
    (commitMessage w k cfg c .client m p).write = c.write := by
  rcases commit_write_client (w := w) (k := k) (c := c) (s := .client) (m := m) (p := p) client with
    same | ⟨sh, _, rfl, _⟩ | ⟨_, ⟨v, rfl⟩ | ⟨r, rfl⟩⟩
  · exact same
  · cases hph : c.phase <;> simp [nextPhase, hph] at order
  · have := nextPhase_client_finished order
    subst this
    simp [HsPhase] at hs
  · obtain ⟨cf, rfl⟩ := nextPhase_keyUpdate_client order
    rw [fin cf] at hs
    simp [HsPhase] at hs

/-- RFC 8446 section 4.5: while a client holds an early write key, its only
own message is EndOfEarlyData. -/
theorem own_early_eoed (shape : RecordsShape cfg c) (client : cfg.side = .client)
    (some_ : c.earlyWrite.isSome = true) (order : nextPhase w c .client m = some p) :
    m = .endOfEarlyData := by
  obtain ⟨_, s2, _, _, s5, s6⟩ := shape client
  have notLate : ¬ (c.phase = .start ∨ c.phase = .retryHello ∨ LaterPhase c.phase) := by
    intro late
    rw [s5 late] at some_
    cases some_
  have notFin : c.clientFinished = false := by
    cases hf : c.clientFinished
    · rfl
    · exact absurd (Or.inr (Or.inr (by simp [LaterPhase, s2 hf]))) notLate
  cases m <;> cases hph : c.phase <;> simp [nextPhase, hph] at order <;>
    simp_all [LaterPhase, AfterEE, EarlyWindow]

end Owed

section Early

variable {w : Codec} {k : Crypto} {cfg : Config} {c : State} {m : Body} {p : Phase}

/-- RFC 8446 section 4.5: EndOfEarlyData goes from `.clientStart` to a
handshake phase and owes no more than before. -/
theorem nextPhase_eoed_owed (order : nextPhase w c .client .endOfEarlyData = some p) :
    c.phase = .clientStart ∧ HsPhase p ∧ clientOwed p ≤ clientOwed c.phase := by
  cases hph : c.phase <;> simp [nextPhase, hph] at order
  subst order
  split <;> simp [HsPhase, clientOwed]

/-- No own message but a KeyUpdate leads into `.clientStart`: the client
reaches it only by the server's Finished. -/
theorem nextPhase_own_clientStart (order : nextPhase w c .client m = some .clientStart) :
    ∃ r, m = .keyUpdate r := by
  cases m <;> cases hph : c.phase <;> simp [nextPhase, hph] at order ⊢
  all_goals (split at order <;> simp_all)

/-- Under the early write key a client's handshake records leave the
handshake key alone (`bumpWrite`, section 4.5). -/
theorem SendChunks.early_write {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) (client : cfg.side = .client)
    (offered : c.earlyOffered = true) (retry : c.retry = none) (ended : c.earlyEnded = false)
    (some_ : c.earlyWrite.isSome = true) : d.write = c.write := by
  induction sent with
  | done => rfl
  | more c d e _ _ _ _ _ record _ ih =>
    rcases record.frame with h | h
    · subst h
      exact ih offered retry ended some_
    · have bumped : bumpWrite cfg c 22 = { c with earlyWrite := c.earlyWrite.map bump } := by
        simp [bumpWrite, client, offered, retry, ended, some_]
      subst h
      have step : (bumpWrite cfg c 22).write = c.write := by rw [bumped]
      rw [← step]
      exact ih (by rw [bumped]; exact offered) (by rw [bumped]; exact retry)
        (by rw [bumped]; exact ended) (by rw [bumped]; simpa using some_)

end Early

/-- In a flight from a phase other than `.clientStart` there is no
EndOfEarlyData. -/
theorem LocalFlight.no_eoed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) (client : cfg.side = .client)
    (phase : c.phase ≠ .clientStart) : ∀ m ∈ messages, m ≠ .endOfEarlyData := by
  induction flight with
  | last c m p order =>
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    rintro rfl
    rw [client] at order
    exact phase (nextPhase_eoed_owed order).1
  | more c d m rest p _ notBoundary order _ _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rintro rfl
      rw [client] at order
      exact phase (nextPhase_eoed_owed order).1
    · refine ih ?_ x hx
      rw [commitMessage_phase]
      intro start
      rw [start, client] at order
      obtain ⟨r, rfl⟩ := nextPhase_own_clientStart order
      cases notBoundary

/-- A flight that does not start with EndOfEarlyData has none. -/
theorem LocalFlight.no_eoed_of_head {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {m : Body} {rest : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c (m :: rest) d effects) (client : cfg.side = .client)
    (head : m ≠ .endOfEarlyData) : ∀ x ∈ m :: rest, x ≠ .endOfEarlyData := by
  cases flight with
  | last =>
    intro x hx
    rw [List.mem_singleton] at hx
    rw [hx]; exact head
  | more _ _ _ _ p _ notBoundary order _ _ _ tail =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact head
    · refine tail.no_eoed client ?_ x hx
      rw [commitMessage_phase]
      intro start
      rw [start, client] at order
      obtain ⟨r, rfl⟩ := nextPhase_own_clientStart order
      cases notBoundary

/-! ## The budget over one message -/

/-- A server's message keeps the budget: the handshake key starts at
sequence zero with the ServerHello (section 5.3), and no other server
message moves it or raises what is owed. -/
theorem RecordsBudget.peer {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (h : RecordsBudget k cfg c) (peer : s = cfg.side.peer)
    (order : nextPhase w c s m = some p) (facts : ShapeFactsK w k cfg c s m) :
    RecordsBudget k cfg (commitMessage w k cfg c s m p) := by
  intro client closed canceled
  rw [client] at peer
  simp only [Side.peer] at peer
  subst peer
  rw [commit_writeClosed] at closed
  rw [commit_writeCanceled] at canceled
  obtain ⟨hw, he⟩ := h client closed canceled
  refine ⟨?_, ?_⟩
  · rw [commitMessage_phase]
    intro hs
    by_cases shCase : ∃ sh, m = .serverHello sh ∧ sh.random ≠ w.retryRandom
    · obtain ⟨sh, rfl, retry⟩ := shCase
      obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp (facts.2 sh rfl)
      have zero : (commitMessage w k cfg c .server (.serverHello sh) p).write.sequence = 0 := by
        rw [commitMessage_proj State.write (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp only [applyMessage, retry, ↓reduceIte]
        unfold installHandshake
        rw [hinfo]
      rw [zero]
      have := clientOwed_le p
      omega
    · rcases commit_write_client (w := w) (k := k) (c := c) (s := .server) (m := m) (p := p)
        client with same | ⟨sh, _, eq, retry, _⟩ | ⟨wrong, _⟩
      · rw [same]
        rcases nextPhase_into_hs order hs with hsc | ⟨sh, eq, r⟩
        · have before := hw hsc
          rcases nextPhase_peer_owed order with eq | four
          · rw [eq]; exact before
          · have := clientOwed_le p
            omega
        · exact absurd ⟨sh, eq, r⟩ shCase
      · exact absurd ⟨sh, eq, retry⟩ shCase
      · cases wrong
  · intro t ht info hinfo
    rcases commit_earlyWrite (k := k) ht with old | ⟨ch, q, rfl, _⟩
    · rcases commit_earlySuite_cases (w := w) (k := k) (cfg := cfg) (c := c) (s := .server)
        (m := m) (p := p) with same | ⟨ch, rfl⟩
      · rw [same] at hinfo
        exact he t old info hinfo
      · cases (nextPhase_clientHello_sender order).1
    · cases (nextPhase_clientHello_sender order).1

/-- A fresh early write key (section 4.2.10: a first ClientHello offering
early data) is below any configured suite's limit. -/
theorem fresh_below {w : Codec} {k : Crypto} {cfg : Config} (supported : Supported w k cfg)
    {d : State} (shape : RecordsShape cfg d) (client : cfg.side = .client) {t : Traffic}
    (ht : d.earlyWrite = some t) (zero : t.sequence = 0) {info : SuiteInfo}
    (hinfo : k.suite d.earlySuite = some info) : t.sequence + 1 < info.recordLimit := by
  have member := ((shape client).2.2.2.1 t ht).2
  have := (supported.limits member hinfo).1
  unfold handshakeRecords at this
  omega

/-- A direct send keeps the budget: at most 1025 records under the
handshake key, and one message less owed (change A; RFC 8446 sections 4
and 5.1). EndOfEarlyData, the only message sent under an early key,
erases it (section 4.5). -/
theorem RecordsBudget.send {w : Codec} {k : Crypto} {cfg : Config} {c sent : State}
    {m : Body} {p : Phase} {effects : List Effect} (supported : Supported w k cfg)
    (h : RecordsBudget k cfg c) (shape : RecordsShape cfg c) (keys : EarlyWriteKept w cfg c)
    (kept : MessagesKept w k cfg c)
    (shapeD : RecordsShape cfg (commitMessage w k cfg sent cfg.side m p))
    (closed : c.writeClosed = false) (canceled : c.writeCanceled = false)
    (order : nextPhase w c cfg.side m = some p)
    (checked : Good (handshakeChecks w k cfg c cfg.side m)) (encodable : w.encodable m)
    (chunks : SendChunks w k cfg c (w.encode m) sent effects)
    (fewest : effects.length ≤ ((w.encode m).length + 16383) / 16384) :
    RecordsBudget k cfg (commitMessage w k cfg sent cfg.side m p) := by
  intro client _ _
  obtain ⟨hw, he⟩ := h client closed canceled
  have same := chunks.same
  obtain ⟨_, _, early, _, seq⟩ := chunks.counters
  have records : effects.length ≤ 1025 := fewest.trans (encodable_records encodable)
  have orderC : nextPhase w c .client m = some p := by rw [← client]; exact order
  have orderS : nextPhase w sent .client m = some p := (nextPhase_same same _ _).trans orderC
  have finS : sent.clientFinished = true → sent.phase = .connected := by
    rw [same]; exact (shape client).2.1
  have phaseS : sent.phase = c.phase := by rw [same]
  rw [client] at shapeD ⊢
  refine ⟨?_, ?_⟩
  · rw [commitMessage_phase]
    intro hs
    rw [commit_own_write client orderS hs finS]
    by_cases eoed : m = .endOfEarlyData
    · -- section 4.5: under the early key, which the client holds
      subst eoed
      obtain ⟨start, _, owed⟩ := nextPhase_eoed_owed orderC
      have accepted := eoed_of_checks checked rfl
      have waiting : c.earlyEnded = false := by
        cases hended : c.earlyEnded
        · rfl
        · exact absurd (kept.1 hended) (by simp [LaterPhase, start])
      obtain ⟨offered, retry, some_, _⟩ := (keys client).2.2.2.2.2.2 accepted waiting
      rw [chunks.early_write client offered retry waiting some_]
      have := hw (by simp [HsPhase, start])
      have : 1025 * clientOwed p ≤ 1025 * clientOwed c.phase := Nat.mul_le_mul_left _ owed
      omega
    · obtain ⟨hsc, owed⟩ := nextPhase_own_owed orderS hs finS eoed
      rw [phaseS] at hsc owed
      have := hw hsc
      omega
  · intro t ht info hinfo
    rcases commit_earlyWrite (k := k) ht with old | ⟨_, _, _, _, _, _, zero, _⟩
    · obtain ⟨u, hu, _⟩ := early t old
      have eoed := own_early_eoed shape client (by simp [hu]) orderC
      subst eoed
      have cleared := commit_earlyWrite_cleared (w := w) (k := k) (cfg := cfg) (c := sent)
        (s := .client) (p := p) (m := .endOfEarlyData) (Or.inr (Or.inl rfl))
      rw [cleared] at ht
      cases ht
    · exact fresh_below supported shapeD client ht zero hinfo

/-! ## Flights -/

theorem LocalFlight.owed {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) (shape : RecordsShape cfg c)
    (client : cfg.side = .client) (hs : HsPhase d.phase)
    (noEoed : ∀ m ∈ messages, m ≠ .endOfEarlyData) :
    d.write = c.write ∧ HsPhase c.phase ∧ clientOwed d.phase + messages.length ≤ clientOwed c.phase := by
  induction flight with
  | last c m p order _ _ _ =>
    have o : nextPhase w c .client m = some p := by rw [← client]; exact order
    have fin := (shape client).2.1
    rw [commitMessage_phase] at hs
    obtain ⟨hsc, owed⟩ := nextPhase_own_owed o hs fin (noEoed m (List.mem_singleton_self _))
    refine ⟨by rw [client]; exact commit_own_write client o hs fin, hsc, ?_⟩
    rw [commitMessage_phase]
    simpa using owed
  | more c d m rest p _ _ order checked sender _ _ ih =>
    have o : nextPhase w c .client m = some p := by rw [← client]; exact order
    have fin := (shape client).2.1
    obtain ⟨wEq, hsMid, owedMid⟩ :=
      ih (shape.commit order (shapeFactsK_of_checks checked (fun _ => sender))) hs
        (fun x hx => noEoed x (List.mem_cons_of_mem _ hx))
    rw [commitMessage_phase] at hsMid owedMid
    obtain ⟨hsc, owed⟩ := nextPhase_own_owed o hsMid fin (noEoed m (List.mem_cons_self ..))
    refine ⟨wEq.trans (by rw [client]; exact commit_own_write client o hsMid fin), hsc, ?_⟩
    simp only [List.length_cons]
    omega

/-- A flight's early write key is the one before it, or a fresh one. -/
theorem LocalFlight.earlyWrite_cases {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) :
    ∀ t, d.earlyWrite = some t → c.earlyWrite = some t ∨ t.sequence = 0 := by
  induction flight with
  | last =>
    intro t ht
    rcases commit_earlyWrite ht with old | ⟨_, _, _, _, _, _, zero, _⟩
    · exact Or.inl old
    · exact Or.inr zero
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro t ht
    rcases ih t ht with mid | zero
    · rcases commit_earlyWrite mid with old | ⟨_, _, _, _, _, _, zero, _⟩
      · exact Or.inl old
      · exact Or.inr zero
    · exact Or.inr zero

/-- A flight that starts with a message ending a key epoch is that message
alone (section 5.1). -/
theorem LocalFlight.boundary_head {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {m : Body} {rest : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c (m :: rest) d effects) (boundary : boundaryMessage m = true) :
    ∃ p, nextPhase w c cfg.side m = some p ∧ Good (handshakeChecks w k cfg c cfg.side m) ∧
      d = commitMessage w k cfg c cfg.side m p := by
  cases flight with
  | last _ _ p order checked => exact ⟨p, order, checked, rfl⟩
  | more _ _ _ _ _ _ notBoundary => rw [boundary] at notBoundary; cases notBoundary

theorem LocalFlight.head_order {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {m : Body} {rest : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c (m :: rest) d effects) :
    ∃ p, nextPhase w c cfg.side m = some p := by
  cases flight with
  | last _ _ p order => exact ⟨p, order⟩
  | more _ _ _ _ p _ _ order => exact ⟨p, order⟩

/-- A flight keeps the budget: at most 1025 records a message under the
handshake key, and what is owed falls by the flight's length. A flight of
EndOfEarlyData alone goes under the early key (section 4.5). -/
theorem RecordsBudget.flight {w : Codec} {k : Crypto} {cfg : Config} {c planned sent : State}
    {messages : List Body} {semantic wire : List Effect} (supported : Supported w k cfg)
    (h : RecordsBudget k cfg c) (shape : RecordsShape cfg c) (keys : EarlyWriteKept w cfg c)
    (kept : MessagesKept w k cfg c) (shapeD : RecordsShape cfg (sentFlight c planned sent))
    (closed : c.writeClosed = false) (canceled : c.writeCanceled = false)
    (flight : LocalFlight w k cfg c messages planned semantic)
    (chunks : SendChunks w k cfg c (messages.flatMap w.encode) sent wire)
    (fewest : wire.length ≤ ((messages.flatMap w.encode).length + 16383) / 16384) :
    RecordsBudget k cfg (sentFlight c planned sent) := by
  intro client _ _
  obtain ⟨hw, he⟩ := h client closed canceled
  obtain ⟨_, _, _, _, seq⟩ := chunks.counters
  have records : wire.length ≤ 1025 * messages.length :=
    fewest.trans (flight_records flight.encodable)
  refine ⟨?_, ?_⟩
  · intro hs
    show (sentFlight c planned sent).write.sequence + 1025 * clientOwed planned.phase ≤ 3 * 1025
    obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil flight.ne_nil
    by_cases eoed : m = .endOfEarlyData
    · -- section 4.5: EndOfEarlyData alone, under the early key
      subst eoed
      obtain ⟨q, order, checked, eq⟩ := flight.boundary_head rfl
      have orderC : nextPhase w c .client .endOfEarlyData = some q := by rw [← client]; exact order
      obtain ⟨start, hsq, owed⟩ := nextPhase_eoed_owed orderC
      have accepted := eoed_of_checks checked rfl
      have waiting : c.earlyEnded = false := by
        cases hended : c.earlyEnded
        · rfl
        · exact absurd (kept.1 hended) (by simp [LaterPhase, start])
      obtain ⟨offered, retry, some_, _⟩ := (keys client).2.2.2.2.2.2 accepted waiting
      have plannedWrite : planned.write = c.write := by
        rw [eq, client]
        exact commit_own_write client orderC hsq (shape client).2.1
      have sentWrite := chunks.early_write client offered retry waiting some_
      have write : (sentFlight c planned sent).write = c.write := by
        unfold sentFlight
        simp [plannedWrite, sentWrite]
      have phase : planned.phase = q := by rw [eq]; rfl
      rw [write, phase]
      have := hw (by simp [HsPhase, start])
      have : 1025 * clientOwed q ≤ 1025 * clientOwed c.phase := Nat.mul_le_mul_left _ owed
      omega
    · obtain ⟨wEq, hsc, owed⟩ := flight.owed shape client hs (flight.no_eoed_of_head client eoed)
      have write : (sentFlight c planned sent).write = sent.write := by
        unfold sentFlight
        simp [wEq]
      rw [write]
      have := hw hsc
      have : 1025 * clientOwed planned.phase + 1025 * (m :: rest).length ≤
          1025 * clientOwed c.phase := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ owed
      omega
  · intro t ht info hinfo
    have final := ht
    unfold sentFlight at ht
    dsimp only at ht
    split at ht
    · rename_i plannedSome
      split at ht
      · rename_i cSome
        obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil flight.ne_nil
        obtain ⟨p, order⟩ := flight.head_order
        have eoed := own_early_eoed shape client cSome (by rw [← client]; exact order)
        subst eoed
        obtain ⟨q, _, _, eq⟩ := flight.boundary_head rfl
        have cleared := commit_earlyWrite_cleared (w := w) (k := k) (cfg := cfg) (c := c)
          (s := cfg.side) (p := q) (m := .endOfEarlyData) (Or.inr (Or.inl rfl))
        rw [eq, cleared] at plannedSome
        cases plannedSome
      · rename_i cNone
        rcases flight.earlyWrite_cases t ht with old | zero
        · rw [old] at cNone; simp at cNone
        · exact fresh_below supported shapeD client final zero hinfo
    · cases ht

/-! ## Records outside handshake sends -/

/-- RFC 8446 section 4.2.10: an early application record keeps one record of
the early key in reserve beyond EndOfEarlyData (`recordReserve 23`) and leaves the handshake
key alone. -/
theorem RecordsBudget.earlyApplication {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes wire : Bytes} (h : RecordsBudget k cfg c) (shape : RecordsShape cfg c)
    (closed : c.writeClosed = false) (canceled : c.writeCanceled = false)
    (allowed : earlyAllowed cfg c true) (sent : SendRecord w k cfg c 23 bytes d wire) (n : Nat) :
    RecordsBudget k cfg { d with earlySent := n } := by
  intro client _ _
  obtain ⟨hw, he⟩ := h client closed canceled
  simp only [earlyAllowed, ↓reduceIte] at allowed
  obtain ⟨_, offered, retry, ended, some_, _⟩ := allowed
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp some_
  have uEarly := ((shape client).2.2.2.1 u hu).1
  have traffic : recordTraffic cfg c 23 = u := by
    simp [recordTraffic, writeTraffic, client, offered, retry, ended, hu]
  cases sent with
  | plain _ _ notApp => exact absurd rfl notApp
  | encrypted _ info _ known _ _ _ reserve =>
    have bumped : bumpWrite cfg c 23 = { c with earlyWrite := some (bump u) } := by
      simp [bumpWrite, client, offered, retry, ended, hu]
    rw [bumped]
    refine ⟨fun hs => hw hs, ?_⟩
    intro t ht info' hinfo'
    simp only [Option.some.injEq] at ht
    subst ht
    rw [traffic] at known reserve
    have suite : trafficSuite c u = c.earlySuite := by simp [trafficSuite, uEarly]
    rw [suite, hinfo'] at known
    cases known
    rw [recordReserve_application] at reserve
    have bumped : (bump u).sequence = u.sequence + 1 := by unfold bump; simp [uEarly]
    rw [bumped]
    omega

/-- RFC 8446 section 4.4.4: application data follows the client's
Finished, outside the handshake phases, with no early key. -/
theorem RecordsBudget.application {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes wire : Bytes} (shape : RecordsShape cfg c) (allowed : appAllowed cfg c true)
    (sent : SendRecord w k cfg c 23 bytes d wire) : RecordsBudget k cfg d := by
  intro client _ _
  obtain ⟨_, s2, _, _, s5, _⟩ := shape client
  simp only [appAllowed, ↓reduceIte, client] at allowed
  have connected := s2 allowed.2.2
  obtain ⟨same, _, early, none_, _⟩ := sent.counters
  have phase : d.phase = c.phase := by rw [same]
  refine ⟨fun hs => ?_, fun t ht => ?_⟩
  · rw [phase, connected] at hs
    simp [HsPhase] at hs
  · rw [none_ (s5 (Or.inr (Or.inr (by simp [LaterPhase, connected]))))] at ht
    cases ht

/-! ## Every step -/

theorem RecordsBudget.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : RecordsBudget k cfg c)
    (shape : RecordsShape cfg c) (consumed : Consume w k cfg c bytes d effects work) :
    RecordsBudget k cfg d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    have checked := ‹Good (handshakeChecks _ _ _ _ _ _)›
    have order := ‹nextPhase _ _ _ _ = some _›
    have facts := shapeFactsK_of_checks checked (fun own => absurd own (Side.peer_ne _))
    exact ih (h.peer rfl order facts) (shape.commit order facts)
  | malformed _ _ _ _ _ _ _ _ abort => exact RecordsBudget.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact RecordsBudget.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact RecordsBudget.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact RecordsBudget.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact RecordsBudget.abort abort

theorem RecordsBudget.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : RecordsBudget k cfg c) (shape : RecordsShape cfg c)
    (delivered : Deliver w k cfg c kind bytes d effects) : RecordsBudget k cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume shape consumed
  case fatal => exact RecordsBudget.erase k cfg c
  case rejected => exact RecordsBudget.abort (by assumption)
  case canceledRejected => exact RecordsBudget.abort (by assumption)
  all_goals exact h

theorem RecordsBudget.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : RecordsBudget k cfg c)
    (shape : RecordsShape cfg c) (received : ReceiveRecord w k cfg c r d effects) :
    RecordsBudget k cfg d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver shape delivered
  case encrypted =>
    rename_i delivered
    exact RecordsBudget.deliver
      (RecordsBudget.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h)
      (RecordsShape.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) shape) delivered
  case badHeader => exact RecordsBudget.abort (by assumption)
  case badMac => exact RecordsBudget.abort (by assumption)
  case badInner => exact RecordsBudget.abort (by assumption)
  case skipExceeded => exact RecordsBudget.abort (by assumption)
  case exhausted => exact RecordsBudget.abort (by assumption)
  all_goals exact h

theorem RecordsBudget.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (supported : Supported w k cfg)
    (h : RecordsBudget k cfg c) (shape : RecordsShape cfg c) (keys : EarlyWriteKept w cfg c)
    (kept : MessagesKept w k cfg c)
    (step : Step w k cfg c input d effects) : RecordsBudget k cfg d := by
  have shapeD := shape.step step
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord shape received
  case malformedRecord => exact RecordsBudget.abort (by assumption)
  case send =>
    rename_i closed canceled order checked _ encodable chunks fewest _ emit
    have shapeCommit := (shape.move chunks.counters).commit
      ((nextPhase_same chunks.same _ _).trans order)
      ((shapeFactsK_of_checks ‹_› (fun _ => ‹SenderChecks _ _ _ _ _ _ _›)).same chunks.same)
    exact emit.preserve _ (fun _ _ h => h)
      (h.send supported shape keys kept shapeCommit closed canceled order checked encodable chunks
        fewest)
  case sendFlight =>
    rename_i closed canceled flight chunks fewest _ emit
    have shapeSent := shape.flightSent (shape.localFlight flight) chunks.counters
    exact emit.preserve _ (fun _ _ h => h)
      (h.flight supported shape keys kept shapeSent closed canceled flight chunks fewest)
  case abortNegotiation => exact RecordsBudget.abort (by assumption)
  case invalidSelectedBinder => exact RecordsBudget.abort (by assumption)
  case invalidSelectedBinderFlight => exact RecordsBudget.abort (by assumption)
  case application =>
    have allowed : appAllowed cfg _ true := ‹_›
    exact RecordsBudget.application shape allowed ‹SendRecord _ _ _ _ _ _ _ _›
  case earlyApplication =>
    have allowed : earlyAllowed cfg _ true := ‹_›
    exact h.earlyApplication shape ‹_› ‹_› allowed ‹SendRecord _ _ _ _ _ _ _ _› _
  case close =>
    intro _ closed
    cases closed
  case cancelClose =>
    intro _ closed
    cases closed
  case cancel =>
    intro _ _ canceled
    cases canceled
  case truncatedEnd => exact RecordsBudget.erase k cfg c
  case transportFailure => exact RecordsBudget.erase k cfg c
  case internalFailure => exact RecordsBudget.abort (by assumption)
  all_goals exact h

theorem Reachable.recordsBudget {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (supported : Supported w k cfg) (reach : Reachable w k cfg e) :
    RecordsBudget k cfg e.connection := by
  induction reach with
  | initial => exact RecordsBudget.start k cfg _
  | step reach transition ih =>
    cases transition
    case input =>
      exact ih.step supported reach.recordsShape reach.earlyWriteKept reach.messagesKept
        ‹Step _ _ _ _ _ _ _›
    all_goals exact ih


/-! ## In the window -/

/-- Fable's `ClientRecordsInv`, for a client between the server's Finished
and its own with its write side open: the handshake write key of a
configured suite, room for the messages still owed, and an early write key,
if any, early-epoch, of a configured suite and below its record limit. -/
def ClientRecordsInv (k : Crypto) (cfg : Config) (c : State) : Prop :=
  c.write.epoch = .handshake ∧ c.suite ∈ cfg.suites ∧
  c.write.sequence + 1025 * clientOwed c.phase ≤ 3 * 1025 ∧
  ∀ t, c.earlyWrite = some t → t.epoch = .early ∧ c.earlySuite ∈ cfg.suites ∧
    ∀ info, k.suite c.earlySuite = some info → t.sequence + 1 < info.recordLimit

theorem reachable_clientRecordsInv {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (supported : Supported w k cfg) (reach : Reachable w k cfg e) (owes : ClientOwes cfg e.connection) :
    ClientRecordsInv k cfg e.connection := by
  obtain ⟨client, server, own, _, closed, canceled⟩ := owes
  obtain ⟨phase, _⟩ := reachable_window reach server own
  have hs : HsPhase e.connection.phase := by
    rcases phase with h | h | h <;> simp [HsPhase, h]
  obtain ⟨_, _, s3, s4, _, _⟩ := reach.recordsShape client
  obtain ⟨room, early⟩ := reach.recordsBudget supported client closed canceled
  exact ⟨(s3 hs).1, (s3 hs).2, room hs, fun t ht => ⟨(s4 t ht).1, (s4 t ht).2, early t ht⟩⟩

#print axioms RecordsBudget.step
#print axioms Reachable.recordsBudget
#print axioms reachable_clientRecordsInv

end

end TlsEngine
