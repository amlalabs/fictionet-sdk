import TlsClientRecords

/-! # A client with accepted early data holds and writes under the early key

RFC 8446 sections 4.2.10 and 4.5: a client whose early data was accepted
sends EndOfEarlyData "encrypted under the 0-RTT traffic keys", so until it
does it must hold the early write key, and `writeTraffic` must select it.
`reachable_accepted_early_write` says it does: at a reachable client state
with `earlyAccepted = true` and `earlyEnded = false`, `earlyWrite = some t`
with `t` early-epoch under the connection's suite, and both `writeTraffic`
and the handshake record key `recordTraffic cfg c 22` are `t`.

This is the client twin of `EarlyReadKept` (TlsEarlyRead.lean), with the
write slot for the read slot and two more facts `writeTraffic` reads: early
data was offered, and no HelloRetryRequest came.

Why: the client installs the early write key on its first ClientHello when
the hello offers early_data and its first identity is known (`installEarly`);
a HelloRetryRequest erases it and records the retry. The ServerHello selects
identity 0 and its PSK. EncryptedExtensions accepts early data only under
`EarlyParameters` (no retry, PSK index 0, early_data in the hello, the PSK's
suite is the connection's), so the key is there. Records move only its
counter (`SendRecord.earlyWrite_isSome`). Nothing before EndOfEarlyData
erases it: the client's Certificate and Finished at `.clientStart` need
`earlyAccepted = false`.
-/

namespace TlsEngine

/-- What every reachable client keeps about its early write key. -/
def EarlyWriteKept (w : Codec) (cfg : Config) (c : State) : Prop :=
  cfg.side = .client →
    (c.earlyOffered = true ↔ Has (helloOf c).exts 42) ∧
    (c.phase = .start → c.retry = none) ∧
    (c.phase = .retryHello → c.retry.isSome) ∧
    (c.phase = .answerHello → c.retry = none → ∀ ch, c.hello = some ch →
      (Has ch.exts 42 → (earlyPsk w cfg ch).isSome → c.earlyWrite.isSome) ∧
      ∀ q, earlyPsk w cfg ch = some q → c.earlySuite = q.suite) ∧
    (c.phase = .encryptedExtensions → c.retry = none → c.selectedPsk = some 0 →
      (Has (helloOf c).exts 42 → c.psk.isSome → c.earlyWrite.isSome) ∧
      ∀ q, c.psk = some q → c.earlySuite = q.suite) ∧
    (c.clientFinished = true → c.phase = .connected) ∧
    (c.earlyAccepted = true → c.earlyEnded = false →
      c.earlyOffered = true ∧ c.retry = none ∧ c.earlyWrite.isSome ∧ EarlyWindow c.phase ∧
        c.suite = c.earlySuite)

theorem EarlyWriteKept.start (w : Codec) (cfg : Config) (now : Nat) :
    EarlyWriteKept w cfg ({ nowMs := now } : State) := by
  intro _
  simp [helloOf_none]

theorem EarlyWriteKept.erase (w : Codec) (cfg : Config) (c : State) :
    EarlyWriteKept w cfg (erase c) := by
  intro _
  simp [TlsEngine.erase, helloOf_none]

theorem EarlyWriteKept.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : EarlyWriteKept w cfg d := by
  rw [abort.erased]
  exact EarlyWriteKept.erase w cfg c

/-- The invariant reads the early write slot only through `isSome`. -/
theorem EarlyWriteKept.slot {w : Codec} {cfg : Config} {c : State} (t : Traffic)
    (e : Option Traffic) (same : e.isSome = c.earlyWrite.isSome) (kept : EarlyWriteKept w cfg c) :
    EarlyWriteKept w cfg { c with write := t, earlyWrite := e } := by
  intro client
  obtain ⟨a, b, d, f, g, h, i⟩ := kept client
  refine ⟨a, b, d, ?_, ?_, h, ?_⟩
  · intro p r ch hh
    obtain ⟨x, y⟩ := f p r ch hh
    exact ⟨fun u v => by simpa [same] using x u v, y⟩
  · intro p r s
    obtain ⟨x, y⟩ := g p r s
    exact ⟨fun u v => by simpa [same] using x u v, y⟩
  · intro u v
    obtain ⟨o, r, s, win, suite⟩ := i u v
    exact ⟨o, r, by simpa [same] using s, win, suite⟩

theorem EarlyWriteKept.bumpRead {w : Codec} {cfg : Config} {c : State}
    (kept : EarlyWriteKept w cfg c) : EarlyWriteKept w cfg (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact kept

/-! ## Records keep the early write slot -/

theorem bumpWrite_isSome (cfg : Config) (c : State) (kind : UInt8) :
    (bumpWrite cfg c kind).earlyWrite.isSome = c.earlyWrite.isSome := by
  unfold bumpWrite
  split
  · simp
  · rfl

theorem SendRecord.earlyWrite_isSome {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes wire : Bytes} (sent : SendRecord w k cfg c kind bytes d wire) :
    d.earlyWrite.isSome = c.earlyWrite.isSome := by
  rcases sent.frame with h | h <;> rw [h]
  exact bumpWrite_isSome cfg c kind

theorem SendChunks.earlyWrite_isSome {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    d.earlyWrite.isSome = c.earlyWrite.isSome := by
  induction sent with
  | done => rfl
  | more _ _ _ _ _ _ _ _ record _ ih => exact ih.trans record.earlyWrite_isSome

theorem EarlyWriteKept.record {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes wire : Bytes} (kept : EarlyWriteKept w cfg c)
    (sent : SendRecord w k cfg c kind bytes d wire) : EarlyWriteKept w cfg d := by
  have same := sent.same
  unfold SameButWrite at same
  have moved := kept.slot d.write d.earlyWrite sent.earlyWrite_isSome
  rw [← same] at moved
  exact moved

theorem EarlyWriteKept.chunks {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (kept : EarlyWriteKept w cfg c)
    (sent : SendChunks w k cfg c bytes d effects) : EarlyWriteKept w cfg d := by
  have same := sent.same
  unfold SameButWrite at same
  have moved := kept.slot d.write d.earlyWrite sent.earlyWrite_isSome
  rw [← same] at moved
  exact moved

/-! ## One committed message -/

section Commit

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

private theorem ew_retry : (commitMessage w k cfg c s m p).retry = (applyMessage w k cfg c s m).retry :=
  commitMessage_proj (·.retry) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_hello : (commitMessage w k cfg c s m p).hello = (applyMessage w k cfg c s m).hello :=
  commitMessage_proj (·.hello) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_earlyWrite :
    (commitMessage w k cfg c s m p).earlyWrite = (applyMessage w k cfg c s m).earlyWrite :=
  commitMessage_proj (·.earlyWrite) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_selectedPsk :
    (commitMessage w k cfg c s m p).selectedPsk = (applyMessage w k cfg c s m).selectedPsk :=
  commitMessage_proj (·.selectedPsk) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_psk : (commitMessage w k cfg c s m p).psk = (applyMessage w k cfg c s m).psk :=
  commitMessage_proj (·.psk) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_clientFinished :
    (commitMessage w k cfg c s m p).clientFinished = (applyMessage w k cfg c s m).clientFinished :=
  commitMessage_proj (·.clientFinished) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_earlyAccepted :
    (commitMessage w k cfg c s m p).earlyAccepted = (applyMessage w k cfg c s m).earlyAccepted :=
  commitMessage_proj (·.earlyAccepted) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_earlyEnded :
    (commitMessage w k cfg c s m p).earlyEnded = (applyMessage w k cfg c s m).earlyEnded :=
  commitMessage_proj (·.earlyEnded) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem ew_earlyOffered :
    (commitMessage w k cfg c s m p).earlyOffered = (applyMessage w k cfg c s m).earlyOffered :=
  commitMessage_proj (·.earlyOffered) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

end Commit

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_earlyOffered (ch : ClientHello) :
    (installEarly w k cfg c ch).earlyOffered = c.earlyOffered := by
  unfold installEarly; split <;> rfl
@[simp] theorem installHandshake_earlyOffered (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyOffered = c.earlyOffered := by
  unfold installHandshake; split <;> rfl
@[simp] theorem setTraffic_earlyOffered (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlyOffered = c.earlyOffered := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_earlyOffered (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyOffered = c.earlyOffered := by
  unfold startResponse; split <;> rfl

/-- Section 4.2.10: a client installs the early write key for a hello that
offers early_data and whose first identity it knows. -/
theorem installEarly_earlyWrite (ch : ClientHello) (client : cfg.side = .client)
    (offers : Has ch.exts 42) (known : (earlyPsk w cfg ch).isSome) :
    (installEarly w k cfg c ch).earlyWrite.isSome := by
  unfold installEarly
  split
  · rename_i none_
    rw [none_] at known
    cases known
  · simp [client, offers]

end Fields

theorem EarlyWriteKept.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (kept : EarlyWriteKept w cfg c) (order : nextPhase w c s m = some p)
    (facts : EarlyFacts w k cfg c m) :
    EarlyWriteKept w cfg (commitMessage w k cfg c s m p) := by
  intro client
  obtain ⟨kOffered, kStart, kRetry, kAnswer, kExt, kFinished, kWindow⟩ := kept client
  simp only [commitMessage_phase, ew_retry, ew_hello, ew_earlyWrite, ew_selectedPsk,
    ew_psk, ew_clientFinished, ew_earlyAccepted, ew_earlyEnded, ew_earlyOffered, commit_suite',
    commit_earlySuite, helloOf]
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
  all_goals
    try subst order
    simp only [applyMessage, installApplication, apply_ite State.retry, apply_ite State.hello,
      apply_ite State.earlyWrite, apply_ite State.selectedPsk, apply_ite State.psk,
      apply_ite State.clientFinished, apply_ite State.earlyAccepted, apply_ite State.earlyEnded,
      apply_ite State.earlyOffered,
      installEarly_retry, installEarly_hello, installEarly_selectedPsk, installEarly_psk,
      installEarly_clientFinished, installEarly_earlyAccepted, installEarly_earlyEnded,
      installEarly_earlyOffered,
      installHandshake_retry, installHandshake_hello, installHandshake_earlyWrite,
      installHandshake_clientFinished, installHandshake_earlyAccepted, installHandshake_earlyEnded,
      installHandshake_earlyOffered,
      setTraffic_retry, setTraffic_hello, setTraffic_earlyWrite, setTraffic_selectedPsk, setTraffic_psk,
      setTraffic_clientFinished, setTraffic_earlyAccepted, setTraffic_earlyEnded,
      setTraffic_earlyOffered,
      startResponse_retry, startResponse_hello, startResponse_earlyWrite, startResponse_selectedPsk,
      startResponse_psk, startResponse_clientFinished, startResponse_earlyAccepted,
      startResponse_earlyEnded, startResponse_earlyOffered, apply_ite State.suite,
      apply_ite State.earlySuite, installEarly_suite,
      installHandshake_earlySuite, setTraffic_suite, setTraffic_earlySuite, startResponse_suite,
      startResponse_earlySuite, hph]
  all_goals try simp_all [EarlyWindow, helloOf]
  case clientHello.client.start =>
    exact ⟨fun has known => installEarly_earlyWrite w k cfg _ _ client has known,
      fun q known => installEarly_earlySuite w k cfg _ _ q known⟩
  case clientHello.client.retryHello =>
    intro r0
    simp [r0] at kRetry
  case serverHello.server.answerHello =>
    rename_i sh
    obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp (facts.1.1 sh rfl)
    obtain ⟨sel, pskEq⟩ := installHandshake_selected w k cfg c sh info hinfo
    refine ⟨by split <;> simp, by split <;> simp, ?_⟩
    intro _ r0 s0
    rw [sel] at s0
    rw [pskEq, selectedPsk_zero s0]
    cases hh : c.hello with
    | none =>
      simp [helloOf, hh, earlyPsk, selectedIdentity, findExt, Has, Tls.ClientHello.exts]
    | some ch =>
      simp only [helloOf, hh, Option.getD_some]
      obtain ⟨kr, ks⟩ := kAnswer r0 ch hh
      refine ⟨fun has pk => kr has (by simpa using pk), fun q hq => ?_⟩
      cases hp : earlyPsk w cfg ch with
      | none => simp [hp] at hq
      | some p =>
        simp only [hp, Option.map_some, Option.some.injEq] at hq
        subst hq
        exact ks p hp
  case encryptedExtensions.server.encryptedExtensions =>
    rename_i es
    intro has _
    obtain ⟨r0, _, s0, hh, q, pq, _, qs, _⟩ := facts.2 es rfl has
    obtain ⟨kr, ks⟩ := kExt r0 s0
    have hh' := hh
    simp only [helloOf] at hh'
    exact ⟨hh', r0, kr hh' (by simp [pq]), qs.symm.trans (ks q pq).symm⟩
  all_goals first
    | (obtain ⟨_, rfl⟩ := order; simp)
    | (obtain ⟨_, _, rfl⟩ := order
       first | simp | (refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp))
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp)



/-! ## Every step -/

theorem EarlyWriteKept.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (kept : EarlyWriteKept w cfg c)
    (consumed : Consume w k cfg c bytes d effects work) : EarlyWriteKept w cfg d := by
  induction consumed with
  | empty c => exact kept
  | «prefix» c bytes _ _ => exact kept
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih (kept.commit ‹nextPhase _ _ _ _ = some _›
      (earlyFacts_of_checks ‹Good (handshakeChecks _ _ _ _ _ _)›))
  | malformed _ _ _ _ _ _ _ _ abort => exact EarlyWriteKept.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact EarlyWriteKept.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact EarlyWriteKept.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact EarlyWriteKept.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact EarlyWriteKept.abort abort

theorem EarlyWriteKept.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (kept : EarlyWriteKept w cfg c) (delivered : Deliver w k cfg c kind bytes d effects) :
    EarlyWriteKept w cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact kept.consume consumed
  case fatal => exact EarlyWriteKept.erase w cfg c
  case rejected => exact EarlyWriteKept.abort (by assumption)
  case canceledRejected => exact EarlyWriteKept.abort (by assumption)
  all_goals exact kept

theorem EarlyWriteKept.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (kept : EarlyWriteKept w cfg c)
    (received : ReceiveRecord w k cfg c r d effects) : EarlyWriteKept w cfg d := by
  cases received
  case plain =>
    rename_i delivered
    exact kept.deliver delivered
  case encrypted =>
    rename_i delivered
    exact EarlyWriteKept.deliver
      (EarlyWriteKept.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) kept) delivered
  case badHeader => exact EarlyWriteKept.abort (by assumption)
  case badMac => exact EarlyWriteKept.abort (by assumption)
  case badInner => exact EarlyWriteKept.abort (by assumption)
  case skipExceeded => exact EarlyWriteKept.abort (by assumption)
  case exhausted => exact EarlyWriteKept.abort (by assumption)
  all_goals exact kept

theorem EarlyWriteKept.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (kept : EarlyWriteKept w cfg c)
    (flight : LocalFlight w k cfg c messages d effects) : EarlyWriteKept w cfg d := by
  induction flight with
  | last _ _ _ order checked _ _ => exact kept.commit order (earlyFacts_of_checks checked)
  | more _ _ _ _ _ _ _ order checked _ _ _ ih =>
    exact ih (kept.commit order (earlyFacts_of_checks checked))

/-- A flight's final state has an early write key exactly where the planned
state has one: a retained key from the records, a fresh one as planned. -/
theorem EarlyWriteKept.flightSent {w : Codec} {cfg : Config} {c planned sent : State}
    (kept : EarlyWriteKept w cfg planned) (same : sent.earlyWrite.isSome = c.earlyWrite.isSome) :
    EarlyWriteKept w cfg (sentFlight c planned sent) := by
  unfold sentFlight
  refine kept.slot _ _ ?_
  split
  · rename_i plannedSome
    split
    · rename_i cSome
      rw [same, cSome, plannedSome]
    · rfl
  · rename_i plannedNone
    simpa using plannedNone

/-- Every engine step keeps `EarlyWriteKept`. -/
theorem EarlyWriteKept.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (kept : EarlyWriteKept w cfg c)
    (step : Step w k cfg c input d effects) : EarlyWriteKept w cfg d := by
  cases step
  case receive =>
    rename_i received
    exact kept.receiveRecord received
  case malformedRecord => exact EarlyWriteKept.abort (by assumption)
  case send =>
    rename_i order checked _ _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((kept.chunks chunks).commit ((nextPhase_same same _ _).trans order)
        ((earlyFacts_of_checks checked).same same))
  case sendFlight =>
    rename_i flight chunks _ _ emit
    exact emit.preserve _ (fun _ _ h => h)
      ((kept.localFlight flight).flightSent chunks.earlyWrite_isSome)
  case abortNegotiation => exact EarlyWriteKept.abort (by assumption)
  case invalidSelectedBinder => exact EarlyWriteKept.abort (by assumption)
  case invalidSelectedBinderFlight => exact EarlyWriteKept.abort (by assumption)
  case application =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case earlyApplication =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case close =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancelClose =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancel =>
    have after := kept.record ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case truncatedEnd => exact EarlyWriteKept.erase w cfg c
  case transportFailure => exact EarlyWriteKept.erase w cfg c
  case internalFailure => exact EarlyWriteKept.abort (by assumption)
  all_goals exact kept

theorem Reachable.earlyWriteKept {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : EarlyWriteKept w cfg e.connection := by
  induction reach with
  | initial => exact EarlyWriteKept.start w cfg _
  | step _ transition ih =>
    cases transition
    case input => exact ih.step ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-- RFC 8446 sections 4.2.10 and 4.5: a reachable client that has its early
data accepted and has not sent EndOfEarlyData holds the early write key, an
early-epoch key under the connection's suite, and writes its handshake
records under it (`writeTraffic`, `recordTraffic`). -/
theorem reachable_accepted_early_write {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (client : cfg.side = .client)
    (accepted : e.connection.earlyAccepted = true) (waiting : e.connection.earlyEnded = false) :
    ∃ t, e.connection.earlyWrite = some t ∧ writeTraffic cfg e.connection = t ∧
      recordTraffic cfg e.connection 22 = t ∧ t.epoch = .early ∧
      trafficSuite e.connection t = e.connection.suite ∧
      e.connection.earlyOffered = true ∧ e.connection.retry = none := by
  obtain ⟨offered, retry, some_, _, suite⟩ :=
    (reach.earlyWriteKept client).2.2.2.2.2.2 accepted waiting
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp some_
  have epoch := ((reach.recordsShape client).2.2.2.1 t ht).1
  have traffic : writeTraffic cfg e.connection = t := by
    simp [writeTraffic, client, offered, retry, waiting, ht]
  refine ⟨t, ht, traffic, by simp [recordTraffic, traffic], epoch,
    by simp [trafficSuite, epoch, suite], offered, retry⟩

#print axioms Reachable.earlyWriteKept
#print axioms reachable_accepted_early_write

end TlsEngine
