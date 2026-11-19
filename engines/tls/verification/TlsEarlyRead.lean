import TlsInvariant

/-! # A server reading accepted early data holds the early key

RFC 8446 section 4.2.10 and Appendix A.2: a server that accepts 0-RTT reads
under the early traffic key until EndOfEarlyData. The engine reads under
`readTraffic`, which is `c.earlyRead.getD c.read` in that window, so the
early key must be installed there. `reachable_early_read` says it is: at a
reachable server state with `earlyAccepted = true` and `earlyEnded = false`,
`earlyRead.isSome`.

Why: the server installs the early read key on the first ClientHello when
the hello offers early_data and its first PSK identity is known
(`installEarly`). The ServerHello selects identity 0 when it selects a PSK
whose index is 0. EncryptedExtensions accepts early data only under
`EarlyParameters` (no retry, PSK index 0, early_data in the hello, a PSK),
so the key is there. In the window that follows (the server's own flight,
then `.clientStart`) no message clears it: the client's Certificate and
Finished need `earlyAccepted = false` at `.clientStart`, and EndOfEarlyData
ends the window. `EarlyReadKept` carries these facts.
-/

namespace TlsEngine

/-- The server phases between an accepting EncryptedExtensions and
EndOfEarlyData. -/
def EarlyWindow (p : Phase) : Prop :=
  p = .serverAuth ∨ p = .serverCertificate ∨ p = .serverVerify ∨ p = .serverFinished ∨
    p = .clientStart

/-- What every reachable server state keeps about the early read key. -/
def EarlyReadKept (w : Codec) (cfg : Config) (c : State) : Prop :=
  cfg.side = .server →
    (c.phase = .start → c.retry = none) ∧
    (c.phase = .retryHello → c.retry.isSome) ∧
    (c.phase = .answerHello → c.retry = none → ∀ ch, c.hello = some ch →
      (Has ch.exts 42 → (earlyPsk w cfg ch).isSome → c.earlyRead.isSome) ∧
      ∀ q, earlyPsk w cfg ch = some q → c.earlySuite = q.suite) ∧
    (c.phase = .encryptedExtensions → c.retry = none → c.selectedPsk = some 0 →
      (Has (helloOf c).exts 42 → c.psk.isSome → c.earlyRead.isSome) ∧
      ∀ q, c.psk = some q → c.earlySuite = q.suite) ∧
    (c.clientFinished = true → c.phase = .connected) ∧
    (c.earlyAccepted = true → c.earlyEnded = false →
      c.earlyRead.isSome ∧ EarlyWindow c.phase ∧ c.suite = c.earlySuite)

theorem EarlyReadKept.erase (w : Codec) (cfg : Config) (c : State) :
    EarlyReadKept w cfg (erase c) := by
  intro _
  simp [TlsEngine.erase]

theorem EarlyReadKept.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : EarlyReadKept w cfg d := by
  rw [abort.erased]
  exact EarlyReadKept.erase w cfg c

theorem EarlyReadKept.same {w : Codec} {cfg : Config} {c d : State} (same : SameButWrite c d)
    (kept : EarlyReadKept w cfg c) : EarlyReadKept w cfg d := by
  rw [same]
  exact kept

theorem EarlyReadKept.bumpRead {w : Codec} {cfg : Config} {c : State}
    (kept : EarlyReadKept w cfg c) : EarlyReadKept w cfg (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split
  · intro server
    obtain ⟨a, b, d, e, f, g⟩ := kept server
    refine ⟨a, b, ?_, ?_, f, ?_⟩
    · intro p r ch h
      obtain ⟨read, suite⟩ := d p r ch h
      exact ⟨fun x y => by simpa using read x y, suite⟩
    · intro p r s
      obtain ⟨read, suite⟩ := e p r s
      exact ⟨fun x y => by simpa using read x y, suite⟩
    · intro x y
      obtain ⟨some_, window, suite⟩ := g x y
      exact ⟨by simpa using some_, window, suite⟩
  · exact kept

/-! ## One committed message -/

section Commit

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

private theorem commit_retry : (commitMessage w k cfg c s m p).retry = (applyMessage w k cfg c s m).retry :=
  commitMessage_proj (·.retry) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem commit_hello : (commitMessage w k cfg c s m p).hello = (applyMessage w k cfg c s m).hello :=
  commitMessage_proj (·.hello) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commit_earlyRead :
    (commitMessage w k cfg c s m p).earlyRead = (applyMessage w k cfg c s m).earlyRead :=
  commitMessage_proj (·.earlyRead) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem commit_selectedPsk :
    (commitMessage w k cfg c s m p).selectedPsk = (applyMessage w k cfg c s m).selectedPsk :=
  commitMessage_proj (·.selectedPsk) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem commit_psk : (commitMessage w k cfg c s m p).psk = (applyMessage w k cfg c s m).psk :=
  commitMessage_proj (·.psk) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem commit_clientFinished :
    (commitMessage w k cfg c s m p).clientFinished = (applyMessage w k cfg c s m).clientFinished :=
  commitMessage_proj (·.clientFinished) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem commit_earlyAccepted :
    (commitMessage w k cfg c s m p).earlyAccepted = (applyMessage w k cfg c s m).earlyAccepted :=
  commitMessage_proj (·.earlyAccepted) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
private theorem commit_earlyEnded :
    (commitMessage w k cfg c s m p).earlyEnded = (applyMessage w k cfg c s m).earlyEnded :=
  commitMessage_proj (·.earlyEnded) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commit_suite' : (commitMessage w k cfg c s m p).suite = (applyMessage w k cfg c s m).suite :=
  commitMessage_proj (·.suite) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commit_earlySuite :
    (commitMessage w k cfg c s m p).earlySuite = (applyMessage w k cfg c s m).earlySuite :=
  commitMessage_proj (·.earlySuite) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

end Commit

theorem selectedPsk_zero {w : Codec} {cfg : Config} {ch : ClientHello} {sh : ServerHello}
    (index : selectedIndex w sh = some 0) : selectedPsk w cfg ch sh = earlyPsk w cfg ch := by
  simp [selectedPsk, earlyPsk, index]

theorem helloOf_none {c : State} (none_ : c.hello = none) : ¬ Has (helloOf c).exts 42 := by
  simp [helloOf, none_, Has, findExt, Tls.ClientHello.exts]

/-! ## The fields the invariant reads, through the key installers -/

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_retry (ch : ClientHello) : (installEarly w k cfg c ch).retry = c.retry := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_hello (ch : ClientHello) : (installEarly w k cfg c ch).hello = c.hello := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_selectedPsk (ch : ClientHello) :
    (installEarly w k cfg c ch).selectedPsk = c.selectedPsk := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_psk (ch : ClientHello) : (installEarly w k cfg c ch).psk = c.psk := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_clientFinished (ch : ClientHello) :
    (installEarly w k cfg c ch).clientFinished = c.clientFinished := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_earlyAccepted (ch : ClientHello) :
    (installEarly w k cfg c ch).earlyAccepted = c.earlyAccepted := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_earlyEnded (ch : ClientHello) :
    (installEarly w k cfg c ch).earlyEnded = c.earlyEnded := by
  unfold installEarly; split <;> rfl

/-- Section 4.2.10: a server installs the early read key for a hello that
offers early_data and whose first identity it knows. -/
theorem installEarly_earlyRead (ch : ClientHello) (server : cfg.side = .server)
    (offers : Has ch.exts 42) (known : (earlyPsk w cfg ch).isSome) :
    (installEarly w k cfg c ch).earlyRead.isSome := by
  unfold installEarly
  split
  · rename_i none_
    rw [none_] at known
    cases known
  · simp [server, offers]

@[simp] theorem installHandshake_retry (sh : ServerHello) :
    (installHandshake w k cfg c sh).retry = c.retry := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installHandshake_hello (sh : ServerHello) :
    (installHandshake w k cfg c sh).hello = c.hello := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installHandshake_earlyRead (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyRead = c.earlyRead := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installHandshake_clientFinished (sh : ServerHello) :
    (installHandshake w k cfg c sh).clientFinished = c.clientFinished := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installHandshake_earlyAccepted (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyAccepted = c.earlyAccepted := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installHandshake_earlyEnded (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyEnded = c.earlyEnded := by
  unfold installHandshake; split <;> rfl

/-- Section 4.2.11: the ServerHello's selected identity names the PSK. -/
theorem installHandshake_selected (sh : ServerHello) (info : SuiteInfo)
    (suite : k.suite sh.cipherSuite = some info) :
    (installHandshake w k cfg c sh).selectedPsk = selectedIndex w sh ∧
      (installHandshake w k cfg c sh).psk =
        (selectedPsk w cfg (helloOf c) sh).map fun p => { p with secret := [] } := by
  unfold installHandshake
  rw [suite]
  simp

@[simp] theorem installHandshake_earlySuite (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlySuite = c.earlySuite := by
  unfold installHandshake; split <;> rfl
@[simp] theorem installEarly_suite (ch : ClientHello) : (installEarly w k cfg c ch).suite = c.suite := by
  unfold installEarly; split <;> rfl

/-- Section 4.2.10: the early key is the PSK's, with the PSK's suite. -/
theorem installEarly_earlySuite (ch : ClientHello) (q : Psk) (known : earlyPsk w cfg ch = some q) :
    (installEarly w k cfg c ch).earlySuite = q.suite := by
  unfold installEarly
  rw [known]

@[simp] theorem setTraffic_suite (s : Side) (t : Traffic) : (setTraffic cfg c s t).suite = c.suite := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_earlySuite (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlySuite = c.earlySuite := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_suite (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).suite = c.suite := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_earlySuite (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlySuite = c.earlySuite := by
  unfold startResponse; split <;> rfl

@[simp] theorem setTraffic_retry (s : Side) (t : Traffic) : (setTraffic cfg c s t).retry = c.retry := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_hello (s : Side) (t : Traffic) : (setTraffic cfg c s t).hello = c.hello := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_earlyRead (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlyRead = c.earlyRead := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_selectedPsk (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).selectedPsk = c.selectedPsk := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_psk (s : Side) (t : Traffic) : (setTraffic cfg c s t).psk = c.psk := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_clientFinished (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).clientFinished = c.clientFinished := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_earlyAccepted (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlyAccepted = c.earlyAccepted := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_earlyEnded (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlyEnded = c.earlyEnded := by
  unfold setTraffic; split <;> rfl

@[simp] theorem startResponse_retry (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).retry = c.retry := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_hello (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).hello = c.hello := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_earlyRead (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyRead = c.earlyRead := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_selectedPsk (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).selectedPsk = c.selectedPsk := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_psk (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).psk = c.psk := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_clientFinished (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).clientFinished = c.clientFinished := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_earlyAccepted (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyAccepted = c.earlyAccepted := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_earlyEnded (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyEnded = c.earlyEnded := by
  unfold startResponse; split <;> rfl

end Fields

/-- What the checks of an accepted message give `EarlyReadKept`: a
ServerHello names a suite the service implements, and an EncryptedExtensions
that accepts early data meets `EarlyParameters` (section 4.2.10). -/
def EarlyFacts (w : Codec) (k : Crypto) (cfg : Config) (c : State) (m : Body) : Prop :=
  CommitFacts k cfg c m ∧
    ∀ es, m = .encryptedExtensions es → Has es 42 → EarlyParameters w cfg c.nowMs c es

theorem earlyFacts_of_checks {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} (checked : Good (handshakeChecks w k cfg c s m)) : EarlyFacts w k cfg c m := by
  refine ⟨commitFacts_of_checks checked, ?_⟩
  rintro es rfl
  exact checked ((Has es 42 → EarlyParameters w cfg c.nowMs c es), 47)
    (by simp [handshakeChecks, messageChecks, eeChecks])

theorem EarlyFacts.same {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {m : Body}
    (same : SameButWrite c d) (facts : EarlyFacts w k cfg c m) : EarlyFacts w k cfg d m := by
  rw [same]
  exact facts

theorem EarlyReadKept.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {p : Phase} (kept : EarlyReadKept w cfg c) (order : nextPhase w c s m = some p)
    (facts : EarlyFacts w k cfg c m) :
    EarlyReadKept w cfg (commitMessage w k cfg c s m p) := by
  intro server
  obtain ⟨kStart, kRetry, kAnswer, kExt, kFinished, kWindow⟩ := kept server
  simp only [commitMessage_phase, commit_retry, commit_hello, commit_earlyRead, commit_selectedPsk,
    commit_psk, commit_clientFinished, commit_earlyAccepted, commit_earlyEnded, commit_suite',
    commit_earlySuite, helloOf]
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order
  all_goals
    try subst order
    simp only [applyMessage, installApplication, apply_ite State.retry, apply_ite State.hello,
      apply_ite State.earlyRead, apply_ite State.selectedPsk, apply_ite State.psk,
      apply_ite State.clientFinished, apply_ite State.earlyAccepted, apply_ite State.earlyEnded,
      installEarly_retry, installEarly_hello, installEarly_selectedPsk, installEarly_psk,
      installEarly_clientFinished, installEarly_earlyAccepted, installEarly_earlyEnded,
      installHandshake_retry, installHandshake_hello, installHandshake_earlyRead,
      installHandshake_clientFinished, installHandshake_earlyAccepted, installHandshake_earlyEnded,
      setTraffic_retry, setTraffic_hello, setTraffic_earlyRead, setTraffic_selectedPsk, setTraffic_psk,
      setTraffic_clientFinished, setTraffic_earlyAccepted, setTraffic_earlyEnded,
      startResponse_retry, startResponse_hello, startResponse_earlyRead, startResponse_selectedPsk,
      startResponse_psk, startResponse_clientFinished, startResponse_earlyAccepted,
      startResponse_earlyEnded, apply_ite State.suite, apply_ite State.earlySuite, installEarly_suite,
      installHandshake_earlySuite, setTraffic_suite, setTraffic_earlySuite, startResponse_suite,
      startResponse_earlySuite, hph]
  all_goals try simp_all [EarlyWindow, helloOf]
  case clientHello.client.start =>
    exact ⟨fun has known => installEarly_earlyRead w k cfg _ _ server has known,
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
    exact ⟨kr (by simpa [helloOf] using hh) (by simp [pq]), qs.symm.trans (ks q pq).symm⟩
  all_goals first
    | (obtain ⟨_, rfl⟩ := order; simp)
    | (obtain ⟨_, _, rfl⟩ := order
       first | simp | (refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp))
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> simp)

/-! ## Every step -/

theorem EarlyReadKept.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (kept : EarlyReadKept w cfg c)
    (consumed : Consume w k cfg c bytes d effects work) : EarlyReadKept w cfg d := by
  induction consumed with
  | empty c => exact kept
  | «prefix» c bytes _ _ => exact kept
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih (kept.commit ‹nextPhase _ _ _ _ = some _›
      (earlyFacts_of_checks ‹Good (handshakeChecks _ _ _ _ _ _)›))
  | malformed _ _ _ _ _ _ _ _ abort => exact EarlyReadKept.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact EarlyReadKept.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact EarlyReadKept.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact EarlyReadKept.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact EarlyReadKept.abort abort

theorem EarlyReadKept.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (kept : EarlyReadKept w cfg c) (delivered : Deliver w k cfg c kind bytes d effects) :
    EarlyReadKept w cfg d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact kept.consume consumed
  case fatal => exact EarlyReadKept.erase w cfg c
  case rejected => exact EarlyReadKept.abort (by assumption)
  case canceledRejected => exact EarlyReadKept.abort (by assumption)
  all_goals exact kept

theorem EarlyReadKept.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (kept : EarlyReadKept w cfg c)
    (received : ReceiveRecord w k cfg c r d effects) : EarlyReadKept w cfg d := by
  cases received
  case plain =>
    rename_i delivered
    exact kept.deliver delivered
  case encrypted =>
    rename_i delivered
    exact EarlyReadKept.deliver
      (EarlyReadKept.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) kept) delivered
  case badHeader => exact EarlyReadKept.abort (by assumption)
  case badMac => exact EarlyReadKept.abort (by assumption)
  case badInner => exact EarlyReadKept.abort (by assumption)
  case skipExceeded => exact EarlyReadKept.abort (by assumption)
  case exhausted => exact EarlyReadKept.abort (by assumption)
  all_goals exact kept

theorem EarlyReadKept.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (kept : EarlyReadKept w cfg c)
    (flight : LocalFlight w k cfg c messages d effects) : EarlyReadKept w cfg d := by
  induction flight with
  | last _ _ _ order checked _ _ => exact kept.commit order (earlyFacts_of_checks checked)
  | more _ _ _ _ _ _ _ order checked _ _ _ ih =>
    exact ih (kept.commit order (earlyFacts_of_checks checked))

/-- Every engine step keeps `EarlyReadKept`. -/
theorem EarlyReadKept.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (kept : EarlyReadKept w cfg c)
    (step : Step w k cfg c input d effects) : EarlyReadKept w cfg d := by
  cases step
  case receive =>
    rename_i received
    exact kept.receiveRecord received
  case malformedRecord => exact EarlyReadKept.abort (by assumption)
  case send =>
    rename_i sent _ _ _ _ order checked _ _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((kept.same same).commit ((nextPhase_same same _ _).trans order)
        ((earlyFacts_of_checks checked).same same))
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((kept.localFlight flight).same same)
  case abortNegotiation => exact EarlyReadKept.abort (by assumption)
  case invalidSelectedBinder => exact EarlyReadKept.abort (by assumption)
  case invalidSelectedBinderFlight => exact EarlyReadKept.abort (by assumption)
  case application =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    exact kept.same record.same
  case earlyApplication =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := kept.same record.same
    exact after
  case close =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := kept.same record.same
    exact after
  case cancelClose =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := kept.same record.same
    exact after
  case cancel =>
    have record := ‹SendRecord _ _ _ _ _ _ _ _›
    have after := kept.same record.same
    exact after
  case truncatedEnd => exact EarlyReadKept.erase w cfg c
  case transportFailure => exact EarlyReadKept.erase w cfg c
  case internalFailure => exact EarlyReadKept.abort (by assumption)
  all_goals exact kept

theorem EarlyReadKept.start (w : Codec) (cfg : Config) (now : Nat) :
    EarlyReadKept w cfg ({ nowMs := now } : State) := by
  intro _
  simp

theorem Reachable.earlyReadKept {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) : EarlyReadKept w cfg e.connection := by
  induction reach with
  | initial => exact EarlyReadKept.start w cfg _
  | step _ transition ih =>
    cases transition
    case input => exact ih.step ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-- RFC 8446 section 4.2.10 and Appendix A.2: a reachable server that has
accepted early data and not yet read EndOfEarlyData holds the early read
key, so `readTraffic` is that key. -/
theorem reachable_early_read {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (server : cfg.side = .server)
    (accepted : e.connection.earlyAccepted = true) (waiting : e.connection.earlyEnded = false) :
    e.connection.earlyRead.isSome :=
  ((reach.earlyReadKept server).2.2.2.2.2 accepted waiting).1

/-- The same state reads under the early key. -/
theorem reachable_early_readTraffic {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (server : cfg.side = .server)
    (accepted : e.connection.earlyAccepted = true) (waiting : e.connection.earlyEnded = false) :
    ∃ t, e.connection.earlyRead = some t ∧ readTraffic cfg e.connection = t := by
  obtain ⟨t, some_⟩ := Option.isSome_iff_exists.mp (reachable_early_read reach server accepted waiting)
  exact ⟨t, some_, by simp [readTraffic, server, accepted, waiting, some_]⟩

/-- In that window the server is in its own flight or waits for the client's
EndOfEarlyData (Appendix A.2). -/
theorem reachable_early_window {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (server : cfg.side = .server)
    (accepted : e.connection.earlyAccepted = true) (waiting : e.connection.earlyEnded = false) :
    EarlyWindow e.connection.phase :=
  ((reach.earlyReadKept server).2.2.2.2.2 accepted waiting).2.1

#print axioms reachable_early_read
#print axioms reachable_early_readTraffic

/-- Section 4.2.10: to accept early data the server "MUST verify that the
following values are the same as those associated with the selected PSK",
among them "The selected cipher suite". So while it reads accepted early
data the connection suite is the early key's suite (`EarlyParameters`,
`p.suite = c.suite`; `installEarly` takes the PSK's suite). -/
theorem reachable_early_suite {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (server : cfg.side = .server)
    (accepted : e.connection.earlyAccepted = true) (waiting : e.connection.earlyEnded = false) :
    e.connection.suite = e.connection.earlySuite :=
  ((reach.earlyReadKept server).2.2.2.2.2 accepted waiting).2.2

/-- So the engine's receiver, which opens with `c.suite`, opens under the
read key's own suite (`trafficSuite`), the suite the run's read crypto uses. -/
theorem reachable_early_trafficSuite {w : Codec} {k : Crypto} {cfg : Config} {e : Endpoint}
    (reach : Reachable w k cfg e) (server : cfg.side = .server)
    (accepted : e.connection.earlyAccepted = true) (waiting : e.connection.earlyEnded = false) :
    trafficSuite e.connection (readTraffic cfg e.connection) = e.connection.suite := by
  have same := reachable_early_suite reach server accepted waiting
  unfold trafficSuite
  split <;> simp [same]

#print axioms reachable_early_trafficSuite

end TlsEngine
