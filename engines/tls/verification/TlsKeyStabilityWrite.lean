import TlsKeyStabilityRun

/-! # Key stability, write side: one committed message and one step

The write twin of TlsKeyStability.lean. `LabeledRun.recordSeal` and
`LabeledRun.recordIv` define the run's own key of each protocol name
(`Tls.TrafficKey`, RFC 8446 sections 2 and 7.1) by the first state that
holds a key of that name (`LabeledRun.writeHolder`). The engine seals each
record with the key of its own state (`SendRecord.encrypted`). The two agree
because an own key name never changes its material: each name has one
installer, and a dropped name never comes back.

- The early write key is installed at the client's first ClientHello
  (`installEarly`, section 4.2.10) and dropped by a HelloRetryRequest, an
  EncryptedExtensions without early_data, EndOfEarlyData or the client's
  Finished (sections 4.2.10, 4.5 and 7.1).
- The handshake write key is installed at the ServerHello (`installHandshake`,
  section 7.1) and replaced by this endpoint's own Finished.
- Generation 0 of the application write key is installed by this endpoint's
  own Finished (section 7.1), generation `n + 1` by its own `n + 1`-th
  KeyUpdate (section 4.6.3), which the run's log counts
  (`LabeledRun.ownUpdates`).

Records move only the sequence number (`bump`, section 5.3). A flight sends
its records with the keys of the state before it and keeps those counters
unless the flight changed the key (`sentFlight`); `WriteMove.sentFlight`
shows that this never puts a different key under an old name.

`WriteMove` is what one step does to the write side; `StepL.writeOut`
proves it for every step. -/

namespace TlsEngine

noncomputable section

open Classical

/-! ## Definitions -/

/-- The shape of the write keys: the early write key has the early epoch,
the ordinary one never does, and the early write key exists only after the
first ClientHello and before a HelloRetryRequest. An application write key
exists only after this endpoint's own Finished: from `.clientStart` at a
server (section 4.4.4, the server's Finished comes first), at `.connected`
at a client. -/
def WriteShape (cfg : Config) (c : State) : Prop :=
  (∀ t ∈ c.earlyWrite, t.epoch = .early) ∧ c.write.epoch ≠ .early ∧
    (c.earlyWrite.isSome → c.phase ≠ .start ∧ c.phase ≠ .retryHello) ∧
    (c.serverFinished = true → PostServer c.phase) ∧
    (c.clientFinished = true → c.phase = .connected) ∧
    (IsApp c.write.epoch → PostServer c.phase ∧ (cfg.side = .client → c.phase = .connected)) ∧
    (c.write.epoch ≠ .plaintext → PastHello c)

/-- A failed state writes with nothing. -/
def WriteEmpty (c : State) : Prop :=
  c.failed = true → c.write.epoch = .plaintext ∧ c.earlyWrite = none

/-- What one step does to the write side. `ku` holds when the step sent a
KeyUpdate of this endpoint's own. -/
structure WriteMove (cfg : Config) (c d : State) (ku : Prop) : Prop where
  failed : d.failed = c.failed
  early : Settled c → Settled d ∧ d.earlySuite = c.earlySuite ∧ d.earlyHash = c.earlyHash ∧
    (d.earlyWrite.map keyOf = c.earlyWrite.map keyOf ∨ d.earlyWrite = none)
  main : WriteShape cfg c → PastHello c → PastHello d ∧ d.suite = c.suite ∧ d.hash = c.hash ∧
    (keyOf d.write = keyOf c.write ∨ (¬ IsApp c.write.epoch ∧ IsApp d.write.epoch) ∨
      (ku ∧ IsApp d.write.epoch))
  shape : WriteShape cfg c → WriteShape cfg d
  empty : WriteEmpty c → WriteEmpty d

/-- One step: it ends failed and writes with nothing, or it moves the write
side as `WriteMove` says. -/
def WriteOut (cfg : Config) (c d : State) (ku : Prop) : Prop :=
  (∃ c0, d = erase c0) ∨ WriteMove cfg c d ku

/-- Two states with the same write keys, up to their sequence numbers. -/
def WriteLike (c d : State) : Prop :=
  d.failed = c.failed ∧ d.phase = c.phase ∧ d.retry = c.retry ∧ keyOf d.write = keyOf c.write ∧
    d.earlyWrite.map keyOf = c.earlyWrite.map keyOf ∧ d.suite = c.suite ∧ d.hash = c.hash ∧
    d.earlySuite = c.earlySuite ∧ d.earlyHash = c.earlyHash ∧
    d.serverFinished = c.serverFinished ∧ d.clientFinished = c.clientFinished

/-! ## Moves compose -/

section Compose

variable {cfg : Config}

theorem WriteLike.refl (c : State) : WriteLike c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem WriteLike.trans {a b c : State} (x : WriteLike a b) (y : WriteLike b c) : WriteLike a c := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := x
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11⟩ := y
  exact ⟨y1.trans x1, y2.trans x2, y3.trans x3, y4.trans x4, y5.trans x5, y6.trans x6,
    y7.trans x7, y8.trans x8, y9.trans x9, y10.trans x10, y11.trans x11⟩

theorem WriteLike.move {c d : State} (like : WriteLike c d) (ku : Prop) : WriteMove cfg c d ku := by
  obtain ⟨f, ph, rt, wr, ew, su, ha, es, eh, sf, cf⟩ := like
  refine ⟨f, fun ⟨s1, s2⟩ => ⟨⟨by rw [ph]; exact s1, by rw [ph, rt]; exact s2⟩, es, eh, Or.inl ew⟩,
    fun _ past => ⟨by unfold PastHello at *; rw [ph]; exact past, su, ha, Or.inl wr⟩, ?_, ?_⟩
  rotate_left
  · intro fe hd
    obtain ⟨w0, e0⟩ := fe (f ▸ hd)
    refine ⟨by rw [keyOf_epoch wr]; exact w0, ?_⟩
    rw [e0] at ew
    simpa using ew
  rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
  refine ⟨fun t mem => ?_, by rw [keyOf_epoch wr]; exact e2, fun some_ => ?_,
    fun h => by rw [ph]; exact e4 (by rw [← sf]; exact h),
    fun h => by rw [ph]; exact e5 (by rw [← cf]; exact h),
    fun h => by rw [ph]; exact e6 (by rw [← keyOf_epoch wr]; exact h),
    fun h => by unfold PastHello; rw [ph]; exact e7 (by rw [← keyOf_epoch wr]; exact h)⟩
  · have : d.earlyWrite.map keyOf = some (keyOf t) := by simp [Option.mem_def.mp mem]
    rw [ew] at this
    obtain ⟨t0, h0, k0⟩ := map_keyOf_some this
    rw [← keyOf_epoch k0]
    exact e1 t0 h0
  · have : (c.earlyWrite.map keyOf).isSome := by rw [← ew]; simpa using some_
    rw [ph]
    exact e3 (by simpa using this)

theorem WriteMove.mono {c d : State} {ku ku' : Prop} (move : WriteMove cfg c d ku) (imp : ku → ku') :
    WriteMove cfg c d ku' :=
  { move with
    main := fun sh past => by
      obtain ⟨a, b, e, f⟩ := move.main sh past
      refine ⟨a, b, e, ?_⟩
      rcases f with f | f | ⟨k, f⟩
      · exact Or.inl f
      · exact Or.inr (Or.inl f)
      · exact Or.inr (Or.inr ⟨imp k, f⟩) }

theorem WriteMove.trans {a b c : State} {ku1 ku2 : Prop} (x : WriteMove cfg a b ku1)
    (y : WriteMove cfg b c ku2) : WriteMove cfg a c (ku1 ∨ ku2) := by
  refine ⟨y.failed.trans x.failed, fun settled => ?_, fun sh past => ?_, fun s => y.shape (x.shape s),
    fun e => y.empty (x.empty e)⟩
  · obtain ⟨s1, su1, h1, r1⟩ := x.early settled
    obtain ⟨s2, su2, h2, r2⟩ := y.early s1
    refine ⟨s2, su2.trans su1, h2.trans h1, ?_⟩
    rcases r2 with r2 | r2
    · rcases r1 with r1 | r1
      · exact Or.inl (r2.trans r1)
      · rw [r1] at r2
        exact Or.inr (by simpa using r2)
    · exact Or.inr r2
  · obtain ⟨p1, su1, h1, r1⟩ := x.main sh past
    obtain ⟨p2, su2, h2, r2⟩ := y.main (x.shape sh) p1
    refine ⟨p2, su2.trans su1, h2.trans h1, ?_⟩
    have app2 : keyOf c.write = keyOf b.write ∨ IsApp c.write.epoch ∧
        (¬ IsApp b.write.epoch ∨ ku2) := by
      rcases r2 with r2 | ⟨h, app⟩ | ⟨k, app⟩
      · exact Or.inl r2
      · exact Or.inr ⟨app, Or.inl h⟩
      · exact Or.inr ⟨app, Or.inr k⟩
    rcases r1 with r1 | ⟨h, app1⟩ | ⟨k1, app1⟩
    · rcases app2 with e | ⟨app, h | k⟩
      · exact Or.inl (e.trans r1)
      · exact Or.inr (Or.inl ⟨by rw [← keyOf_epoch r1]; exact h, app⟩)
      · exact Or.inr (Or.inr ⟨Or.inr k, app⟩)
    · rcases app2 with e | ⟨app, _⟩
      · exact Or.inr (Or.inl ⟨h, by rw [keyOf_epoch e]; exact app1⟩)
      · exact Or.inr (Or.inl ⟨h, app⟩)
    · rcases app2 with e | ⟨app, _⟩
      · exact Or.inr (Or.inr ⟨Or.inl k1, by rw [keyOf_epoch e]; exact app1⟩)
      · exact Or.inr (Or.inr ⟨Or.inl k1, app⟩)

/-- A move followed by a step. -/
theorem WriteMove.out {a b c : State} {ku1 ku2 : Prop} (x : WriteMove cfg a b ku1)
    (y : WriteOut cfg b c ku2) : WriteOut cfg a c (ku1 ∨ ku2) := by
  rcases y with y | y
  · exact Or.inl y
  · exact Or.inr (x.trans y)

theorem WriteOut.mono {c d : State} {ku ku' : Prop} (out : WriteOut cfg c d ku) (imp : ku → ku') :
    WriteOut cfg c d ku' := by
  rcases out with o | o
  · exact Or.inl o
  · exact Or.inr (o.mono imp)

end Compose

/-! ## One committed message -/

section Commit

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

theorem commitW_write : (commitMessage w k cfg c s m p).write = (applyMessage w k cfg c s m).write :=
  commitMessage_proj (·.write) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitW_earlyWrite :
    (commitMessage w k cfg c s m p).earlyWrite = (applyMessage w k cfg c s m).earlyWrite :=
  commitMessage_proj (·.earlyWrite) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

@[simp] private theorem installHandshake_earlyWrite (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyWrite = c.earlyWrite := by
  unfold installHandshake; split <;> rfl
@[simp] private theorem startResponse_earlyWrite (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyWrite = c.earlyWrite := by
  unfold startResponse; split <;> rfl

/-- `setTraffic` once the endpoint's side is known. -/
theorem setTraffic_side {cfg : Config} {c : State} {sd : Side} (side : cfg.side = sd)
    (sender : Side) (t : Traffic) :
    setTraffic cfg c sender t = if sender = sd then { c with write := t } else { c with read := t } := by
  unfold setTraffic; rw [side]

end Commit

section Move

variable {w : Codec} {k : Crypto} {cfg : Config}

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- The early side of one committed message: past the first ClientHello,
the early suite and hash stay, and the early write key stays or goes. -/
theorem commitW_early {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (settled : Settled c) :
    Settled (commitMessage w k cfg c s m p) ∧
      (commitMessage w k cfg c s m p).earlySuite = c.earlySuite ∧
      (commitMessage w k cfg c s m p).earlyHash = c.earlyHash ∧
      ((commitMessage w k cfg c s m p).earlyWrite.map keyOf = c.earlyWrite.map keyOf ∨
        (commitMessage w k cfg c s m p).earlyWrite = none) := by
  obtain ⟨ns, rt⟩ := settled
  simp only [Settled, commitMessage_phase, commitR_retry, commitR_earlySuite, commit_earlyHash,
    commitW_earlyWrite]
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order ns rt ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (simp only [applyMessage, installApplication, setTraffic]; (repeat' split) <;> simp_all)

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- The ordinary write side of one committed message: past the ServerHello,
the suite and hash stay, and the write key stays, becomes the first
application key at this endpoint's own Finished, or changes at its own
KeyUpdate (sections 4.4.4, 4.6.3 and 7.2). -/
theorem commitW_main {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (past : PastHello c) (shape : WriteShape cfg c) :
    PastHello (commitMessage w k cfg c s m p) ∧
      (commitMessage w k cfg c s m p).suite = c.suite ∧
      (commitMessage w k cfg c s m p).hash = c.hash ∧
      (keyOf (commitMessage w k cfg c s m p).write = keyOf c.write ∨
        (¬ IsApp c.write.epoch ∧ IsApp (commitMessage w k cfg c s m p).write.epoch) ∨
        (((∃ req, m = .keyUpdate req) ∧ s = cfg.side) ∧
          IsApp (commitMessage w k cfg c s m p).write.epoch)) := by
  obtain ⟨_, _, _, _, _, e6, _⟩ := shape
  simp only [PastHello, EarlyPhase, commitMessage_phase, commitR_suite, commit_hash', commitW_write]
    at past ⊢
  simp only [IsApp, PostServer] at e6
  cases hside : cfg.side <;> cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, hside] at order past e6 ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (try simp only [applyMessage, installApplication, setTraffic, startResponse])
  all_goals ((repeat' split) <;> simp_all [keyOf, IsApp])
  -- What `simp_all` leaves holds `Side.client = cfg.side` and `Side.server = cfg.side`.
  all_goals exact absurd (‹Side.client = cfg.side›.trans ‹Side.server = cfg.side›.symm) (by decide)

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- One committed message keeps the shape of the write keys. -/
theorem commitW_shape {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (shape : WriteShape cfg c) :
    WriteShape cfg (commitMessage w k cfg c s m p) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := shape
  simp only [WriteShape, commitMessage_phase, commitW_write, commitW_earlyWrite,
    commitR_serverFinished, commitR_clientFinished, IsApp, PostServer, PastHello, EarlyPhase]
    at e6 e7 ⊢
  simp only [PostServer] at e4
  cases hside : cfg.side <;> cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, hside] at order e3 e4 e5 e6 e7 ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (try simp only [applyMessage, installApplication, installEarly, installHandshake,
    setTraffic, startResponse])
  all_goals ((repeat' split) <;> simp_all)

/-- `WriteMove` for one committed message. -/
theorem commitW_move {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (running : c.failed = false) :
    WriteMove cfg c (commitMessage w k cfg c s m p) ((∃ req, m = .keyUpdate req) ∧ s = cfg.side) where
  failed := commit_failed w k cfg c s m p
  early := commitW_early order
  main := fun shape past => commitW_main order past shape
  shape := commitW_shape order
  empty := fun _ hd => by
    rw [commit_failed, running] at hd
    cases hd

end Move

end

end TlsEngine
