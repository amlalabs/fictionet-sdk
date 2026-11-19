import TlsRunKeys
import TlsEarlyRead
import TlsFinished
import TlsHelloRun

/-! # Every state that reads with a key name holds the same key

`LabeledRun.readCrypto` defines the run's peer key of each protocol name
(`Tls.TrafficKey`, RFC 8446 sections 2 and 7.1) by the first state that
holds a key of that name (`LabeledRun.readHolder`). The engine opens each
record with the key of its own state (`ReceiveRecord.encrypted`). The two
agree because a key name never changes its material:
`LabeledRun.readAt_stable` says that any two states of a run that read with
a key of the same name hold the same secret, the same suite and the same
hash for it (`SameKey`). Only the sequence number moves.

Why. Each name has one installer: the early key is installed at the first
ClientHello (`installEarly`, section 4.2.10), the handshake key at the
ServerHello (`installHandshake`, section 7.1), generation 0 of the
application key at a Finished (section 7.1), and generation `n + 1` at the
peer's `n + 1`-th KeyUpdate (section 4.6.3), which the run's log counts
(`LabeledRun.peerUpdates`). After a key of a name is dropped (by a
HelloRetryRequest, EncryptedExtensions, EndOfEarlyData, a Finished, a
KeyUpdate or a failure) no state holds that name again (`ReadGone`): the
installers run only before the phases that drop them, the log's count only
grows, and a failed state holds nothing.

`ReadMove` is what one step does to the read side; `StepL.readOut` proves
it for every step. -/

namespace TlsEngine

noncomputable section

open Classical

/-! ## Definitions -/

/-- A key's material without its sequence number. -/
def keyOf (t : Traffic) : Epoch × Bytes := (t.epoch, t.secret)

/-- An application epoch, of either tag. -/
def IsApp (e : Epoch) : Prop := ∃ tag, e = .application tag

/-- No early key can be installed any more: the first ClientHello is past
(`installEarly` runs only at `.start`, or at `.retryHello` with no retry). -/
def Settled (c : State) : Prop := c.phase ≠ .start ∧ (c.phase = .retryHello → c.retry.isSome)

/-- No handshake key can be installed any more: the ServerHello is past. -/
def PastHello (c : State) : Prop := ¬ EarlyPhase c.phase

/-- The phases after the server's Finished (section 4.4.4). -/
def PostServer (p : Phase) : Prop :=
  p = .clientStart ∨ p = .clientCertificate ∨ p = .clientVerify ∨ p = .clientFinished ∨
    p = .connected

/-- The shape of the read keys: the early read key has the early epoch, the
ordinary one never does, and the early read key exists only after the
first ClientHello and before a HelloRetryRequest. A Finished moves the
phase on (sections 4.4.4 and 7.2), and an application read key exists only
after the peer's Finished: from `.clientStart` at a client, at
`.connected` at a server. -/
def ReadShape (cfg : Config) (c : State) : Prop :=
  (∀ t ∈ c.earlyRead, t.epoch = .early) ∧ c.read.epoch ≠ .early ∧
    (c.earlyRead.isSome → c.phase ≠ .start ∧ c.phase ≠ .retryHello) ∧
    (c.serverFinished = true → PostServer c.phase) ∧
    (c.clientFinished = true → c.phase = .connected) ∧
    (IsApp c.read.epoch → PostServer c.phase ∧ (cfg.side = .server → c.phase = .connected)) ∧
    (c.read.epoch ≠ .plaintext → PastHello c)

/-- A failed state reads with nothing. -/
def FailedEmpty (c : State) : Prop :=
  c.failed = true → c.read.epoch = .plaintext ∧ c.earlyRead = none

/-- What one step does to the read side. `ku` holds when the step took a
KeyUpdate from the peer. -/
structure ReadMove (cfg : Config) (c d : State) (ku : Prop) : Prop where
  failed : d.failed = c.failed
  early : Settled c → Settled d ∧ d.earlySuite = c.earlySuite ∧ d.earlyHash = c.earlyHash ∧
    (d.earlyRead.map keyOf = c.earlyRead.map keyOf ∨ d.earlyRead = none)
  main : ReadShape cfg c → PastHello c → PastHello d ∧ d.suite = c.suite ∧ d.hash = c.hash ∧
    (keyOf d.read = keyOf c.read ∨ (¬ IsApp c.read.epoch ∧ IsApp d.read.epoch) ∨
      (ku ∧ IsApp d.read.epoch))
  shape : ReadShape cfg c → ReadShape cfg d
  empty : FailedEmpty c → FailedEmpty d

/-- One step: it ends failed and reads with nothing, or it moves the read
side as `ReadMove` says. -/
def ReadOut (cfg : Config) (c d : State) (ku : Prop) : Prop :=
  (∃ c0, d = erase c0) ∨ ReadMove cfg c d ku

/-- Two states with the same read side. -/
def ReadLike (c d : State) : Prop :=
  d.failed = c.failed ∧ d.phase = c.phase ∧ d.retry = c.retry ∧ keyOf d.read = keyOf c.read ∧
    d.earlyRead.map keyOf = c.earlyRead.map keyOf ∧ d.suite = c.suite ∧ d.hash = c.hash ∧
    d.earlySuite = c.earlySuite ∧ d.earlyHash = c.earlyHash ∧
    d.serverFinished = c.serverFinished ∧ d.clientFinished = c.clientFinished

/-! ## Moves compose -/

section Compose

variable {cfg : Config}

theorem keyOf_epoch {a b : Traffic} (h : keyOf a = keyOf b) : a.epoch = b.epoch :=
  congrArg Prod.fst h

theorem keyOf_secret {a b : Traffic} (h : keyOf a = keyOf b) : a.secret = b.secret :=
  congrArg Prod.snd h

theorem map_keyOf_some {a : Option Traffic} {t : Traffic} (h : a.map keyOf = some (keyOf t)) :
    ∃ t0, a = some t0 ∧ keyOf t0 = keyOf t := by
  cases a with
  | none => simp at h
  | some t0 => exact ⟨t0, rfl, by simpa using h⟩

theorem ReadLike.refl (c : State) : ReadLike c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ReadLike.trans {a b c : State} (x : ReadLike a b) (y : ReadLike b c) : ReadLike a c := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := x
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11⟩ := y
  exact ⟨y1.trans x1, y2.trans x2, y3.trans x3, y4.trans x4, y5.trans x5, y6.trans x6,
    y7.trans x7, y8.trans x8, y9.trans x9, y10.trans x10, y11.trans x11⟩

theorem ReadLike.move {c d : State} (like : ReadLike c d) (ku : Prop) : ReadMove cfg c d ku := by
  obtain ⟨f, ph, rt, rd, er, su, ha, es, eh, sf, cf⟩ := like
  refine ⟨f, fun ⟨s1, s2⟩ => ⟨⟨by rw [ph]; exact s1, by rw [ph, rt]; exact s2⟩, es, eh, Or.inl er⟩,
    fun _ past => ⟨by unfold PastHello at *; rw [ph]; exact past, su, ha, Or.inl rd⟩, ?_, ?_⟩
  rotate_left
  · intro fe hd
    obtain ⟨r0, e0⟩ := fe (f ▸ hd)
    refine ⟨by rw [keyOf_epoch rd]; exact r0, ?_⟩
    rw [e0] at er
    simpa using er
  rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩
  refine ⟨fun t mem => ?_, by rw [keyOf_epoch rd]; exact e2, fun some_ => ?_,
    fun h => by rw [ph]; exact e4 (by rw [← sf]; exact h),
    fun h => by rw [ph]; exact e5 (by rw [← cf]; exact h),
    fun h => by rw [ph]; exact e6 (by rw [← keyOf_epoch rd]; exact h),
    fun h => by unfold PastHello; rw [ph]; exact e7 (by rw [← keyOf_epoch rd]; exact h)⟩
  · have : d.earlyRead.map keyOf = some (keyOf t) := by simp [Option.mem_def.mp mem]
    rw [er] at this
    obtain ⟨t0, h0, k0⟩ := map_keyOf_some this
    rw [← keyOf_epoch k0]
    exact e1 t0 h0
  · have : (c.earlyRead.map keyOf).isSome := by rw [← er]; simpa using some_
    rw [ph]
    exact e3 (by simpa using this)

theorem ReadMove.mono {c d : State} {ku ku' : Prop} (move : ReadMove cfg c d ku) (imp : ku → ku') :
    ReadMove cfg c d ku' :=
  { move with
    main := fun sh past => by
      obtain ⟨a, b, e, f⟩ := move.main sh past
      refine ⟨a, b, e, ?_⟩
      rcases f with f | f | ⟨k, f⟩
      · exact Or.inl f
      · exact Or.inr (Or.inl f)
      · exact Or.inr (Or.inr ⟨imp k, f⟩) }

theorem ReadMove.trans {a b c : State} {ku1 ku2 : Prop} (x : ReadMove cfg a b ku1)
    (y : ReadMove cfg b c ku2) : ReadMove cfg a c (ku1 ∨ ku2) := by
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
    have app2 : keyOf c.read = keyOf b.read ∨ IsApp c.read.epoch ∧
        (¬ IsApp b.read.epoch ∨ ku2) := by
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
theorem ReadMove.out {a b c : State} {ku1 ku2 : Prop} (x : ReadMove cfg a b ku1)
    (y : ReadOut cfg b c ku2) : ReadOut cfg a c (ku1 ∨ ku2) := by
  rcases y with y | y
  · exact Or.inl y
  · exact Or.inr (x.trans y)

theorem ReadOut.mono {c d : State} {ku ku' : Prop} (out : ReadOut cfg c d ku) (imp : ku → ku') :
    ReadOut cfg c d ku' := by
  rcases out with o | o
  · exact Or.inl o
  · exact Or.inr (o.mono imp)

theorem ReadOut.erase (c : State) (ku : Prop) : ReadOut cfg c (erase c) ku :=
  Or.inl ⟨c, rfl⟩

end Compose

/-! ## One committed message -/

section Commit

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

theorem commit_read : (commitMessage w k cfg c s m p).read = (applyMessage w k cfg c s m).read :=
  commitMessage_proj (·.read) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commit_hash' : (commitMessage w k cfg c s m p).hash = (applyMessage w k cfg c s m).hash :=
  commitMessage_proj (·.hash) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commit_earlyHash :
    (commitMessage w k cfg c s m p).earlyHash = (applyMessage w k cfg c s m).earlyHash :=
  commitMessage_proj (·.earlyHash) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

end Commit

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State)

@[simp] theorem installEarly_read (ch : ClientHello) : (installEarly w k cfg c ch).read = c.read := by
  unfold installEarly; split <;> rfl
@[simp] theorem installEarly_hash (ch : ClientHello) : (installEarly w k cfg c ch).hash = c.hash := by
  unfold installEarly; split <;> rfl
@[simp] theorem installHandshake_earlyHash (sh : ServerHello) :
    (installHandshake w k cfg c sh).earlyHash = c.earlyHash := by
  unfold installHandshake; split <;> rfl
@[simp] theorem setTraffic_earlyHash (s : Side) (t : Traffic) :
    (setTraffic cfg c s t).earlyHash = c.earlyHash := by
  unfold setTraffic; split <;> rfl
@[simp] theorem setTraffic_hash (s : Side) (t : Traffic) : (setTraffic cfg c s t).hash = c.hash := by
  unfold setTraffic; split <;> rfl
@[simp] theorem startResponse_read (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).read = c.read := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_hash (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).hash = c.hash := by
  unfold startResponse; split <;> rfl
@[simp] theorem startResponse_earlyHash (s : Side) (cert : Certificate) :
    (startResponse w k cfg c s cert).earlyHash = c.earlyHash := by
  unfold startResponse; split <;> rfl

/-- Section 4.2.10: the early key installed at the ClientHello has the
early epoch. -/
theorem installEarly_shape (ch : ClientHello) :
    (∀ t ∈ (installEarly w k cfg c ch).earlyRead, t.epoch = .early) ∨
      (installEarly w k cfg c ch).earlyRead = c.earlyRead := by
  unfold installEarly
  split
  · exact Or.inr rfl
  · left
    intro t mem
    simp only at mem
    split at mem
    · simp at mem; rw [← mem]
    · simp at mem

/-- Section 7.1: the handshake read key. -/
theorem installHandshake_read (sh : ServerHello) :
    (installHandshake w k cfg c sh).read = c.read ∨
      (installHandshake w k cfg c sh).read.epoch = .handshake := by
  unfold installHandshake
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

end Fields

section CommitR

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (p : Phase)

theorem commitR_retry : (commitMessage w k cfg c s m p).retry = (applyMessage w k cfg c s m).retry :=
  commitMessage_proj (·.retry) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitR_earlyRead :
    (commitMessage w k cfg c s m p).earlyRead = (applyMessage w k cfg c s m).earlyRead :=
  commitMessage_proj (·.earlyRead) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitR_suite : (commitMessage w k cfg c s m p).suite = (applyMessage w k cfg c s m).suite :=
  commitMessage_proj (·.suite) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitR_serverFinished :
    (commitMessage w k cfg c s m p).serverFinished = (applyMessage w k cfg c s m).serverFinished :=
  commitMessage_proj (·.serverFinished) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitR_clientFinished :
    (commitMessage w k cfg c s m p).clientFinished = (applyMessage w k cfg c s m).clientFinished :=
  commitMessage_proj (·.clientFinished) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p
theorem commitR_earlySuite :
    (commitMessage w k cfg c s m p).earlySuite = (applyMessage w k cfg c s m).earlySuite :=
  commitMessage_proj (·.earlySuite) (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

end CommitR

section Move

variable {w : Codec} {k : Crypto} {cfg : Config}

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- The early side of one committed message: past the first ClientHello,
the early suite and hash stay, and the early read key stays or goes. -/
theorem commit_early {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (settled : Settled c) :
    Settled (commitMessage w k cfg c s m p) ∧
      (commitMessage w k cfg c s m p).earlySuite = c.earlySuite ∧
      (commitMessage w k cfg c s m p).earlyHash = c.earlyHash ∧
      ((commitMessage w k cfg c s m p).earlyRead.map keyOf = c.earlyRead.map keyOf ∨
        (commitMessage w k cfg c s m p).earlyRead = none) := by
  obtain ⟨ns, rt⟩ := settled
  simp only [Settled, commitMessage_phase, commitR_retry, commitR_earlySuite, commit_earlyHash,
    commitR_earlyRead]
  cases m <;> cases s <;> cases hph : c.phase <;> simp [nextPhase, hph] at order ns rt ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (simp only [applyMessage, installApplication, setTraffic]; (repeat' split) <;> simp_all)

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- The ordinary read side of one committed message: past the ServerHello,
the suite and hash stay, and the read key stays, becomes the first
application key, or changes at the peer's KeyUpdate (sections 4.4.4, 4.6.3
and 7.2). -/
theorem commit_main {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (past : PastHello c) (shape : ReadShape cfg c) :
    PastHello (commitMessage w k cfg c s m p) ∧
      (commitMessage w k cfg c s m p).suite = c.suite ∧
      (commitMessage w k cfg c s m p).hash = c.hash ∧
      (keyOf (commitMessage w k cfg c s m p).read = keyOf c.read ∨
        (¬ IsApp c.read.epoch ∧ IsApp (commitMessage w k cfg c s m p).read.epoch) ∨
        (((∃ req, m = .keyUpdate req) ∧ s = cfg.side.peer) ∧
          IsApp (commitMessage w k cfg c s m p).read.epoch)) := by
  obtain ⟨_, _, _, _, _, e6, _⟩ := shape
  simp only [PastHello, EarlyPhase, commitMessage_phase, commitR_suite, commit_hash', commit_read]
    at past ⊢
  simp only [IsApp, PostServer] at e6
  cases hside : cfg.side <;> cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, hside] at order past e6 ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (try simp only [applyMessage, installApplication, setTraffic, startResponse])
  all_goals ((repeat' split) <;> simp_all [keyOf, IsApp, Side.peer])

set_option linter.unusedTactic false in
set_option maxHeartbeats 4000000 in
/-- One committed message keeps the shape of the read keys. -/
theorem commit_shape {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (shape : ReadShape cfg c) :
    ReadShape cfg (commitMessage w k cfg c s m p) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := shape
  simp only [ReadShape, commitMessage_phase, commit_read, commitR_earlyRead, commitR_serverFinished,
    commitR_clientFinished, IsApp, PostServer, PastHello, EarlyPhase] at e6 e7 ⊢
  simp only [PostServer] at e4
  cases hside : cfg.side <;> cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, hside] at order e3 e4 e5 e6 e7 ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (try simp only [applyMessage, installApplication, installEarly, installHandshake,
    setTraffic, startResponse])
  all_goals ((repeat' split) <;> simp_all)

end Move

end

end TlsEngine
