import TlsKeyStabilityWrite

/-! # Key stability, write side, over every step and every run

`StepL.writeOut` lifts the commit-level facts of TlsKeyStabilityWrite.lean
to every engine step: a step erases the state, or moves the write side as
`WriteMove` says, with an own KeyUpdate counted in its log. Over a run this
gives `LabeledRun.writeAt_stable`: two states that write with a key of the
same protocol name hold the same secret, suite and hash for it (RFC 8446
sections 4.6.3, 5.3 and 7.3). `LabeledRun.recordSeal_at` then says the run's
AEAD and write_iv for a key name are the engine's own at every state that
holds the key, not only at the first one.

Records move the sequence number only (`WriteLike.bumpWrite`). A flight keeps
the counters of the state before it unless it changed the key
(`sentFlight`); `WriteMove.sentFlight` covers both branches. -/

namespace TlsEngine

noncomputable section

open Classical

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- KeyUpdates of this endpoint's own among a step's observations. -/
def ownKU (cfg : Config) (obs : List Obs) : Nat :=
  Tls.historyKeyUpdates (fromServerOf cfg) (obsEvents obs)

theorem ownKU_append (xs ys : List Obs) : ownKU cfg (xs ++ ys) = ownKU cfg xs + ownKU cfg ys := by
  simp [ownKU, Tls.historyKeyUpdates, obsEvents_append, List.filter_append]

/-- An own KeyUpdate is counted. -/
theorem ownKU_committed (c : State) {m : Body} (ku : ∃ req, m = .keyUpdate req) :
    0 < ownKU cfg (committedObs w cfg c cfg.side m) := by
  obtain ⟨req, rfl⟩ := ku
  simp only [ownKU, committedObs, obsEvents, List.filterMap_cons, Tls.historyKeyUpdates,
    List.filter_cons, messageEvent, fromServerOf]
  cases h : cfg.side <;> simp [Tls.Body.msgType]

/-! ## States with the same write keys -/

local macro "wl" : term => `(⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem WriteLike.bumpWrite (c : State) (kind : UInt8) : WriteLike c (bumpWrite cfg c kind) := by
  unfold TlsEngine.bumpWrite
  split
  · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases h : c.earlyWrite <;> simp [keyOf_bump]
  · exact ⟨rfl, rfl, rfl, keyOf_bump _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SendRecord.writeLike {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (sent : SendRecord w k cfg c kind bytes d wire) : WriteLike c d := by
  rcases sent.frame with rfl | rfl
  · exact WriteLike.refl _
  · exact WriteLike.bumpWrite _ _

theorem SendChunks.writeLike {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) : WriteLike c d := by
  induction sent with
  | done => exact WriteLike.refl _
  | more _ _ _ _ _ _ _ _ record _ ih => exact record.writeLike.trans ih

theorem WriteLike.bumpRead (c : State) : WriteLike c (TlsEngine.bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact wl

theorem WriteLike.emit {d d' : State} {effects emitted : List Effect}
    (emit : Emit d effects d' emitted) : WriteLike d d' := by
  cases emit
  · exact WriteLike.refl _
  · exact wl

/-! ## A flight -/

/-- `sentFlight` keeps the flight's write key or the counters of the key
the flight started with, and the epoch is the flight's either way. -/
theorem sentFlight_write {c planned sent : State} (like : WriteLike c sent) :
    (keyOf (sentFlight c planned sent).write = keyOf c.write ∨
      (sentFlight c planned sent).write = planned.write) ∧
    (sentFlight c planned sent).write.epoch = planned.write.epoch := by
  unfold sentFlight
  split
  · rename_i h
    exact ⟨Or.inl like.2.2.2.1, by rw [keyOf_epoch like.2.2.2.1, h]⟩
  · exact ⟨Or.inr rfl, rfl⟩

theorem sentFlight_earlyWrite_isSome {c planned sent : State}
    (some_ : (sentFlight c planned sent).earlyWrite.isSome) : planned.earlyWrite.isSome := by
  revert some_
  unfold sentFlight
  dsimp only
  split
  · rename_i h
    exact fun _ => h
  · simp

/-- A flight moves the write side as its messages do: `sentFlight` puts no
other key under an old name (RFC 8446 sections 5.1 and 5.3). -/
theorem WriteMove.sentFlight {c planned sent : State} {ku : Prop}
    (mv : WriteMove cfg c planned ku) (like : WriteLike c sent) (running : c.failed = false) :
    WriteMove cfg c (sentFlight c planned sent) ku := by
  have wr := sentFlight_write (planned := planned) like
  refine ⟨mv.failed, fun settled => ?_, fun sh past => ?_, fun sh => ?_, fun _ hd => ?_⟩
  · obtain ⟨s1, su, eh, r⟩ := mv.early settled
    refine ⟨s1, su, eh, ?_⟩
    show (if planned.earlyWrite.isSome then
        (if c.earlyWrite.isSome then sent.earlyWrite else planned.earlyWrite) else none).map keyOf =
        c.earlyWrite.map keyOf ∨
      (if planned.earlyWrite.isSome then
        (if c.earlyWrite.isSome then sent.earlyWrite else planned.earlyWrite) else none) = none
    split
    · split
      · exact Or.inl like.2.2.2.2.1
      · exact r
    · exact Or.inr rfl
  · obtain ⟨p1, su, ha, r⟩ := mv.main sh past
    refine ⟨p1, su, ha, ?_⟩
    rcases wr.1 with e | e
    · exact Or.inl e
    · rw [e]
      exact r
  · have sp := mv.shape sh
    obtain ⟨c1, _, _, _, _, _, _⟩ := sh
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := sp
    refine ⟨fun t mem => ?_, by rw [wr.2]; exact p2,
      fun some_ => p3 (sentFlight_earlyWrite_isSome some_), p4, p5,
      fun app => p6 (by rw [← wr.2]; exact app),
      fun h => p7 (by rw [← wr.2]; exact h)⟩
    have mem' : (if planned.earlyWrite.isSome then
        (if c.earlyWrite.isSome then sent.earlyWrite else planned.earlyWrite) else none) = some t :=
      Option.mem_def.mp mem
    split at mem'
    · split at mem'
      · have : c.earlyWrite.map keyOf = some (keyOf t) := by
          rw [← like.2.2.2.2.1, mem']; rfl
        obtain ⟨t0, h0, k0⟩ := map_keyOf_some this
        rw [← keyOf_epoch k0]
        exact c1 t0 h0
      · exact p1 t mem'
    · cases mem'
  · have : planned.failed = true := hd
    rw [mv.failed, running] at this
    cases this

/-! ## Every step -/

theorem AbortL.writeOut {c d : State} {a : UInt8} {effects : List Effect} {obs : List Obs}
    (h : AbortL w k cfg c a d effects obs) (ku : Prop) : WriteOut cfg c d ku :=
  Or.inl ⟨c, h.erased⟩

/-- A message from the peer never changes this endpoint's keys by an own
KeyUpdate. -/
theorem commitW_move_peer {c : State} {m : Body} {p : Phase}
    (order : nextPhase w c cfg.side.peer m = some p) (running : c.failed = false) :
    WriteMove cfg c (commitMessage w k cfg c cfg.side.peer m p) False :=
  (commitW_move order running).mono fun h => side_ne_peer cfg h.2.symm

theorem ConsumeL.writeOut {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    {work : Nat} (h : ConsumeL w k cfg c bytes d effects obs work) :
    c.failed = false → WriteOut cfg c d False := by
  induction h with
  | empty c => exact fun _ => by refine Or.inr (WriteLike.move ?_ _); exact wl
  | «prefix» c _ _ _ => exact fun _ => by refine Or.inr (WriteLike.move ?_ _); exact wl
  | message c d e _ _ _ m _ _ obs _ _ _ received _ ih =>
    intro running
    obtain ⟨p, order, rfl⟩ := received.commit
    have mv := commitW_move_peer (k := k) (cfg := cfg) order running
    exact ((mv.out (ih (by rw [mv.failed]; exact running))).mono fun h => h.elim id id)
  | malformed _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.writeOut _
  | unknown _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.writeOut _
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.writeOut _
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.writeOut _
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.writeOut _

theorem DeliverL.writeOut {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (h : DeliverL w k cfg c kind bytes d effects obs) (running : c.failed = false) :
    WriteOut cfg c d False := by
  cases h
  case handshake => exact ConsumeL.writeOut ‹_› running
  case fatal => exact Or.inl ⟨c, rfl⟩
  case rejected => exact AbortL.writeOut ‹_› _
  case canceledRejected => exact AbortL.writeOut ‹_› _
  case canceledData => exact Or.inr ((WriteLike.refl c).move _)
  all_goals (refine Or.inr (WriteLike.move ?_ _); exact wl)

theorem ReceiveRecordL.writeOut {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (h : ReceiveRecordL w k cfg c r d effects obs) (running : c.failed = false) :
    WriteOut cfg c d False := by
  cases h
  case ccs => exact Or.inr ((WriteLike.refl c).move _)
  case plain => exact DeliverL.writeOut ‹_› running
  case encrypted =>
    have like : WriteLike c (TlsEngine.bumpRead cfg { c with earlySkipEnded := true }) :=
      WriteLike.trans (show WriteLike c { c with earlySkipEnded := true } from wl)
        (WriteLike.bumpRead _)
    exact ((like.move False).out (DeliverL.writeOut ‹_› (by rw [like.1]; exact running))).mono
      fun h => h.elim id id
  case skip => (refine Or.inr (WriteLike.move ?_ _); exact wl)
  all_goals exact AbortL.writeOut ‹_› _

theorem LocalFlightL.writeMove {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (h : LocalFlightL w k cfg c messages d effects obs) :
    c.failed = false → WriteMove cfg c d (0 < ownKU cfg obs) := by
  induction h with
  | last c m phase order =>
    exact fun running => (commitW_move order running).mono fun h => ownKU_committed c h.1
  | more c d m rest phase _ obs _ order _ _ _ _ ih =>
    intro running
    have mv := commitW_move (k := k) (cfg := cfg) order running
    refine (mv.trans (ih (by rw [mv.failed]; exact running))).mono fun h => ?_
    rw [ownKU_append]
    rcases h with h | h
    · have := ownKU_committed (w := w) (cfg := cfg) c h.1
      omega
    · omega

/-- Every engine step erases the state or moves the write side, and an own
KeyUpdate shows in its log. -/
theorem StepL.writeOut {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c input d effects obs) : WriteOut cfg c d (0 < ownKU cfg obs) := by
  cases h
  case receive => exact (ReceiveRecordL.writeOut ‹_› ‹_›).mono False.elim
  case send =>
    have same := SendChunks.same ‹SendChunks _ _ _ _ _ _ _›
    have like := SendChunks.writeLike ‹SendChunks _ _ _ _ _ _ _›
    have mv := commitW_move (k := k) (cfg := cfg)
      ((nextPhase_same same _ _).trans ‹nextPhase _ _ _ _ = some _›)
      (by rw [like.1]; exact ‹c.failed = false›)
    have all := (like.move False).trans (mv.trans ((WriteLike.emit ‹Emit _ _ _ _›).move False))
    exact Or.inr (all.mono fun h => by
      rcases h with h | h | h
      · exact h.elim
      · exact ownKU_committed c h.1
      · exact h.elim)
  case sendFlight =>
    have mv := (LocalFlightL.writeMove ‹LocalFlightL _ _ _ _ _ _ _ _› ‹c.failed = false›).sentFlight
      (SendChunks.writeLike ‹SendChunks _ _ _ _ _ _ _›) ‹c.failed = false›
    have all := mv.trans ((WriteLike.emit ‹Emit _ _ _ _›).move False)
    exact Or.inr (all.mono fun h => h.elim id False.elim)
  case application => exact Or.inr ((SendRecord.writeLike ‹SendRecord _ _ _ _ _ _ _ _›).move _)
  case earlyApplication =>
    refine Or.inr (WriteLike.move (WriteLike.trans
      (SendRecord.writeLike ‹SendRecord _ _ _ _ _ _ _ _›) ?_) _)
    exact wl
  case close =>
    refine Or.inr (WriteLike.move (WriteLike.trans
      (SendRecord.writeLike ‹SendRecord _ _ _ _ _ _ _ _›) ?_) _)
    exact wl
  case cancelClose =>
    refine Or.inr (WriteLike.move (WriteLike.trans
      (SendRecord.writeLike ‹SendRecord _ _ _ _ _ _ _ _›) ?_) _)
    exact wl
  case cancel =>
    refine Or.inr (WriteLike.move (WriteLike.trans
      (SendRecord.writeLike ‹SendRecord _ _ _ _ _ _ _ _›) ?_) _)
    exact wl
  case truncatedEnd => exact Or.inl ⟨c, rfl⟩
  case transportFailure => exact Or.inl ⟨c, rfl⟩
  case ignored => exact Or.inr ((WriteLike.refl c).move _)
  case ccs => exact Or.inr ((WriteLike.refl c).move _)
  case cleanEnd => exact Or.inr ((WriteLike.refl c).move _)
  case exporter => exact Or.inr ((WriteLike.refl c).move _)
  case earlyExporter => exact Or.inr ((WriteLike.refl c).move _)
  case share => (refine Or.inr (WriteLike.move ?_ _); exact wl)
  case tick => (refine Or.inr (WriteLike.move ?_ _); exact wl)
  case flush => (refine Or.inr (WriteLike.move ?_ _); exact wl)
  all_goals exact AbortL.writeOut ‹_› _

/-! ## The key of each name -/

/-- The write key a state holds for each protocol name, given its own
KeyUpdate count `u`: the early write key, the handshake key, or generation
`u` of the application key (RFC 8446 sections 4.6.3 and 7.1). -/
def nameKeyW (c : State) (u : Nat) : Tls.TrafficKey → Option Traffic
  | .plaintext => none
  | .early => c.earlyWrite
  | .handshake => if c.write.epoch = .handshake then some c.write else none
  | .application v => if IsApp c.write.epoch ∧ u = v then some c.write else none

/-- No later state holds the name again: the state failed, or the name's
installer cannot run any more, or the count passed it. -/
def NameGoneW (c : State) (u : Nat) : Tls.TrafficKey → Prop
  | .plaintext => True
  | .early => c.failed = true ∨ (c.earlyWrite = none ∧ Settled c)
  | .handshake => c.failed = true ∨ (c.write.epoch ≠ .handshake ∧ PastHello c)
  | .application v => c.failed = true ∨ v < u

def WriteInv (cfg : Config) (c : State) : Prop := WriteShape cfg c ∧ WriteEmpty c

theorem held_eqW {c : State} (shape : WriteShape cfg c) (u : Nat) (t : Tls.TrafficKey) :
    heldTraffic (writeKeys c) u t = nameKeyW c u t := by
  obtain ⟨e1, e2, -⟩ := shape
  unfold heldTraffic writeKeys
  cases h : c.earlyWrite with
  | none =>
    cases hr : c.write.epoch <;> cases t <;>
      simp_all [trafficName, nameKeyW, IsApp]
  | some e =>
    have he : e.epoch = .early := e1 e (by simp [h])
    cases hr : c.write.epoch <;> cases t <;>
      simp_all [trafficName, nameKeyW, IsApp]

theorem nameKeyW_erase (c : State) (u : Nat) (t : Tls.TrafficKey) :
    nameKeyW (erase c) u t = none := by
  cases t <;> simp [nameKeyW, TlsEngine.erase, IsApp]

theorem WriteInv.gone {c : State} {u : Nat} {t : Tls.TrafficKey} (inv : WriteInv cfg c)
    (gone : NameGoneW c u t) : nameKeyW c u t = none := by
  cases t with
  | plaintext => rfl
  | early =>
    rcases gone with f | ⟨n, _⟩
    · exact (inv.2 f).2
    · exact n
  | handshake =>
    simp only [nameKeyW]
    rcases gone with f | ⟨n, _⟩
    · simp [(inv.2 f).1]
    · simp [n]
  | application v =>
    simp only [nameKeyW]
    rcases gone with f | lt
    · simp [(inv.2 f).1, IsApp]
    · simp; omega

theorem WriteOut.inv {c d : State} {ku : Prop} (out : WriteOut cfg c d ku) (inv : WriteInv cfg c) :
    WriteInv cfg d := by
  rcases out with ⟨c0, rfl⟩ | mv
  · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
    simp [WriteShape, TlsEngine.erase, IsApp]
  · exact ⟨mv.shape inv.1, mv.empty inv.2⟩

/-- One step, for one name: a key held before and after is the same key;
a key held before and not after is gone; a gone name stays gone. -/
theorem WriteOut.key {c d : State} {δ : Nat} (out : WriteOut cfg c d (0 < δ)) (inv : WriteInv cfg c)
    (u : Nat) (t : Tls.TrafficKey) :
    (∀ tr tr', nameKeyW c u t = some tr → nameKeyW d (u + δ) t = some tr' → SameKey c tr d tr') ∧
    (∀ tr, nameKeyW c u t = some tr → nameKeyW d (u + δ) t = none → NameGoneW d (u + δ) t) ∧
    (NameGoneW c u t → NameGoneW d (u + δ) t) := by
  rcases out with ⟨c0, rfl⟩ | mv
  · refine ⟨fun _ _ _ h => by simp [nameKeyW_erase] at h, fun _ _ _ => ?_, fun _ => ?_⟩ <;>
      cases t <;> simp [NameGoneW, TlsEngine.erase]
  have failed := mv.failed
  have notPlain : ∀ e : Epoch, e = .handshake ∨ IsApp e → e ≠ .plaintext := by
    rintro e (rfl | ⟨tag, rfl⟩) <;> simp
  cases t with
  | plaintext => exact ⟨fun _ _ h => by simp [nameKeyW] at h, fun _ h => by simp [nameKeyW] at h,
      fun _ => trivial⟩
  | early =>
    simp only [nameKeyW, NameGoneW]
    have settledOf : c.earlyWrite.isSome → Settled c := fun some_ => by
      obtain ⟨ns, nr⟩ := inv.1.2.2.1 some_
      exact ⟨ns, fun h => absurd h nr⟩
    refine ⟨fun tr tr' h1 h2 => ?_, fun tr h1 h2 => ?_, fun gone => ?_⟩
    · obtain ⟨_, es, eh, r⟩ := mv.early (settledOf (by simp [h1]))
      have he : tr.epoch = .early := inv.1.1 tr (by simp [h1])
      rw [h1, h2] at r
      have k : keyOf tr = keyOf tr' := by
        rcases r with r | r
        · simp at r; exact r.symm
        · cases r
      have he' : tr'.epoch = .early := by rw [← keyOf_epoch k]; exact he
      exact ⟨k, by simp [trafficSuite, he, he', es], by simp [trafficHash, he, he', eh]⟩
    · exact Or.inr ⟨h2, (mv.early (settledOf (by simp [h1]))).1⟩
    · rcases gone with f | ⟨n, s⟩
      · exact Or.inl (failed.trans f)
      · obtain ⟨sd, _, _, r⟩ := mv.early s
        refine Or.inr ⟨?_, sd⟩
        rcases r with r | r
        · rw [n] at r; simpa using r
        · exact r
  | handshake =>
    simp only [nameKeyW, NameGoneW]
    refine ⟨fun tr tr' h1 h2 => ?_, fun tr h1 h2 => ?_, fun gone => ?_⟩
    · split at h1 <;> split at h2 <;> simp at h1 h2
      rename_i hc hd
      subst h1 h2
      have past := inv.1.2.2.2.2.2.2 (notPlain _ (Or.inl hc))
      obtain ⟨_, su, ha, r⟩ := mv.main inv.1 past
      have k : keyOf c.write = keyOf d.write := by
        rcases r with r | ⟨_, ⟨tag, app⟩⟩ | ⟨_, ⟨tag, app⟩⟩
        · exact r.symm
        · rw [hd] at app; cases app
        · rw [hd] at app; cases app
      exact ⟨k, by rw [trafficSuite_of (by rw [hc]; simp), trafficSuite_of (by rw [hd]; simp), su],
        by rw [trafficHash_of (by rw [hc]; simp), trafficHash_of (by rw [hd]; simp), ha]⟩
    · split at h1 <;> simp at h1
      rename_i hc
      have past := inv.1.2.2.2.2.2.2 (notPlain _ (Or.inl hc))
      split at h2
      · cases h2
      · rename_i hd
        exact Or.inr ⟨hd, (mv.main inv.1 past).1⟩
    · rcases gone with f | ⟨n, past⟩
      · exact Or.inl (failed.trans f)
      · obtain ⟨pd, _, _, r⟩ := mv.main inv.1 past
        refine Or.inr ⟨?_, pd⟩
        rcases r with r | ⟨_, ⟨tag, app⟩⟩ | ⟨_, ⟨tag, app⟩⟩
        · rw [keyOf_epoch r]; exact n
        · rw [app]; simp
        · rw [app]; simp
  | application v =>
    simp only [nameKeyW, NameGoneW]
    refine ⟨fun tr tr' h1 h2 => ?_, fun tr h1 h2 => ?_, fun gone => ?_⟩
    · split at h1 <;> split at h2 <;> simp at h1 h2
      rename_i hc hd
      subst h1 h2
      have zero : δ = 0 := by omega
      have past := inv.1.2.2.2.2.2.2 (notPlain _ (Or.inr hc.1))
      obtain ⟨_, su, ha, r⟩ := mv.main inv.1 past
      have k : keyOf c.write = keyOf d.write := by
        rcases r with r | ⟨n, _⟩ | ⟨pos, _⟩
        · exact r.symm
        · exact absurd hc.1 n
        · omega
      obtain ⟨tc, ec⟩ := hc.1
      obtain ⟨td, ed⟩ := hd.1
      exact ⟨k, by rw [trafficSuite_of (by rw [ec]; simp), trafficSuite_of (by rw [ed]; simp), su],
        by rw [trafficHash_of (by rw [ec]; simp), trafficHash_of (by rw [ed]; simp), ha]⟩
    · split at h1 <;> simp at h1
      rename_i hc
      by_cases zero : δ = 0
      · exfalso
        have past := inv.1.2.2.2.2.2.2 (notPlain _ (Or.inr hc.1))
        obtain ⟨_, _, _, r⟩ := mv.main inv.1 past
        have app : IsApp d.write.epoch := by
          rcases r with r | ⟨_, app⟩ | ⟨_, app⟩
          · obtain ⟨tag, e⟩ := hc.1
            exact ⟨tag, by rw [keyOf_epoch r, e]⟩
          · exact app
          · exact app
        split at h2
        · cases h2
        · rename_i hd
          exact hd ⟨app, by omega⟩
      · exact Or.inr (by omega)
    · rcases gone with f | lt
      · exact Or.inl (failed.trans f)
      · exact Or.inr (by omega)

/-! ## Over a run -/

section Run

theorem LabeledRun.writeInv (r : LabeledRun w k cfg) : ∀ n, WriteInv cfg (r.states n)
  | 0 => by
    rw [r.initial]
    exact ⟨by simp [WriteShape, IsApp], fun h => by cases h⟩
  | n + 1 => (r.labeled n).writeOut.inv (r.writeInv n)

theorem LabeledRun.ownUpdates_succ (r : LabeledRun w k cfg) (n : Nat) :
    r.ownUpdates (n + 1) = r.ownUpdates n + ownKU cfg (r.labels n) := by
  unfold LabeledRun.ownUpdates ownKU
  rw [r.trace_succ, hist_pushAll]
  simp [Tls.historyKeyUpdates, List.filter_append]

theorem LabeledRun.writeAt_eq (r : LabeledRun w k cfg) (m : Nat) (t : Tls.TrafficKey) :
    r.writeAt m t = nameKeyW (r.states m) (r.ownUpdates m) t :=
  held_eqW (r.writeInv m).1 _ t

/-- RFC 8446 sections 4.6.3, 5.3 and 7.3: two states of a run that write
with a key of the same name hold the same secret, suite and hash for it. -/
theorem LabeledRun.writeAt_stable (r : LabeledRun w k cfg) {m1 m2 : Nat} {t : Tls.TrafficKey}
    {tr1 tr2 : Traffic} (le : m1 ≤ m2) (h1 : r.writeAt m1 t = some tr1)
    (h2 : r.writeAt m2 t = some tr2) : SameKey (r.states m1) tr1 (r.states m2) tr2 := by
  have claim : ∀ j, m1 ≤ j →
      (∃ tr, nameKeyW (r.states j) (r.ownUpdates j) t = some tr ∧
        SameKey (r.states m1) tr1 (r.states j) tr) ∨
      NameGoneW (r.states j) (r.ownUpdates j) t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact Or.inl ⟨tr1, by rw [← r.writeAt_eq]; exact h1, SameKey.refl _ _⟩
    | succ j _ ih =>
      have step := (r.labeled j).writeOut.key (r.writeInv j) (r.ownUpdates j) t
      rw [r.ownUpdates_succ]
      rcases ih with ⟨tr, hk, same⟩ | gone
      · cases hk' : nameKeyW (r.states (j + 1)) (r.ownUpdates j + ownKU cfg (r.labels j)) t with
        | none => exact Or.inr (step.2.1 tr hk hk')
        | some tr' => exact Or.inl ⟨tr', rfl, same.trans (step.1 tr tr' hk hk')⟩
      · exact Or.inr (step.2.2 gone)
  rcases claim m2 le with ⟨tr, hk, same⟩ | gone
  · rw [← r.writeAt_eq, h2] at hk
    cases hk
    exact same
  · have none_ := (r.writeInv m2).gone gone
    rw [← r.writeAt_eq, h2] at none_
    cases none_

/-- The run's AEAD and write_iv for an own key name, defined at the first
state holding it, are the engine's at every state that holds it
(`SendRecord.encrypted` seals under `recordTraffic`). -/
theorem LabeledRun.recordSeal_at (r : LabeledRun w k cfg) {n m : Nat} {t : Tls.TrafficKey}
    {tr : Traffic} (le : m ≤ n) (at_ : r.writeAt m t = some tr) (info : SuiteInfo)
    (suite : k.suite (trafficSuite (r.states m) tr) = some info) :
    r.recordSeal n t = k.aeadSeal (trafficSuite (r.states m) tr) (keyBytes w k (r.states m) tr info) ∧
      r.recordIv n t = trafficIv w k (r.states m) tr info := by
  obtain ⟨p, held⟩ := Option.isSome_iff_exists.mp (r.writeHolder_isSome (t := t) le (by simp [at_]))
  obtain ⟨m0, _, p1, at0, before⟩ := r.writeHolder_spec held
  have m0le : m0 ≤ m := by
    by_contra lt
    have := before m (by omega)
    rw [at_] at this
    cases this
  have same := r.writeAt_stable m0le at0 at_
  obtain ⟨c0, tr0⟩ := p
  simp only at p1
  subst p1
  have bytes : keyBytes w k (r.states m0) tr0 info = keyBytes w k (r.states m) tr info := by
    have h := same.2.2
    simp only [keyBytes, trafficHash] at h ⊢
    rw [h, keyOf_secret same.1]
  have iv : trafficIv w k (r.states m0) tr0 info = trafficIv w k (r.states m) tr info := by
    simp only [trafficIv]
    rw [same.2.2, keyOf_secret same.1]
  obtain ⟨sealed, ivh⟩ := r.recordSeal_holder held info (by rw [same.2.1]; exact suite)
  rw [sealed, ivh, same.2.1, bytes, iv]
  exact ⟨rfl, rfl⟩

end Run

/-! ## A witness: the accepted client run

`HandshakeExample.acceptedRun` installs the client's handshake write key at
step 3 (the server's ServerHello) and seals its own Finished under it at
step 7; that Finished replaces it with the application key. Under every
labeling, the run's handshake write key is the one the state before step 3
holds, and the run's AEAD and write_iv for it are the engine's at step 7,
the state that seals the Finished. -/

section Witness

open HandshakeExample

theorem accepted_writeAt_handshake (r : LabeledRun codec crypto config)
    (h : r.toRun = acceptedRun) (m : Nat) :
    r.writeAt m .handshake = if 3 ≤ m ∧ m ≤ 7 then some (r.states m).write else none := by
  have states : r.states = HandshakeExample.states := congrArg Run.states h
  unfold LabeledRun.writeAt heldTraffic
  rw [states]
  match m with
  | 0 | 1 | 2 => simp [writeKeys, trafficName, HandshakeExample.states, start, shared, afterHello]
  | 3 | 4 | 5 | 6 | 7 => simp [writeKeys, trafficName, HandshakeExample.states, start, shared,
      afterHello, afterServerHello, afterExtensions, afterCertificate, afterVerify, afterFinished]
  | m + 8 => simp [writeKeys, trafficName, HandshakeExample.states, start, shared, afterHello,
      afterServerHello, afterExtensions, afterCertificate, afterVerify, afterFinished, connected]

/-- On the accepted run the handshake write key is defined at step 3, and
the run's AEAD and write_iv for it are the engine's at step 7, where the
client seals its Finished (`acceptedRun`'s step 7 effect). -/
theorem accepted_recordSeal (r : LabeledRun codec crypto config) (h : r.toRun = acceptedRun)
    {n : Nat} (le : 7 ≤ n) :
    r.writeHolder n .handshake = some (afterServerHello, afterServerHello.write) ∧
    r.recordSeal n .handshake =
      crypto.aeadSeal (r.states 7).suite (keyBytes codec crypto (r.states 7) (r.states 7).write info) ∧
    r.recordIv n .handshake = trafficIv codec crypto (r.states 7) (r.states 7).write info := by
  have states : r.states = HandshakeExample.states := congrArg Run.states h
  have at3 := accepted_writeAt_handshake r h 3
  simp only [show (3 ≤ 3 ∧ 3 ≤ 7) from ⟨le_refl _, by omega⟩] at at3
  have before : ∀ j, j < 3 → r.writeAt j .handshake = none := by
    intro j lt
    rw [accepted_writeAt_handshake r h j]
    simp; omega
  have first : r.writeHolder n .handshake = some (r.states 3, (r.states 3).write) := by
    have hyp : ∃ m, m ≤ n ∧ (r.writeAt m .handshake).isSome := ⟨3, by omega, by simp [at3]⟩
    have eq3 : Nat.find hyp = 3 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨by omega, by simp [at3]⟩, fun j lt => ?_⟩
      simp [before j lt]
    unfold LabeledRun.writeHolder LabeledRun.writeStep
    rw [dite_eq_left_of_eq_true (eq_true hyp), eq3]
    simp [at3]
  have at7 := accepted_writeAt_handshake r h 7
  simp only [show (3 ≤ 7 ∧ 7 ≤ 7) from ⟨by omega, le_refl _⟩] at at7
  have suite7 : crypto.suite (trafficSuite (r.states 7) (r.states 7).write) = some info := by
    rw [states]
    rfl
  obtain ⟨sealed, iv⟩ := r.recordSeal_at le at7 info suite7
  refine ⟨by rw [first, states]; rfl, ?_, iv⟩
  rw [sealed]
  rw [states]
  simp [trafficSuite, HandshakeExample.states, afterFinished, afterVerify, afterCertificate,
    afterExtensions, afterServerHello]

end Witness

#print axioms accepted_recordSeal
#print axioms StepL.writeOut
#print axioms WriteMove.sentFlight
#print axioms LabeledRun.writeAt_stable
#print axioms LabeledRun.recordSeal_at

end

end TlsEngine
