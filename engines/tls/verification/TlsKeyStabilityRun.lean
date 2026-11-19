import TlsKeyStability

/-! # Key stability over every step and every run

`StepL.readOut` lifts the commit-level facts of TlsKeyStability.lean to
every engine step: a step erases the state, or moves the read side as
`ReadMove` says, with a peer KeyUpdate counted in its log. Over a run this
gives `LabeledRun.readAt_stable`: two states that read with a key of the
same protocol name hold the same secret, suite and hash for it (RFC 8446
sections 4.6.3, 5.3 and 7.3). `LabeledRun.readCrypto_at` then says the
run's read crypto is the engine's own open at every state that holds the
key, not only at the first one. -/

namespace TlsEngine

noncomputable section

open Classical

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- KeyUpdates from the peer among a step's observations. -/
def peerKU (cfg : Config) (obs : List Obs) : Nat :=
  Tls.historyKeyUpdates (!fromServerOf cfg) (obsEvents obs)

theorem peerKU_append (xs ys : List Obs) : peerKU cfg (xs ++ ys) = peerKU cfg xs + peerKU cfg ys := by
  simp [peerKU, Tls.historyKeyUpdates, obsEvents_append, List.filter_append]

theorem side_ne_peer (cfg : Config) : cfg.side ≠ cfg.side.peer := by
  cases cfg.side <;> simp [Side.peer]

/-- A KeyUpdate from the peer is counted. -/
theorem peerKU_committed (c : State) {s : Side} {m : Body}
    (ku : (∃ req, m = .keyUpdate req) ∧ s = cfg.side.peer) :
    0 < peerKU cfg (committedObs w cfg c s m) := by
  obtain ⟨⟨req, rfl⟩, rfl⟩ := ku
  simp only [peerKU, committedObs, obsEvents, List.filterMap_cons, Tls.historyKeyUpdates,
    List.filter_cons, messageEvent, fromServerOf]
  cases h : cfg.side <;> simp [Side.peer, Tls.Body.msgType]

/-! ## States with the same read side -/

theorem ReadLike.ofSame {c d : State} (same : SameButWrite c d) : ReadLike c d := by
  rw [same]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem keyOf_bump (t : Traffic) : keyOf (bump t) = keyOf t := by
  unfold bump
  split <;> rfl

theorem ReadLike.bumpRead (c : State) : ReadLike c (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split
  · refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases h : c.earlyRead <;> simp [keyOf_bump]
  · exact ⟨rfl, rfl, rfl, keyOf_bump _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ReadLike.emit {d d' : State} {effects emitted : List Effect}
    (emit : Emit d effects d' emitted) : ReadLike d d' := by
  cases emit
  · exact ReadLike.refl _
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ReadMove` for one committed message. -/
theorem commit_move {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (running : c.failed = false) :
    ReadMove cfg c (commitMessage w k cfg c s m p) ((∃ req, m = .keyUpdate req) ∧ s = cfg.side.peer) where
  failed := commit_failed w k cfg c s m p
  early := commit_early order
  main := fun shape past => commit_main order past shape
  shape := commit_shape order
  empty := fun _ hd => by
    rw [commit_failed, running] at hd
    cases hd

/-! ## Every step -/

theorem AbortL.readOut {c d : State} {a : UInt8} {effects : List Effect} {obs : List Obs}
    (h : AbortL w k cfg c a d effects obs) (ku : Prop) : ReadOut cfg c d ku :=
  Or.inl ⟨c, h.erased⟩

local macro "rl" : term => `(⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem sentFlight_like (c planned sent : State) : ReadLike planned (sentFlight c planned sent) :=
  ReadLike.ofSame rfl

theorem ReceiveHandshake.commit {c d : State} {m : Body} {rest : Bytes} {effects : List Effect}
    (h : ReceiveHandshake w k cfg c m rest d effects) :
    ∃ p, nextPhase w c cfg.side.peer m = some p ∧ d = commitMessage w k cfg c cfg.side.peer m p := by
  cases h
  exact ⟨_, ‹_›, rfl⟩

theorem ConsumeL.readOut {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    {work : Nat} (h : ConsumeL w k cfg c bytes d effects obs work) :
    c.failed = false → ReadOut cfg c d (0 < peerKU cfg obs) := by
  induction h with
  | empty c => exact fun _ => by refine Or.inr (ReadLike.move ?_ _); exact rl
  | «prefix» c _ _ _ => exact fun _ => by refine Or.inr (ReadLike.move ?_ _); exact rl
  | message c d e _ _ _ m _ _ obs _ _ _ received _ ih =>
    intro running
    obtain ⟨p, order, rfl⟩ := received.commit
    have mv := commit_move (k := k) (cfg := cfg) order running
    have next := ih (by rw [mv.failed]; exact running)
    refine (mv.out next).mono fun h => ?_
    rw [peerKU_append]
    rcases h with h | h
    · have := peerKU_committed (w := w) c h
      omega
    · omega
  | malformed _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.readOut _
  | unknown _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.readOut _
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.readOut _
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.readOut _
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ => abort.readOut _

theorem DeliverL.readOut {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (h : DeliverL w k cfg c kind bytes d effects obs) (running : c.failed = false) :
    ReadOut cfg c d (0 < peerKU cfg obs) := by
  cases h
  case handshake => exact ConsumeL.readOut ‹_› running
  case fatal => exact Or.inl ⟨c, rfl⟩
  case rejected => exact AbortL.readOut ‹_› _
  case canceledRejected => exact AbortL.readOut ‹_› _
  case canceledData => exact Or.inr ((ReadLike.refl c).move _)
  all_goals (refine Or.inr (ReadLike.move ?_ _); exact rl)

theorem ReceiveRecordL.readOut {c d : State} {r : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} (h : ReceiveRecordL w k cfg c r d effects obs) (running : c.failed = false) :
    ReadOut cfg c d (0 < peerKU cfg obs) := by
  cases h
  case ccs => exact Or.inr ((ReadLike.refl c).move _)
  case plain => exact DeliverL.readOut ‹_› running
  case encrypted =>
    have like : ReadLike c (TlsEngine.bumpRead cfg { c with earlySkipEnded := true }) :=
      ReadLike.trans (c := TlsEngine.bumpRead cfg { c with earlySkipEnded := true })
        (show ReadLike c { c with earlySkipEnded := true } from rl) (ReadLike.bumpRead _)
    exact ((like.move False).out (DeliverL.readOut ‹_› (by rw [like.1]; exact running))).mono
      fun h => h.resolve_left id
  case skip => (refine Or.inr (ReadLike.move ?_ _); exact rl)
  all_goals exact AbortL.readOut ‹_› _

theorem LocalFlightL.readMove {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (h : LocalFlightL w k cfg c messages d effects obs) :
    c.failed = false → ReadMove cfg c d False := by
  induction h with
  | last c m phase order =>
    exact fun running => (commit_move order running).mono fun h => side_ne_peer cfg h.2
  | more c d m rest phase _ _ _ order _ _ _ _ ih =>
    intro running
    have mv := (commit_move (k := k) (cfg := cfg) order running).mono fun h => side_ne_peer cfg h.2
    exact (mv.trans (ih (by rw [mv.failed]; exact running))).mono fun h => h.elim id id

/-- Every engine step erases the state or moves the read side, and a
KeyUpdate from the peer shows in its log. -/
theorem StepL.readOut {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c input d effects obs) : ReadOut cfg c d (0 < peerKU cfg obs) := by
  cases h
  case receive => exact ReceiveRecordL.readOut ‹_› ‹_›
  case send =>
    have same := SendChunks.same ‹SendChunks _ _ _ _ _ _ _›
    have mv := commit_move (k := k) (cfg := cfg)
      ((nextPhase_same same _ _).trans ‹nextPhase _ _ _ _ = some _›)
      (by rw [(ReadLike.ofSame same).1]; exact ‹c.failed = false›)
    have all := ((ReadLike.ofSame same).move False).trans
      (mv.trans ((ReadLike.emit ‹Emit _ _ _ _›).move False))
    exact Or.inr (all.mono fun h => by
      rcases h with h | h | h
      · exact h.elim
      · exact absurd h.2 (side_ne_peer cfg)
      · exact h.elim)
  case sendFlight =>
    have all := ReadMove.trans (LocalFlightL.readMove ‹LocalFlightL _ _ _ _ _ _ _ _› ‹c.failed = false›)
      ((ReadLike.trans (sentFlight_like _ _ _) (ReadLike.emit ‹Emit _ _ _ _›)).move False)
    exact Or.inr (all.mono fun h => by
      rcases h with h | h <;> exact h.elim)
  case application => exact Or.inr ((ReadLike.ofSame (SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›)).move _)
  case earlyApplication =>
    refine Or.inr (ReadLike.move (ReadLike.trans
      (ReadLike.ofSame (SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›)) ?_) _)
    exact rl
  case close =>
    refine Or.inr (ReadLike.move (ReadLike.trans
      (ReadLike.ofSame (SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›)) ?_) _)
    exact rl
  case cancelClose =>
    refine Or.inr (ReadLike.move (ReadLike.trans
      (ReadLike.ofSame (SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›)) ?_) _)
    exact rl
  case cancel =>
    refine Or.inr (ReadLike.move (ReadLike.trans
      (ReadLike.ofSame (SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›)) ?_) _)
    exact rl
  case truncatedEnd => exact Or.inl ⟨c, rfl⟩
  case transportFailure => exact Or.inl ⟨c, rfl⟩
  case ignored => exact Or.inr ((ReadLike.refl c).move _)
  case ccs => exact Or.inr ((ReadLike.refl c).move _)
  case cleanEnd => exact Or.inr ((ReadLike.refl c).move _)
  case exporter => exact Or.inr ((ReadLike.refl c).move _)
  case earlyExporter => exact Or.inr ((ReadLike.refl c).move _)
  case share => (refine Or.inr (ReadLike.move ?_ _); exact rl)
  case tick => (refine Or.inr (ReadLike.move ?_ _); exact rl)
  case flush => (refine Or.inr (ReadLike.move ?_ _); exact rl)
  all_goals exact AbortL.readOut ‹_› _

/-! ## The key of each name -/

/-- The read key a state holds for each protocol name, given the peer's
KeyUpdate count `u`: the early read key, the handshake key, or generation
`u` of the application key (RFC 8446 sections 4.6.3 and 7.1). -/
def nameKey (c : State) (u : Nat) : Tls.TrafficKey → Option Traffic
  | .plaintext => none
  | .early => c.earlyRead
  | .handshake => if c.read.epoch = .handshake then some c.read else none
  | .application v => if IsApp c.read.epoch ∧ u = v then some c.read else none

/-- No later state holds the name again: the state failed, or the
name's installer cannot run any more, or the count passed it. -/
def NameGone (c : State) (u : Nat) : Tls.TrafficKey → Prop
  | .plaintext => True
  | .early => c.failed = true ∨ (c.earlyRead = none ∧ Settled c)
  | .handshake => c.failed = true ∨ (c.read.epoch ≠ .handshake ∧ PastHello c)
  | .application v => c.failed = true ∨ v < u

def ReadInv (cfg : Config) (c : State) : Prop := ReadShape cfg c ∧ FailedEmpty c

/-- RFC 8446 sections 5.3 and 7.3: the same key material, suite and hash. -/
def SameKey (c : State) (t : Traffic) (d : State) (t' : Traffic) : Prop :=
  keyOf t = keyOf t' ∧ trafficSuite c t = trafficSuite d t' ∧ trafficHash c t = trafficHash d t'

theorem SameKey.refl (c : State) (t : Traffic) : SameKey c t c t := ⟨rfl, rfl, rfl⟩

theorem SameKey.trans {a b c : State} {x y z : Traffic} (p : SameKey a x b y) (q : SameKey b y c z) :
    SameKey a x c z :=
  ⟨p.1.trans q.1, p.2.1.trans q.2.1, p.2.2.trans q.2.2⟩

theorem held_eq {c : State} (shape : ReadShape cfg c) (u : Nat) (t : Tls.TrafficKey) :
    heldTraffic (readKeys c) u t = nameKey c u t := by
  obtain ⟨e1, e2, -⟩ := shape
  unfold heldTraffic readKeys
  cases h : c.earlyRead with
  | none =>
    cases hr : c.read.epoch <;> cases t <;>
      simp_all [trafficName, nameKey, IsApp]
  | some e =>
    have he : e.epoch = .early := e1 e (by simp [h])
    cases hr : c.read.epoch <;> cases t <;>
      simp_all [trafficName, nameKey, IsApp]

theorem nameKey_erase (c : State) (u : Nat) (t : Tls.TrafficKey) : nameKey (erase c) u t = none := by
  cases t <;> simp [nameKey, TlsEngine.erase, IsApp]

theorem ReadInv.gone {c : State} {u : Nat} {t : Tls.TrafficKey} (inv : ReadInv cfg c)
    (gone : NameGone c u t) : nameKey c u t = none := by
  cases t with
  | plaintext => rfl
  | early =>
    rcases gone with f | ⟨n, _⟩
    · exact (inv.2 f).2
    · exact n
  | handshake =>
    simp only [nameKey]
    rcases gone with f | ⟨n, _⟩
    · simp [(inv.2 f).1]
    · simp [n]
  | application v =>
    simp only [nameKey]
    rcases gone with f | lt
    · simp [(inv.2 f).1, IsApp]
    · simp; omega

theorem ReadOut.inv {c d : State} {ku : Prop} (out : ReadOut cfg c d ku) (inv : ReadInv cfg c) :
    ReadInv cfg d := by
  rcases out with ⟨c0, rfl⟩ | mv
  · refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
    simp [ReadShape, TlsEngine.erase, IsApp]
  · exact ⟨mv.shape inv.1, mv.empty inv.2⟩

theorem trafficSuite_of {c : State} {t : Traffic} (h : t.epoch ≠ .early) : trafficSuite c t = c.suite := by
  simp [trafficSuite, h]
theorem trafficHash_of {c : State} {t : Traffic} (h : t.epoch ≠ .early) : trafficHash c t = c.hash := by
  simp [trafficHash, h]

/-- One step, for one name: a key held before and after is the same key;
a key held before and not after is gone; a gone name stays gone. -/
theorem ReadOut.key {c d : State} {δ : Nat} (out : ReadOut cfg c d (0 < δ)) (inv : ReadInv cfg c)
    (u : Nat) (t : Tls.TrafficKey) :
    (∀ tr tr', nameKey c u t = some tr → nameKey d (u + δ) t = some tr' → SameKey c tr d tr') ∧
    (∀ tr, nameKey c u t = some tr → nameKey d (u + δ) t = none → NameGone d (u + δ) t) ∧
    (NameGone c u t → NameGone d (u + δ) t) := by
  rcases out with ⟨c0, rfl⟩ | mv
  · refine ⟨fun _ _ _ h => by simp [nameKey_erase] at h, fun _ _ _ => ?_, fun _ => ?_⟩ <;>
      cases t <;> simp [NameGone, TlsEngine.erase]
  have failed := mv.failed
  have notPlain : ∀ e : Epoch, e = .handshake ∨ IsApp e → e ≠ .plaintext := by
    rintro e (rfl | ⟨tag, rfl⟩) <;> simp
  cases t with
  | plaintext => exact ⟨fun _ _ h => by simp [nameKey] at h, fun _ h => by simp [nameKey] at h,
      fun _ => trivial⟩
  | early =>
    simp only [nameKey, NameGone]
    have settledOf : c.earlyRead.isSome → Settled c := fun some_ => by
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
    simp only [nameKey, NameGone]
    refine ⟨fun tr tr' h1 h2 => ?_, fun tr h1 h2 => ?_, fun gone => ?_⟩
    · split at h1 <;> split at h2 <;> simp at h1 h2
      rename_i hc hd
      subst h1 h2
      have past := inv.1.2.2.2.2.2.2 (notPlain _ (Or.inl hc))
      obtain ⟨_, su, ha, r⟩ := mv.main inv.1 past
      have k : keyOf c.read = keyOf d.read := by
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
    simp only [nameKey, NameGone]
    refine ⟨fun tr tr' h1 h2 => ?_, fun tr h1 h2 => ?_, fun gone => ?_⟩
    · split at h1 <;> split at h2 <;> simp at h1 h2
      rename_i hc hd
      subst h1 h2
      have zero : δ = 0 := by omega
      have past := inv.1.2.2.2.2.2.2 (notPlain _ (Or.inr hc.1))
      obtain ⟨_, su, ha, r⟩ := mv.main inv.1 past
      have k : keyOf c.read = keyOf d.read := by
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
        have app : IsApp d.read.epoch := by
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

theorem LabeledRun.readInv (r : LabeledRun w k cfg) : ∀ n, ReadInv cfg (r.states n)
  | 0 => by
    rw [r.initial]
    exact ⟨by simp [ReadShape, IsApp], fun h => by cases h⟩
  | n + 1 => (r.labeled n).readOut.inv (r.readInv n)

theorem LabeledRun.peerUpdates_succ (r : LabeledRun w k cfg) (n : Nat) :
    r.peerUpdates (n + 1) = r.peerUpdates n + peerKU cfg (r.labels n) := by
  unfold LabeledRun.peerUpdates peerKU
  rw [r.trace_succ, hist_pushAll]
  simp [Tls.historyKeyUpdates, List.filter_append]

theorem LabeledRun.readAt_eq (r : LabeledRun w k cfg) (m : Nat) (t : Tls.TrafficKey) :
    r.readAt m t = nameKey (r.states m) (r.peerUpdates m) t :=
  held_eq (r.readInv m).1 _ t

/-- RFC 8446 sections 4.6.3, 5.3 and 7.3: two states of a run that read
with a key of the same name hold the same secret, suite and hash for it. -/
theorem LabeledRun.readAt_stable (r : LabeledRun w k cfg) {m1 m2 : Nat} {t : Tls.TrafficKey}
    {tr1 tr2 : Traffic} (le : m1 ≤ m2) (h1 : r.readAt m1 t = some tr1)
    (h2 : r.readAt m2 t = some tr2) : SameKey (r.states m1) tr1 (r.states m2) tr2 := by
  have claim : ∀ j, m1 ≤ j →
      (∃ tr, nameKey (r.states j) (r.peerUpdates j) t = some tr ∧
        SameKey (r.states m1) tr1 (r.states j) tr) ∨
      NameGone (r.states j) (r.peerUpdates j) t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact Or.inl ⟨tr1, by rw [← r.readAt_eq]; exact h1, SameKey.refl _ _⟩
    | succ j _ ih =>
      have step := (r.labeled j).readOut.key (r.readInv j) (r.peerUpdates j) t
      rw [r.peerUpdates_succ]
      rcases ih with ⟨tr, hk, same⟩ | gone
      · cases hk' : nameKey (r.states (j + 1)) (r.peerUpdates j + peerKU cfg (r.labels j)) t with
        | none => exact Or.inr (step.2.1 tr hk hk')
        | some tr' => exact Or.inl ⟨tr', rfl, same.trans (step.1 tr tr' hk hk')⟩
      · exact Or.inr (step.2.2 gone)
  rcases claim m2 le with ⟨tr, hk, same⟩ | gone
  · rw [← r.readAt_eq, h2] at hk
    cases hk
    exact same
  · have none_ := (r.readInv m2).gone gone
    rw [← r.readAt_eq, h2] at none_
    cases none_

/-- The run's read crypto, defined at the first state holding a key name,
is the engine's open at every state that holds it (`ReceiveRecord.encrypted`
opens under `readTraffic`). -/
theorem LabeledRun.readCrypto_at (r : LabeledRun w k cfg) {n m : Nat} {t : Tls.TrafficKey}
    {tr : Traffic} (le : m ≤ n) (at_ : r.readAt m t = some tr) :
    (∀ nonce additional ciphertext, (r.readCrypto n).decrypt t nonce additional ciphertext =
      (k.suite (trafficSuite (r.states m) tr)).bind fun info =>
        k.aeadOpen (trafficSuite (r.states m) tr) (keyBytes w k (r.states m) tr info) nonce
          additional ciphertext) ∧
    (∀ info, k.suite (trafficSuite (r.states m) tr) = some info →
      (r.readCrypto n).iv t = trafficIv w k (r.states m) tr info) := by
  obtain ⟨p, held⟩ := Option.isSome_iff_exists.mp (r.readHolder_isSome (t := t) le (by simp [at_]))
  obtain ⟨m0, _, p1, at0, before⟩ := r.readHolder_spec held
  have m0le : m0 ≤ m := by
    by_contra lt
    have := before m (by omega)
    rw [at_] at this
    cases this
  have same := r.readAt_stable m0le at0 at_
  obtain ⟨c0, tr0⟩ := p
  simp only at p1
  subst p1
  have bytes : ∀ info, keyBytes w k (r.states m0) tr0 info = keyBytes w k (r.states m) tr info := by
    intro info
    have h := same.2.2
    simp only [keyBytes, trafficHash] at h ⊢
    rw [h, keyOf_secret same.1]
  have iv : ∀ info, trafficIv w k (r.states m0) tr0 info = trafficIv w k (r.states m) tr info := by
    intro info
    simp only [trafficIv]
    rw [same.2.2, keyOf_secret same.1]
  obtain ⟨dec, ivh⟩ := r.readCrypto_holder held
  refine ⟨fun nonce additional ciphertext => ?_, fun info suite => ?_⟩
  · rw [dec, same.2.1]
    simp only [bytes]
  · rw [ivh info (by rw [same.2.1]; exact suite), iv]

end Run

#print axioms LabeledRun.readAt_stable
#print axioms LabeledRun.readCrypto_at
#print axioms StepL.readOut

end

end TlsEngine
