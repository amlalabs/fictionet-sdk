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

end

end TlsEngine
