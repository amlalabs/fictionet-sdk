import TlsKeyStabilityRun

/-! # Read sequence numbers move only by reads

RFC 8446 section 5.3: "A 64-bit sequence number is maintained separately
for reading and writing records. The appropriate sequence number is
incremented by one after reading or writing each record. Each sequence
number is set to zero at the beginning of a connection and whenever the
key is changed".

`LabeledRun.readAt_stable` says a read key of one protocol name keeps its
material over a run. This file adds its sequence number: over every step
that reads no record under a key, a read key of a name held before and
after keeps its sequence number, and a key of a name not held before
starts at zero (`SeqOut`, `StepL.seqOut`). A step that deprotects a record
advances the key it read with by one (`bumpRead`), then moves as above
(`seqOut_bump`).

The per-message fact is `commit_slots`: a committed message keeps each
read slot, removes the early one, or installs a key with sequence zero. -/

namespace TlsEngine

noncomputable section

open Classical

variable {w : Codec} {k : Crypto} {cfg : Config}

/-! ## Definitions -/

/-- Section 5.3: an unprotected read side has sequence number zero. -/
def PlainZero (c : State) : Prop := c.read.epoch = .plaintext → c.read.sequence = 0

/-- RFC 8446 section 5.3 over a move that reads no record under a key: the
read key of each name in `d` has the sequence number of that name's key in
`c`, or zero when `c` holds no key of that name. `δ` is the number of peer
KeyUpdates the move took. -/
def SeqOut (c d : State) (δ : Nat) : Prop :=
  (PlainZero c → PlainZero d) ∧
  ∀ u t tr', nameKey d (u + δ) t = some tr' →
    tr'.sequence = ((nameKey c u t).map Traffic.sequence).getD 0

/-- What one committed message does to the two read slots: each stays,
the early one goes, or a new key with sequence number zero comes in (a
changed ordinary read key is a new epoch or a peer KeyUpdate, `ku`). -/
structure SlotMove (c d : State) (ku : Prop) : Prop where
  early : d.earlyRead = c.earlyRead ∨ d.earlyRead = none ∨
    (c.earlyRead = none ∧ ∀ t ∈ d.earlyRead, t.sequence = 0)
  main : d.read = c.read ∨ (d.read.sequence = 0 ∧
    (c.read.epoch = .plaintext ∨ (¬ IsApp c.read.epoch ∧ IsApp d.read.epoch) ∨ ku))
  update : ku → d.read.sequence = 0 ∧ IsApp d.read.epoch

/-! ## Slot moves give `SeqOut` -/

theorem SlotMove.seqOut {c d : State} {ku : Prop} {δ : Nat} (mv : SlotMove c d ku)
    (toKu : 0 < δ → ku) (ofKu : ku → 0 < δ) : SeqOut c d δ := by
  refine ⟨fun pz hd => ?_, fun u t tr' held => ?_⟩
  · rcases mv.main with e | ⟨z, _⟩
    · rw [e] at hd ⊢; exact pz hd
    · exact z
  cases t with
  | plaintext => simp [nameKey] at held
  | early =>
    simp only [nameKey] at held ⊢
    rcases mv.early with e | e | ⟨n, z⟩
    · rw [← e, held]; rfl
    · rw [e] at held; cases held
    · simp only [n, Option.map_none, Option.getD_none]; exact z tr' (by simp [held])
  | handshake =>
    simp only [nameKey] at held ⊢
    split at held
    · rename_i hd
      cases held
      rcases mv.main with e | ⟨z, rest⟩
      · rw [e] at hd ⊢; simp [hd]
      · rcases rest with p | ⟨_, app⟩ | k'
        · simp [p, z]
        · obtain ⟨tag, e⟩ := app; rw [hd] at e; cases e
        · obtain ⟨_, tag, e⟩ := mv.update k'; rw [hd] at e; cases e
    · cases held
  | application v =>
    simp only [nameKey] at held ⊢
    split at held
    · rename_i hd
      cases held
      by_cases zero : δ = 0
      · have nku : ¬ ku := fun h => by have := ofKu h; omega
        have uv : u = v := by omega
        by_cases capp : IsApp c.read.epoch
        · rcases mv.main with e | ⟨_, p | ⟨n, _⟩ | k'⟩
          · simp [capp, uv, e]
          · obtain ⟨tag, a⟩ := capp; rw [p] at a; cases a
          · exact absurd capp n
          · exact absurd k' nku
        · rcases mv.main with e | ⟨z, _⟩
          · rw [e] at hd; exact absurd hd.1 capp
          · simp [capp, z]
      · have z := (mv.update (toKu (by omega))).1
        have : ¬ (IsApp c.read.epoch ∧ u = v) := fun h => by omega
        simp [this, z]
    · cases held

/-- Two states with the same read slots. -/
theorem SeqOut.ofSlots {c d : State} (read : d.read = c.read) (early : d.earlyRead = c.earlyRead) :
    SeqOut c d 0 :=
  SlotMove.seqOut (ku := False) ⟨Or.inl early, Or.inl read, False.elim⟩ (by omega) False.elim

theorem SeqOut.refl (c : State) : SeqOut c c 0 := SeqOut.ofSlots rfl rfl

/-- A failed state reads with nothing. -/
theorem SeqOut.erase (c c0 : State) (δ : Nat) : SeqOut c (erase c0) δ :=
  ⟨fun _ _ => rfl, fun _ _ _ h => by simp [nameKey_erase] at h⟩

/-- Moves compose. A name held at both ends is held in between: once it is
gone it stays gone (`ReadOut.key`). -/
theorem SeqOut.trans {a b c : State} {δ1 δ2 : Nat} (x : SeqOut a b δ1) (y : SeqOut b c δ2)
    (ra : ReadOut cfg a b (0 < δ1)) (rb : ReadOut cfg b c (0 < δ2)) (inv : ReadInv cfg a) :
    SeqOut a c (δ1 + δ2) := by
  refine ⟨fun pz => y.1 (x.1 pz), fun u t tr'' held => ?_⟩
  have invB := ra.inv inv
  have invC := rb.inv invB
  rw [← Nat.add_assoc] at held
  rw [y.2 (u + δ1) t tr'' held]
  cases hb : nameKey b (u + δ1) t with
  | some tr' => exact x.2 u t tr' hb
  | none =>
    cases ha : nameKey a u t with
    | none => rfl
    | some tr =>
      have gone := (ra.key inv u t).2.1 tr ha hb
      have gone' := (rb.key invB (u + δ1) t).2.2 gone
      rw [invC.gone gone'] at held
      cases held

theorem SeqOut.mono_ku {c d : State} {δ δ' : Nat} (x : SeqOut c d δ) (e : δ = δ') : SeqOut c d δ' :=
  e ▸ x

/-! ## One committed message -/

theorem peerKU_committed_iff (c : State) (s : Side) (m : Body) :
    0 < peerKU cfg (committedObs w cfg c s m) ↔ (∃ req, m = .keyUpdate req) ∧ s = cfg.side.peer := by
  unfold peerKU
  rw [committed_events]
  cases m <;> cases s <;> cases h : cfg.side <;>
    simp [Tls.historyKeyUpdates, messageEvent, fromServerOf, Side.peer, Tls.Body.msgType, h] <;>
    decide

/-- Section 4.6.3: a peer KeyUpdate installs the next application read key
with sequence number zero. -/
theorem commit_peerUpdate (c : State) (req : UInt8) (p : Phase) :
    (commitMessage w k cfg c cfg.side.peer (.keyUpdate req) p).read.sequence = 0 ∧
      IsApp (commitMessage w k cfg c cfg.side.peer (.keyUpdate req) p).read.epoch := by
  rw [commit_read]
  have ne : cfg.side.peer ≠ cfg.side := fun h => side_ne_peer cfg h.symm
  simp [applyMessage, setTraffic, ne, IsApp]


set_option linter.unusedTactic false in
set_option maxHeartbeats 8000000 in
/-- Sections 4.2.10, 4.4.4, 4.6.3, 5.3 and 7.1: one committed message keeps
each read slot, drops the early one, or installs a key with sequence number
zero, and a peer KeyUpdate installs a new application key. -/
theorem commit_slots_and {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (shape : ReadShape cfg c) :
    ((commitMessage w k cfg c s m p).earlyRead = c.earlyRead ∨
        (commitMessage w k cfg c s m p).earlyRead = none ∨
        (c.earlyRead = none ∧ ∀ t ∈ (commitMessage w k cfg c s m p).earlyRead, t.sequence = 0)) ∧
      ((commitMessage w k cfg c s m p).read = c.read ∨
        ((commitMessage w k cfg c s m p).read.sequence = 0 ∧
          (c.read.epoch = .plaintext ∨
            (¬ IsApp c.read.epoch ∧ IsApp (commitMessage w k cfg c s m p).read.epoch) ∨
            ((∃ req, m = .keyUpdate req) ∧ s = cfg.side.peer)))) := by
  obtain ⟨_, _, e3, _, _, e6, e7⟩ := shape
  simp only [commitR_earlyRead, commit_read]
  simp only [PastHello, EarlyPhase, IsApp, PostServer] at e6 e7 ⊢
  cases hside : cfg.side <;> cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, hside] at order e3 e6 e7 ⊢
  all_goals (try (obtain ⟨_, _, rfl⟩ := order)); (try (obtain ⟨_, rfl⟩ := order)); (try subst order)
  all_goals (try simp only [applyMessage, installApplication, installEarly, installHandshake,
    setTraffic, startResponse])
  all_goals ((repeat' split) <;> simp_all [Side.peer])

theorem commit_slots {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (shape : ReadShape cfg c) :
    SlotMove c (commitMessage w k cfg c s m p) ((∃ req, m = .keyUpdate req) ∧ s = cfg.side.peer) :=
  have h := commit_slots_and (w := w) (k := k) order shape
  ⟨h.1, h.2, fun ⟨⟨req, e⟩, e'⟩ => by subst e e'; exact commit_peerUpdate c req p⟩

/-- `SeqOut` for one committed message. -/
theorem commit_seqOut {c : State} {s : Side} {m : Body} {p : Phase}
    (order : nextPhase w c s m = some p) (shape : ReadShape cfg c) :
    SeqOut c (commitMessage w k cfg c s m p) (peerKU cfg (committedObs w cfg c s m)) :=
  (commit_slots order shape).seqOut (peerKU_committed_iff c s m).mp (peerKU_committed_iff c s m).mpr

/-! ## Every step that reads no record under a key -/

theorem nameKey_congr {c d : State} (read : d.read = c.read) (early : d.earlyRead = c.earlyRead)
    (u : Nat) (t : Tls.TrafficKey) : nameKey d u t = nameKey c u t := by
  cases t <;> simp [nameKey, read, early]

/-- `SeqOut` reads only the two read slots. -/
theorem SeqOut.congr {c c' d d' : State} {δ : Nat} (x : SeqOut c d δ)
    (rc : c'.read = c.read) (ec : c'.earlyRead = c.earlyRead)
    (rd : d'.read = d.read) (ed : d'.earlyRead = d.earlyRead) : SeqOut c' d' δ := by
  refine ⟨fun pz h => ?_, fun u t tr' held => ?_⟩
  · unfold PlainZero at *
    rw [rd] at h ⊢
    exact x.1 (fun h' => by rw [← rc]; exact pz (by rw [rc]; exact h')) h
  · rw [nameKey_congr rd ed] at held
    rw [nameKey_congr rc ec]
    exact x.2 u t tr' held

theorem SeqOut.slots {c d : State} {δ : Nat} (read : d.read = c.read)
    (early : d.earlyRead = c.earlyRead) (none_ : δ = 0) : SeqOut c d δ :=
  none_ ▸ (SeqOut.refl c).congr rfl rfl read early

theorem SeqOut.erased {c d c0 : State} {δ : Nat} (h : d = TlsEngine.erase c0) : SeqOut c d δ :=
  h ▸ SeqOut.erase _ _ _

theorem Emit.slots {d d' : State} {effects emitted : List Effect} (emit : Emit d effects d' emitted) :
    d'.read = d.read ∧ d'.earlyRead = d.earlyRead := by
  cases emit <;> exact ⟨rfl, rfl⟩

theorem SameButWrite.slots {c d : State} (same : SameButWrite c d) :
    d.read = c.read ∧ d.earlyRead = c.earlyRead := by
  rw [same]; exact ⟨rfl, rfl⟩

theorem ConsumeL.seqOut {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    {work : Nat} (h : ConsumeL w k cfg c bytes d effects obs work) :
    c.failed = false → ReadInv cfg c → SeqOut c d (peerKU cfg obs) := by
  induction h with
  | empty c => exact fun _ _ => SeqOut.slots rfl rfl rfl
  | «prefix» c _ _ _ => exact fun _ _ => SeqOut.slots rfl rfl rfl
  | message c d e _ _ _ m _ _ obs _ _ _ received rest ih =>
    intro running inv
    obtain ⟨p, order, rfl⟩ := received.commit
    have mv := commit_move (k := k) (cfg := cfg) order running
    have ra : ReadOut cfg c (commitMessage w k cfg c cfg.side.peer m p)
        (0 < peerKU cfg (committedObs w cfg c cfg.side.peer m)) :=
      Or.inr (mv.mono (peerKU_committed_iff c _ m).mpr)
    have running' : (commitMessage w k cfg c cfg.side.peer m p).failed = false := by
      rw [mv.failed]; exact running
    have rb := rest.readOut running'
    rw [peerKU_append]
    exact (commit_seqOut (k := k) order inv.1).trans (ih running' (ra.inv inv)) ra rb inv
  | malformed _ _ _ _ _ _ _ _ _ abort => exact fun _ _ => SeqOut.erased abort.erased
  | unknown _ _ _ _ _ _ _ _ _ abort => exact fun _ _ => SeqOut.erased abort.erased
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ _ => SeqOut.erased abort.erased
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ _ => SeqOut.erased abort.erased
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => exact fun _ _ => SeqOut.erased abort.erased

theorem DeliverL.seqOut {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (h : DeliverL w k cfg c kind bytes d effects obs) (running : c.failed = false)
    (inv : ReadInv cfg c) : SeqOut c d (peerKU cfg obs) := by
  cases h
  case handshake => exact ConsumeL.seqOut ‹_› running inv
  case fatal => exact SeqOut.erase _ _ _
  case rejected => exact SeqOut.erased (AbortL.erased ‹_›)
  case canceledRejected => exact SeqOut.erased (AbortL.erased ‹_›)
  case canceledData => exact SeqOut.slots rfl rfl rfl
  all_goals exact SeqOut.slots rfl rfl rfl

theorem LocalFlightL.seqOut {c d : State} {messages : List Body} {effects : List Effect}
    {obs : List Obs} (h : LocalFlightL w k cfg c messages d effects obs) :
    c.failed = false → ReadInv cfg c → SeqOut c d (peerKU cfg obs) := by
  induction h with
  | last c m phase order =>
    exact fun _ inv => commit_seqOut order inv.1
  | more c d m rest phase _ obs _ order _ _ _ tail ih =>
    intro running inv
    have mv := commit_move (k := k) (cfg := cfg) order running
    have ra : ReadOut cfg c (commitMessage w k cfg c cfg.side m phase)
        (0 < peerKU cfg (committedObs w cfg c cfg.side m)) :=
      Or.inr (mv.mono (peerKU_committed_iff c _ m).mpr)
    have running' : (commitMessage w k cfg c cfg.side m phase).failed = false := by
      rw [mv.failed]; exact running
    have rb : ReadOut cfg (commitMessage w k cfg c cfg.side m phase) d (0 < peerKU cfg obs) :=
      Or.inr ((tail.readMove running').mono False.elim)
    rw [peerKU_append]
    exact (commit_seqOut order inv.1).trans (ih running' (ra.inv inv)) ra rb inv

/-- Every step whose input is not a record moves the read sequence numbers
as `SeqOut` says. -/
theorem StepL.seqOut {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c input d effects obs) (notRecord : ∀ wire, input ≠ .record wire)
    (inv : ReadInv cfg c) : SeqOut c d (peerKU cfg obs) := by
  cases h
  case receive => exact absurd rfl (notRecord _)
  case malformedRecord => exact absurd rfl (notRecord _)
  case ignored => exact absurd rfl (notRecord _)
  case send =>
    have same := SendChunks.same ‹SendChunks _ _ _ _ _ _ _›
    have emit := ‹Emit _ _ _ _›
    have order' := (nextPhase_same same _ _).trans ‹nextPhase _ _ _ _ = some _›
    have inv' := ReadOut.inv (Or.inr ((ReadLike.ofSame same).move (cfg := cfg) False)) inv
    refine ((commit_seqOut (k := k) order' inv'.1).congr same.slots.1.symm same.slots.2.symm
      emit.slots.1 emit.slots.2).mono_ku ?_
    unfold peerKU; rw [committed_events, committed_events]
  case sendFlight =>
    have emit := ‹Emit _ _ _ _›
    have x := (‹LocalFlightL _ _ _ _ _ _ _ _›).seqOut ‹c.failed = false› inv
    exact x.congr rfl rfl emit.slots.1 emit.slots.2
  case application =>
    have same := SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›
    exact SeqOut.slots same.slots.1 same.slots.2 rfl
  case earlyApplication =>
    have same := SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›
    exact SeqOut.slots same.slots.1 same.slots.2 rfl
  case close =>
    have same := SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›
    exact SeqOut.slots same.slots.1 same.slots.2 rfl
  case cancel =>
    have same := SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›
    exact SeqOut.slots same.slots.1 same.slots.2 rfl
  case cancelClose =>
    have same := SendRecord.same ‹SendRecord _ _ _ _ _ _ _ _›
    exact SeqOut.slots same.slots.1 same.slots.2 rfl
  case truncatedEnd => exact SeqOut.erase _ _ _
  case transportFailure => exact SeqOut.erase _ _ _
  case abortNegotiation => exact SeqOut.erased (AbortL.erased ‹_›)
  case invalidSelectedBinder => exact SeqOut.erased (AbortL.erased ‹_›)
  case invalidSelectedBinderFlight => exact SeqOut.erased (AbortL.erased ‹_›)
  case internalFailure => exact SeqOut.erased (AbortL.erased ‹_›)
  case tick => exact (SeqOut.slots rfl rfl rfl).mono_ku (by
    simp [peerKU, tickObs, obsEvents, Tls.historyKeyUpdates, List.filterMap_map])
  all_goals exact SeqOut.slots rfl rfl rfl

end

end TlsEngine

