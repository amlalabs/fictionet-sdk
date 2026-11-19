import TlsReceiveFrames
import TlsSendCursor

/-! # The sent side of the receive frames is total

`LabeledRun.frames` puts the records an endpoint sent into its frames by
following the wire (RFC 8446 section 5.3: records leave in the order they
were sealed). This file proves nothing is lost or invented on that side.

* `LabeledRun.chunks_spec`: every `.send` and `.sendFlight` step that
  leaves the connection up has a chunking (`StepChunks`), so the chosen one
  is a real chunking of the step.
* `LabeledRun.sealedWith_wires`: for any chunking, the records a step seals
  carry, after the records already held, exactly the wires the step emitted
  and the wires it newly held, in order.
* `LabeledRun.frame_step_no_wire`: a record step with a frame emits no wire
  and leaves the held records as they were.
* `LabeledRun.frames_sent`: while the run keeps reading, the record events
  of all frames' `sentRecords`, then those not yet framed, are exactly the
  wires the run emitted, in order, and the records still held are exactly
  the held wires of the state. -/

namespace TlsEngine

noncomputable section

open Classical

variable {w : Codec} {k : Crypto} {cfg : Config}

/-! ## Wires of events and sealed records -/

/-- The wire of a record event; a client's notices have none. -/
def evWire : Tls.SendEv → Option Bytes
  | .record _ _ wire => some wire
  | _ => none

/-- The wires of the record events among `evs`, in order. -/
def recordWires (evs : List Tls.SendEv) : List Bytes := evs.filterMap evWire

/-- The wire record a sealed record is. -/
def SealedRec.wire (s : SealedRec) : Bytes := (evWire s.ev).getD []

/-- A sealed record is a record event (not a notice). -/
def SealedRec.IsRecord (s : SealedRec) : Prop := (evWire s.ev).isSome

theorem wiresOf_append (a b : List Effect) : wiresOf (a ++ b) = wiresOf a ++ wiresOf b := by
  simp [wiresOf]

theorem wiresOf_wire_map (l : List (Bytes × Bytes)) :
    wiresOf (l.map fun p => Effect.wire p.2) = l.map Prod.snd := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, wiresOf, List.filterMap_cons] at ih ⊢; rw [ih]

theorem recordWires_append (a b : List Tls.SendEv) :
    recordWires (a ++ b) = recordWires a ++ recordWires b := by
  simp [recordWires]

theorem recordWires_sealed (l : List SealedRec) (records : ∀ s ∈ l, s.IsRecord) :
    recordWires (l.map SealedRec.ev) = l.map SealedRec.wire := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have head := records s (List.mem_cons_self ..)
    have rest := ih fun t ht => records t (List.mem_cons_of_mem _ ht)
    unfold SealedRec.IsRecord at head
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp head
    simp only [recordWires, List.map_cons, List.filterMap_cons, hx] at rest ⊢
    rw [rest]
    simp [SealedRec.wire, hx]

/-- A client's notices carry no wire. -/
theorem recordWires_notices (es : List Tls.HandshakeEvent) : recordWires (notices es) = [] := by
  unfold recordWires notices
  rw [List.filterMap_eq_nil_iff]
  intro a ha
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp ha
  revert he
  split
  · intro he
    cases he
    split <;> rfl
  · intro he
    cases he
    rfl
  · intro he
    cases he

theorem handshakeRecs_wires (key : Tls.TrafficKey) (es : List Tls.HandshakeEvent) :
    ∀ (start : Nat) (cw : List (Bytes × Bytes)),
      (handshakeRecs key es start cw).map SealedRec.wire = cw.map Prod.snd ∧
      ∀ s ∈ handshakeRecs key es start cw, s.IsRecord
  | _, [] => ⟨rfl, by simp [handshakeRecs]⟩
  | start, (chunk, wire) :: rest => by
    obtain ⟨wires, records⟩ := handshakeRecs_wires key es (start + chunk.length) rest
    refine ⟨?_, ?_⟩
    · simp only [handshakeRecs, List.map_cons]
      rw [wires]
      rfl
    · intro s hs
      simp only [handshakeRecs, List.mem_cons] at hs
      rcases hs with rfl | hs
      · rfl
      · exact records s hs

theorem recs_wires (ev : Bytes → Tls.SendEv) (record : ∀ wire, evWire (ev wire) = some wire)
    (l : List Bytes) :
    (l.map fun wire => (⟨ev wire, []⟩ : SealedRec)).map SealedRec.wire = l ∧
      ∀ s ∈ l.map fun wire => (⟨ev wire, []⟩ : SealedRec), s.IsRecord := by
  refine ⟨?_, ?_⟩
  · induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [ih]; simp [SealedRec.wire, record]
  · intro s hs
    obtain ⟨wire, _, rfl⟩ := List.mem_map.mp hs
    simp [SealedRec.IsRecord, record]

theorem compatRecs_wires (w : Codec) (cfg : Config) (c : State) (ms : List Body) :
    (compatRecs w cfg c ms).map SealedRec.wire = wiresOf (compatibilityEffects w cfg c ms) ∧
      ∀ s ∈ compatRecs w cfg c ms, s.IsRecord :=
  recs_wires (fun wire => .record .plaintext .ccs wire) (fun _ => rfl) _

/-! ## Facts of single steps -/

theorem wiresOf_messageEffects (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side)
    (m : Body) : wiresOf (messageEffects w k cfg c s m) = [] := by
  cases m <;> simp only [messageEffects] <;> (repeat' split) <;> simp [wiresOf]

theorem LocalFlightL.wires {c d : State} {ms : List Body} {effects : List Effect} {obs : List Obs}
    (h : LocalFlightL w k cfg c ms d effects obs) : wiresOf effects = [] := by
  induction h with
  | last => exact wiresOf_messageEffects ..
  | more _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [wiresOf_append, wiresOf_messageEffects, ih]; rfl

theorem SendRecord.outgoing {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (sent : SendRecord w k cfg c kind bytes d wire) : d.outgoing = c.outgoing :=
  (congrArg State.outgoing sent.same).trans rfl

/-- `SendChunks` with each chunk paired with the wire record it is sealed in. -/
theorem SendChunks.paired {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) :
    ∃ cw : List (Bytes × Bytes), (cw.map Prod.fst).flatten = bytes ∧
      effects = cw.map (fun p => Effect.wire p.2) ∧
      SendChunksAs w k cfg c (cw.map Prod.fst) d (cw.map Prod.snd) := by
  induction sent with
  | done c => exact ⟨[], rfl, rfl, .done c⟩
  | more c d e chunk rest wire effects ne sr _ ih =>
    obtain ⟨cw, flat, eff, named⟩ := ih
    exact ⟨(chunk, wire) :: cw, by simp [flat], by simp [eff],
      .more c d e chunk wire _ _ ne sr named⟩

/-- A handshake send that leaves the connection up starts from no held
record and has a chunking whose records, then the compatibility
change_cipher_spec, are exactly its emitted and held wires. -/
theorem StepL.send_chunks {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c input d effects obs) (up : d.failed = false)
    (isSend : (∃ m, input = .send m) ∨ ∃ ms, input = .sendFlight ms) :
    c.outgoing = [] ∧ ∃ cw : List (Bytes × Bytes) , ∃ sent,
      (cw.map Prod.fst).flatten = sentBytes w input ∧
      SendChunksAs w k cfg c (cw.map Prod.fst) sent (cw.map Prod.snd) ∧
      cw.map Prod.snd ++ wiresOf (compatibilityEffects w cfg c (sentBodies input)) =
        wiresOf (effects ++ d.outgoing) := by
  rcases isSend with ⟨m, rfl⟩ | ⟨ms, rfl⟩
  · cases h with
    | send sent _ phase chunkEffects _ _ _ _ _ _ _ chunks _ quiet _ _ emit =>
      obtain ⟨cw, flat, eff, named⟩ := chunks.paired
      have whole := emit.whole (by rw [commitMessage_outgoing, chunks.outgoing, quiet])
      refine ⟨quiet, cw, sent, flat, named, ?_⟩
      rw [← whole, wiresOf_append, wiresOf_append, wiresOf_messageEffects, eff, wiresOf_wire_map]
      simp [sentBodies]
    | invalidSelectedBinder _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      rw [abort.erased] at up; cases up
  · cases h with
    | sendFlight planned sent _ wireEffects semantic _ _ _ _ flight chunks _ quiet _ _ emit =>
      obtain ⟨cw, flat, eff, named⟩ := chunks.paired
      have whole := emit.whole (flight.flight.outgoing.trans quiet)
      refine ⟨quiet, cw, sent, flat, named, ?_⟩
      rw [← whole, wiresOf_append, wiresOf_append, flight.wires, eff, wiresOf_wire_map]
      simp [sentBodies]
    | invalidSelectedBinderFlight _ _ _ _ _ _ _ _ _ _ _ _ _ abort =>
      rw [abort.erased] at up; cases up

/-- The inputs whose own records are their wire effects: application data,
closure alerts and change_cipher_spec. -/
def sealsOwn : Input → Bool
  | .application _ | .earlyApplication _ | .close | .cancel | .changeCipherSpec => true
  | _ => false

/-- Every step that is not a read or a handshake send and leaves the
connection up: the held wires, then its own records' wires, are its emitted
wires and the wires it still holds. -/
theorem StepL.other_wires {c d : State} {input : Input} {effects : List Effect} {obs : List Obs}
    (h : StepL w k cfg c input d effects obs) (up : d.failed = false)
    (notRecord : ∀ wire, input ≠ .record wire) (notSend : ∀ m, input ≠ .send m)
    (notFlight : ∀ ms, input ≠ .sendFlight ms) :
    wiresOf c.outgoing ++ (if sealsOwn input then wiresOf effects else []) =
      wiresOf (effects ++ d.outgoing) := by
  cases h with
  | receive => exact absurd rfl (notRecord _)
  | malformedRecord => exact absurd rfl (notRecord _)
  | ignored => exact absurd rfl (notRecord _)
  | send => exact absurd rfl (notSend _)
  | sendFlight => exact absurd rfl (notFlight _)
  | invalidSelectedBinder => exact absurd rfl (notSend _)
  | invalidSelectedBinderFlight => exact absurd rfl (notFlight _)
  | abortNegotiation _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | internalFailure _ _ _ _ abort => rw [abort.erased] at up; cases up
  | truncatedEnd => cases up
  | transportFailure => cases up
  | application _ _ _ _ _ _ _ sent quiet =>
    have kept := sent.outgoing; simp [sealsOwn, wiresOf, kept, quiet]
  | earlyApplication _ _ _ _ _ _ _ _ sent quiet =>
    have kept := sent.outgoing; simp [sealsOwn, wiresOf, kept, quiet]
  | ccs _ _ _ quiet => simp [sealsOwn, wiresOf, quiet]
  | close _ _ _ _ sent quiet =>
    have kept := sent.outgoing; simp [sealsOwn, wiresOf, kept, quiet]
  | cancel _ _ _ _ _ _ sent quiet =>
    have kept := sent.outgoing; simp [sealsOwn, wiresOf, kept, quiet]
  | cancelClose _ _ _ _ _ _ sent quiet =>
    have kept := sent.outgoing; simp [sealsOwn, wiresOf, kept, quiet]
  | flush now later _ _ split =>
    rw [split]; simp [sealsOwn, wiresOf_append]
  | share => simp [sealsOwn, wiresOf]
  | cleanEnd => simp [sealsOwn, wiresOf]
  | tick => simp [sealsOwn, wiresOf]
  | exporter => simp [sealsOwn, wiresOf]
  | earlyExporter => simp [sealsOwn, wiresOf]

/-! ## A record read that keeps the connection up emits no wire -/

theorem ConsumeL.no_wire {c d : State} {bytes : Bytes} {effects : List Effect} {obs : List Obs}
    {work : Nat} (h : ConsumeL w k cfg c bytes d effects obs work) (up : d.failed = false) :
    wiresOf effects = [] ∧ d.outgoing = c.outgoing := by
  induction h with
  | empty => exact ⟨rfl, rfl⟩
  | «prefix» => exact ⟨rfl, rfl⟩
  | message _ _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    obtain ⟨wires, kept⟩ := ih up
    cases received
    rw [wiresOf_append, wiresOf_messageEffects, wires, kept, commitMessage_outgoing]
    exact ⟨rfl, rfl⟩
  | malformed _ _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | unknown _ _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | rejected _ _ _ _ _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | boundary _ _ _ _ _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | optional _ _ _ _ _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up

theorem DeliverL.no_wire {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    {obs : List Obs} (h : DeliverL w k cfg c kind bytes d effects obs) (up : d.failed = false) :
    wiresOf effects = [] ∧ d.outgoing = c.outgoing := by
  cases h with
  | handshake _ _ _ _ _ _ _ consumed => exact consumed.no_wire up
  | fatal => cases up
  | rejected _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | canceledRejected _ _ _ _ _ _ _ _ _ abort => rw [abort.erased] at up; cases up
  | application => exact ⟨rfl, rfl⟩
  | canceledData => exact ⟨rfl, rfl⟩
  | closure => exact ⟨rfl, rfl⟩
  | canceled => exact ⟨rfl, rfl⟩

theorem ReadOutcome.no_wire {c d : State} {record : TLSPlaintext} {effects : List Effect}
    {obs : List Obs} {deprotected : Bool} {outcome : Tls.RecordOutcome}
    (h : ReadOutcome w k cfg c record d effects obs deprotected outcome) (up : d.failed = false) :
    wiresOf effects = [] ∧ d.outgoing = c.outgoing := by
  rcases h with ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, _, deliver, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, deliver, _⟩ | ⟨_, _, _, _, rfl, rfl, _⟩
  · exact ⟨rfl, rfl⟩
  · exact deliver.no_wire up
  · obtain ⟨wires, kept⟩ := deliver.no_wire up
    exact ⟨wires, kept.trans (bumpRead_outgoing _ _)⟩
  · exact ⟨rfl, rfl⟩

section Run

variable (r : LabeledRun w k cfg)

/-- R3 item 3: a record step with a frame emits no wire, and the records
it holds are the ones held before it. So a frame's step adds nothing to
the sent side. -/
theorem LabeledRun.frame_step_no_wire {m : Nat} {x : Bool × Tls.RecordOutcome}
    (h : r.FrameAt m x) :
    wiresOf (r.effects m) = [] ∧ (r.states (m + 1)).outgoing = (r.states m).outgoing := by
  obtain ⟨_, _, _, _, _, _, _, up, read⟩ := h
  exact read.no_wire up

/-! ## Every handshake send has a chunking -/

/-- R3 item 1: every `.send` and `.sendFlight` step that leaves the
connection up has a chunking (from `SendChunks.named`), so `chunks` picks
one. -/
theorem LabeledRun.stepChunks_exists {m : Nat} (up : (r.states (m + 1)).failed = false)
    (isSend : (∃ msg, r.inputs m = .send msg) ∨ ∃ ms, r.inputs m = .sendFlight ms) :
    ∃ cw, r.StepChunks m cw := by
  obtain ⟨_, cw, sent, flat, named, wires⟩ := (r.labeled m).send_chunks up isSend
  exact ⟨cw, sent, flat, named, wires⟩

theorem LabeledRun.chunks_spec {m : Nat} (up : (r.states (m + 1)).failed = false)
    (isSend : (∃ msg, r.inputs m = .send msg) ∨ ∃ ms, r.inputs m = .sendFlight ms) :
    r.StepChunks m (r.chunks m) := by
  have ex := r.stepChunks_exists up isSend
  unfold LabeledRun.chunks
  split
  · rename_i some_
    exact Classical.choose_spec some_
  · contradiction

/-- Any two chunkings of a step seal the same wire records, in order. -/
theorem LabeledRun.StepChunks.wires_eq {m : Nat} {cw cw' : List (Bytes × Bytes)}
    (h : r.StepChunks m cw) (h' : r.StepChunks m cw') : cw.map Prod.snd = cw'.map Prod.snd := by
  obtain ⟨_, _, _, eq⟩ := h
  obtain ⟨_, _, _, eq'⟩ := h'
  exact List.append_cancel_right (eq.trans eq'.symm)

/-! ## The records a step seals are its wires -/

/-- R3 item 2, `sealed_wires`, for any chunking: at a step that is not a
read and leaves the connection up, the wires held before it, then the wires
of the records it sealed (in order), are exactly the wires it emitted, then
the wires it holds after it. Every sealed record is a record event. -/
theorem LabeledRun.sealedWith_wires {m : Nat} {cw : List (Bytes × Bytes)}
    (hcw : ((∃ msg, r.inputs m = .send msg) ∨ ∃ ms, r.inputs m = .sendFlight ms) →
      r.StepChunks m cw)
    (up : (r.states (m + 1)).failed = false) (notRecord : ∀ wire, r.inputs m ≠ .record wire) :
    wiresOf (r.states m).outgoing ++ (r.sealedWith m cw).map SealedRec.wire =
        wiresOf (r.effects m ++ (r.states (m + 1)).outgoing) ∧
      ∀ s ∈ r.sealedWith m cw, s.IsRecord := by
  have step := r.labeled m
  cases input : r.inputs m with
  | record wire => exact absurd input (notRecord wire)
  | send msg =>
    obtain ⟨_, _, _, wires⟩ := hcw (Or.inl ⟨msg, input⟩)
    rw [input] at step; simp only [input] at wires
    obtain ⟨quiet, _⟩ := step.send_chunks up (Or.inl ⟨msg, rfl⟩)
    obtain ⟨hw, hr⟩ := handshakeRecs_wires (r.ownName m 22) (sentEvents cfg (.send msg)) 0 cw
    obtain ⟨cw', cr⟩ := compatRecs_wires w cfg (r.states m) [msg]
    simp only [LabeledRun.sealedWith, input, List.map_append, hw, cw', quiet]
    refine ⟨by simpa [wiresOf, sentBodies] using wires, fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact hr s hs
    · exact cr s hs
  | sendFlight ms =>
    obtain ⟨_, _, _, wires⟩ := hcw (Or.inr ⟨ms, input⟩)
    rw [input] at step; simp only [input] at wires
    obtain ⟨quiet, _⟩ := step.send_chunks up (Or.inr ⟨ms, rfl⟩)
    obtain ⟨hw, hr⟩ := handshakeRecs_wires (r.ownName m 22) (sentEvents cfg (.sendFlight ms)) 0 cw
    obtain ⟨cw', cr⟩ := compatRecs_wires w cfg (r.states m) ms
    simp only [LabeledRun.sealedWith, input, List.map_append, hw, cw', quiet]
    refine ⟨by simpa [wiresOf, sentBodies] using wires, fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact hr s hs
    · exact cr s hs
  | _ =>
    rw [input] at step
    have other := step.other_wires up (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h)
    first
      | (obtain ⟨hw, hr⟩ := recs_wires (fun wire => .record (r.ownName m 23) .appData wire)
            (fun _ => rfl) (wiresOf (r.effects m))
         simp only [LabeledRun.sealedWith, input, hw]
         exact ⟨by simpa [sealsOwn] using other, hr⟩)
      | (obtain ⟨hw, hr⟩ := recs_wires (fun wire => .record (r.ownName m 21) .alert wire)
            (fun _ => rfl) (wiresOf (r.effects m))
         simp only [LabeledRun.sealedWith, input, hw]
         exact ⟨by simpa [sealsOwn] using other, hr⟩)
      | (obtain ⟨hw, hr⟩ := recs_wires (fun wire => .record .plaintext .ccs wire)
            (fun _ => rfl) (wiresOf (r.effects m))
         simp only [LabeledRun.sealedWith, input, hw]
         exact ⟨by simpa [sealsOwn] using other, hr⟩)
      | (simp only [LabeledRun.sealedWith, input, List.map_nil]
         exact ⟨by simpa [sealsOwn] using other, by simp⟩)

/-- R3 item 2, `sealed_wires`: the same for the chunking the frames use. -/
theorem LabeledRun.sealed_wires {m : Nat} (up : (r.states (m + 1)).failed = false)
    (notRecord : ∀ wire, r.inputs m ≠ .record wire) :
    wiresOf (r.states m).outgoing ++ (r.sealed m).map SealedRec.wire =
        wiresOf (r.effects m ++ (r.states (m + 1)).outgoing) ∧
      ∀ s ∈ r.sealed m, s.IsRecord :=
  r.sealedWith_wires (fun isSend => r.chunks_spec up isSend) up notRecord

/-! ## The frames carry every sent wire -/

/-- The wires the first `n` steps emitted, in order. -/
def LabeledRun.emittedWires (n : Nat) : List Bytes :=
  (List.range n).flatMap fun m => wiresOf (r.effects m)

theorem LabeledRun.emittedWires_succ (n : Nat) :
    r.emittedWires (n + 1) = r.emittedWires n ++ wiresOf (r.effects n) := by
  simp [LabeledRun.emittedWires, List.range_succ]

/-- A record step with a frame closes a frame with the records that left
since the last read, and starts the next with its notices. -/
theorem LabeledRun.frameAcc_record {n : Nat} {wire : Bytes} {x : Bool × Tls.RecordOutcome}
    (open_ : (r.frameAcc n).stopped = false) (input : r.inputs n = .record wire)
    (hx : r.frameRead n = some x) :
    r.frameAcc (n + 1) =
      { r.frameAcc n with
        frames := (r.frameAcc n).frames ++ [r.frameOf n (r.frameAcc n) wire x]
        records := notices (obsEvents (r.labels n))
        messages := [] } := by
  simp [r.frameAcc_succ, LabeledRun.advance, open_, input, hx]

/-- Any other step that keeps the connection up: the held records, then
what it sealed, leave as many as it emitted wires; the rest stay held. -/
theorem LabeledRun.frameAcc_other {n : Nat} (open_ : (r.frameAcc n).stopped = false)
    (notRecord : ∀ wire, r.inputs n ≠ .record wire) (up : (r.states (n + 1)).failed = false) :
    r.frameAcc (n + 1) =
      { r.frameAcc n with
        records := (r.frameAcc n).records ++
          (((r.frameAcc n).held ++ r.sealed n).take (wiresOf (r.effects n)).length).map
            SealedRec.ev
        messages := (r.frameAcc n).messages ++
          (((r.frameAcc n).held ++ r.sealed n).take (wiresOf (r.effects n)).length).flatMap
            SealedRec.done
        held := ((r.frameAcc n).held ++ r.sealed n).drop (wiresOf (r.effects n)).length } := by
  rw [r.frameAcc_succ]
  cases input : r.inputs n with
  | record wire => exact absurd input (notRecord wire)
  | _ => simp only [LabeledRun.advance, open_, Bool.false_eq_true, ↓reduceIte, input, up]

/-- R3 item 4, `frames_sent`: while the first `n` steps keep the connection
up and every record arrives while the endpoint reads, the record events of
all frames' `sentRecords`, then those that left since the last read and are
not yet framed, are exactly the wires the run emitted, in order; and the
records the frames still hold are exactly the wires the state holds, in
order. -/
theorem LabeledRun.frames_sent {n : Nat} (h : r.Reading n) :
    recordWires ((r.frames n).flatMap (·.sentRecords) ++ (r.frameAcc n).records) =
        r.emittedWires n ∧
      (r.frameAcc n).held.map SealedRec.wire = wiresOf (r.states n).outgoing ∧
      ∀ s ∈ (r.frameAcc n).held, s.IsRecord := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_, by simp [LabeledRun.frameAcc]⟩
    rw [r.initial]; rfl
  | succ n ih =>
    have before := h.mono (Nat.le_succ n)
    obtain ⟨sent, held, records⟩ := ih before
    have open_ := before.open_
    obtain ⟨up, reads⟩ := h n (by omega)
    rw [r.emittedWires_succ]
    cases input : r.inputs n with
    | record wire =>
      obtain ⟨failed, closed⟩ := reads wire input
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
        ((r.frameRead_isSome_iff input).mpr ⟨failed, closed, up⟩)
      obtain ⟨noWire, kept⟩ := r.frame_step_no_wire (r.frameRead_spec hx)
      have acc := r.frameAcc_record open_ input hx
      unfold LabeledRun.frames at sent ⊢
      rw [acc, noWire, kept]
      refine ⟨?_, held, records⟩
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        LabeledRun.frameOf, List.append_assoc, recordWires_append, recordWires_notices] at sent ⊢
      simpa [recordWires_append] using sent
    | _ =>
      have notRecord : ∀ wire, r.inputs n ≠ .record wire := fun _ h' => by
        rw [input] at h'; cases h'
      obtain ⟨wires, sealedRecs⟩ := r.sealed_wires up notRecord
      have all : ∀ s ∈ (r.frameAcc n).held ++ r.sealed n, s.IsRecord := fun s hs => by
        rcases List.mem_append.mp hs with hs | hs
        · exact records s hs
        · exact sealedRecs s hs
      have allWires : ((r.frameAcc n).held ++ r.sealed n).map SealedRec.wire =
          wiresOf (r.effects n) ++ wiresOf (r.states (n + 1)).outgoing := by
        rw [List.map_append, held, wires, wiresOf_append]
      have acc := r.frameAcc_other open_ notRecord up
      have frames : r.frames (n + 1) = r.frames n := by
        unfold LabeledRun.frames
        rw [acc]
      rw [frames]
      unfold LabeledRun.frames at sent ⊢
      rw [acc]
      refine ⟨?_, ?_, ?_⟩
      · simp only
        rw [← List.append_assoc, recordWires_append, sent,
          recordWires_sealed _ (fun s hs => all s (List.mem_of_mem_take hs)), List.map_take,
          allWires, List.take_left]
      · simp only
        rw [List.map_drop, allWires, List.drop_left]
      · intro s hs
        exact all s (List.mem_of_mem_drop hs)

end Run

#print axioms LabeledRun.frame_step_no_wire
#print axioms LabeledRun.chunks_spec
#print axioms LabeledRun.StepChunks.wires_eq
#print axioms LabeledRun.sealedWith_wires
#print axioms LabeledRun.sealed_wires
#print axioms LabeledRun.frames_sent

end

end TlsEngine
