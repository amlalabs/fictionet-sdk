import TlsAlertRoom
import TlsReadAdmission

/-! # Decision 5: a fatal alert never crosses a gap

RFC 8446 sections 5.3 and 6.2. The sequence number is implicit, so records
leave in the order they were sealed, and the peer opens an alert only after
every record sealed before it. A step seals a wire record only when no
sealed record is held, except a flush, which releases the oldest held ones
(`Step.wire_nothing_held`). A fatal alert is sent only with nothing held
(`Abort.alert_nothing_held`); with a record held, the abort drops it and
sends nothing. -/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- Decision 5: an abort that emits a record held nothing sealed. -/
theorem Abort.alert_nothing_held {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) (wire : effects.any Effect.isWire = true) :
    c.outgoing.any Effect.isWire = false := by
  cases abort with
  | alert _ _ _ _ nothing _ => exact nothing
  | held => simp [Effect.isWire] at wire
  | closed => simp [Effect.isWire] at wire
  | exhausted => simp [Effect.isWire] at wire

/-- Every step but a flush seals a wire record only when no sealed record
is held. -/
theorem Step.wire_nothing_held {c d : State} {input : Input} {effects : List Effect}
    (step : Step w k cfg c input d effects) (notFlush : input ≠ .flush)
    (wire : effects.any Effect.isWire = true) : c.outgoing.any Effect.isWire = false := by
  cases step
  case receive reads _ _ => rw [reads.2.2]; rfl
  case flush => exact absurd rfl notFlush
  case transportFailure =>
    split at wire <;> simp [Effect.isWire] at wire
  all_goals first
    | (simp [Effect.isWire] at wire; done)
    | exact (‹Abort _ _ _ _ _ _ _›).alert_nothing_held wire
    | (rw [‹c.outgoing = []›]; rfl)

/-- A failed endpoint holds nothing: every step into a failed state either
starts failed with nothing held or erases. -/
theorem Step.quiet_when_failed {c d : State} {input : Input} {effects : List Effect}
    (step : Step w k cfg c input d effects) (quiet : c.failed = true → c.outgoing = [])
    (failed : d.failed = true) : d.outgoing = [] := by
  cases step with
  | receive _ _ _ _ _ _ reads _ received =>
    rcases OutgoingKept.receiveRecord received with same | none
    · rw [same, reads.2.2]
    · exact none
  | send sent m phase _ running _ _ _ _ _ _ chunks _ _ _ _ emit =>
    have ok := emit.preserve (fun s => s.failed = false) (fun _ _ h => h)
      (by rw [commit_failed, (chunks.sameView).failed, running])
    rw [ok] at failed; cases failed
  | sendFlight planned sent _ _ _ running _ _ flight _ _ _ _ _ emit =>
    have ok := emit.preserve (fun s => s.failed = false) (fun _ _ h => h)
      (show (sentFlight c planned sent).failed = false by
        change planned.failed = false; rw [flight.failed, running])
    rw [ok] at failed; cases failed
  | flush _ _ running _ _ => exact absurd (failed.symm.trans running) (by decide)
  | _ =>
    first
      | rfl
      | exact (‹Abort _ _ _ _ _ _ _›).erased ▸ rfl
      | exact quiet failed
      | (have s := (‹SendRecord _ _ _ _ _ _ _ _›).same
         unfold SameButWrite at s
         rw [s]
         exact ‹c.outgoing = []›)

/-- Every reachable endpoint that has failed holds nothing. -/
theorem reachable_failed_quiet {e : Endpoint} (reach : Reachable w k cfg e) :
    e.connection.failed = true → e.connection.outgoing = [] := by
  induction reach with
  | initial => intro h; cases h
  | step _ transition ih =>
    cases transition with
    | input _ _ _ _ _ step _ => exact step.quiet_when_failed ih
    | drain => exact ih
    | empty => exact ih

/-! ## The wire is a prefix of what was sealed -/

/-- The records sealed and not yet sent: the wire effects of the output
queue, then those held for `.flush`, in sealing order. -/
def Endpoint.pipeline (e : Endpoint) : List Effect :=
  (e.output ++ e.connection.outgoing).filter Effect.isWire

/-- The record a drain hands the caller, if it handed one. -/
def Observation.wires : Observation → List Effect
  | .output (some effect) => [effect].filter Effect.isWire
  | _ => []

theorem filter_wire_of_any {xs : List Effect} (none : xs.any Effect.isWire = false) :
    xs.filter Effect.isWire = [] := by
  rw [List.filter_eq_nil_iff]
  intro x member wire
  have : xs.any Effect.isWire = true := List.any_eq_true.mpr ⟨x, member, wire⟩
  rw [none] at this
  cases this

/-- A fresh failure that sends nothing, or a step whose held records stay
ahead of everything it seals. -/
def StepPipeline (c d : State) (effects : List Effect) : Prop :=
  (c.failed = false ∧ d.failed = true ∧ effects.any Effect.isWire = false ∧ d.outgoing = []) ∨
  c.outgoing.filter Effect.isWire <+: (effects ++ d.outgoing).filter Effect.isWire

theorem StepPipeline.nothing_held {c d : State} {effects : List Effect}
    (nothing : c.outgoing.filter Effect.isWire = []) : StepPipeline c d effects := by
  right; rw [nothing]; exact List.nil_prefix

theorem StepPipeline.of_outgoing {c d : State} {effects : List Effect}
    (nothing : c.outgoing = []) : StepPipeline c d effects :=
  .nothing_held (by rw [nothing]; rfl)

theorem StepPipeline.kept {c d : State} (same : d.outgoing = c.outgoing) :
    StepPipeline c d [] := by
  right; rw [same]; exact List.prefix_refl _

theorem StepPipeline.abort {c d : State} {a : UInt8} {effects : List Effect}
    (running : c.failed = false) (abort : Abort w k cfg c a d effects) :
    StepPipeline c d effects := by
  cases wire : effects.any Effect.isWire
  · left
    rw [abort.erased]
    exact ⟨running, rfl, wire, rfl⟩
  · exact .nothing_held (filter_wire_of_any (abort.alert_nothing_held wire))

/-- Every step, from a state that holds nothing once failed, either fails
fresh and sends nothing, or keeps the records it held ahead of everything
it seals (a flush releases the oldest of them). -/
theorem Step.pipeline {c d : State} {input : Input} {effects : List Effect}
    (step : Step w k cfg c input d effects) (quiet : c.failed = true → c.outgoing = []) :
    StepPipeline c d effects := by
  cases step
  case receive reads _ _ => exact .of_outgoing reads.2.2
  case malformedRecord reads _ _ => exact .of_outgoing reads.2.2
  case ignored => right; simp
  case abortNegotiation running _ abort => exact .abort running abort
  case invalidSelectedBinder running _ _ _ _ _ _ _ _ abort => exact .abort running abort
  case invalidSelectedBinderFlight running _ _ _ _ _ _ _ _ abort => exact .abort running abort
  case internalFailure running abort => exact .abort running abort
  case share => exact .kept rfl
  case tick => exact .kept rfl
  case cleanEnd => right; simp
  case exporter => right; simp [Effect.isWire]
  case earlyExporter => right; simp [Effect.isWire]
  case truncatedEnd running => left; exact ⟨running, rfl, rfl, rfl⟩
  case transportFailure =>
    by_cases failed : c.failed = true
    · exact .of_outgoing (quiet failed)
    · left
      simp only [Bool.not_eq_true] at failed
      refine ⟨failed, rfl, ?_, rfl⟩
      simp only [failed]
      split <;> simp [Effect.isWire]
  case flush =>
    rename_i held
    right; simp [held]
  all_goals exact .of_outgoing ‹c.outgoing = []›

/-- Decision 5, at the interface. With `pipeline e` the records sealed and
not yet sent, every transition from an endpoint that holds nothing once
failed either keeps the old pipeline a prefix of what it hands the caller
followed by the new pipeline (a drain moves the oldest record across, an
input appends), or is a fresh failure that sends no record, after which
nothing is sealed and unsent. So the wire is always a prefix of what was
sealed, in sealing order, and an alert is on it only after every record
sealed before it (RFC 8446 sections 5.3 and 6.2). -/
theorem Transition.pipeline {e e' : Endpoint} {a : Action} {o : Observation}
    (t : Transition w k cfg e a o e')
    (quiet : e.connection.failed = true → e.connection.outgoing = []) :
    (e.connection.failed = false ∧ e'.connection.failed = true ∧ o.wires = [] ∧
      e'.pipeline = []) ∨
    e.pipeline <+: o.wires ++ e'.pipeline := by
  cases t with
  | drain c effect rest =>
    right
    simp [Endpoint.pipeline, Observation.wires, List.filter_cons]
    split <;> simp
  | empty c => right; simp [Endpoint.pipeline, Observation.wires]
  | input c d pending effects value step _ =>
    have dquiet := step.quiet_when_failed quiet
    simp only [Endpoint.pipeline, Observation.wires, List.nil_append]
    unfold queueAfter
    by_cases fresh : d.failed = true ∧ c.failed = false
    · simp only [show (d.failed && !c.failed) = true by simp [fresh.1, fresh.2], ↓reduceIte]
      rw [dquiet fresh.1, List.append_nil]
      cases wire : effects.any Effect.isWire
      · left
        refine ⟨fresh.2, fresh.1, by simp, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact filter_wire_of_any wire
      · right
        have nothing := filter_wire_of_any (step.wire_nothing_held (by
          rintro rfl; cases step; simp_all) wire)
        simp [List.filter_append, nothing, List.filter_filter, List.prefix_append]
    · have stale : (d.failed && !c.failed) = false := by
        cases hd : d.failed <;> cases hc : c.failed <;> simp_all
      simp only [stale, Bool.false_eq_true, ↓reduceIte]
      rcases step.pipeline quiet with ⟨running, failed, _, _⟩ | prefix_
      · exact absurd ⟨failed, running⟩ fresh
      · right
        simp only [List.filter_append, List.append_assoc]
        exact (List.prefix_append_right_inj _).mpr (by simpa [List.filter_append] using prefix_)

/-- `Transition.pipeline` on every reachable endpoint. -/
theorem reachable_pipeline {e e' : Endpoint} {a : Action} {o : Observation}
    (reach : Reachable w k cfg e) (t : Transition w k cfg e a o e') :
    (e.connection.failed = false ∧ e'.connection.failed = true ∧ o.wires = [] ∧
      e'.pipeline = []) ∨
    e.pipeline <+: o.wires ++ e'.pipeline :=
  t.pipeline (reachable_failed_quiet reach)

/-! ## Decision 12: a record step's fatal alert is always sent -/

/-- A state a record is read from, or one inside that read: the room
invariant, not failed, the write side open, nothing held. -/
def ReadReady (k : Crypto) (cfg : Config) (c : State) : Prop :=
  RoomAll k cfg c ∧ c.failed = false ∧ c.writeClosed = false ∧ c.outgoing = []

/-- How a record step fails: the peer's fatal alert was delivered, or the
endpoint sealed its own alert under the alert key of the state it failed in,
after the notifications of the messages it accepted first. -/
def ReadFailure (w : Codec) (k : Crypto) (cfg : Config) (effects : List Effect) : Prop :=
  (∃ a, a ≠ 0 ∧ a ≠ 90 ∧ effects = [.peerAlert a, .log a, .failed a, .closeWrite]) ∨
  ∃ pre a c sealed wire, SendRecord w k cfg c 21 (Tls.alertG.enc ⟨2, a⟩) sealed wire ∧
    effects = pre ++ [.wire wire, .log a, .failed a, .closeWrite]

/-- An abort from a ready state seals its alert. -/
theorem ReadReady.abort (supported : Supported w k cfg) {c d : State} {a : UInt8}
    {effects : List Effect} (ready : ReadReady k cfg c) (abort : Abort w k cfg c a d effects) :
    ∃ sealed wire, SendRecord w k cfg { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩)
      sealed wire ∧ effects = [.wire wire, .log a, .failed a, .closeWrite] := by
  rcases ready.1.abort_cases supported ready.2.1 ready.2.2.1 abort with
    ⟨_, sealed, wire, record, shape⟩ | ⟨held, _⟩
  · exact ⟨sealed, wire, record, shape⟩
  · rw [ready.2.2.2] at held; cases held

theorem ReadReady.abort_failure (supported : Supported w k cfg) {c d : State} {a : UInt8}
    {effects : List Effect} (ready : ReadReady k cfg c) (abort : Abort w k cfg c a d effects) :
    ReadFailure w k cfg effects := by
  obtain ⟨sealed, wire, record, shape⟩ := ready.abort supported abort
  exact Or.inr ⟨[], a, _, sealed, wire, record, shape⟩

theorem ReadReady.commit (supported : Supported w k cfg) {c : State} {m : Body} {p : Phase}
    (ready : ReadReady k cfg c) (order : nextPhase w c cfg.side.peer m = some p)
    (checked : Good (handshakeChecks w k cfg c cfg.side.peer m)) :
    ReadReady k cfg (commitMessage w k cfg c cfg.side.peer m p) :=
  ⟨ready.1.commit supported order checked (fun own => absurd own (Side.peer_ne _))
      (suiteFacts_peer ready.1.2.2 order checked),
    by rw [commit_failed]; exact ready.2.1, by rw [commit_writeClosed]; exact ready.2.2.1,
    by rw [commitMessage_outgoing]; exact ready.2.2.2⟩

theorem ReadReady.bumpRead {c : State} (ready : ReadReady k cfg c) :
    ReadReady k cfg (TlsEngine.bumpRead cfg { c with earlySkipEnded := true }) := by
  have hs : RoomAll k cfg { c with earlySkipEnded := true } := ready.1
  refine ⟨hs.bumpRead, ?_⟩
  unfold TlsEngine.bumpRead
  split <;> exact ready.2

theorem Consume.readFailure (supported : Supported w k cfg) {c d : State} {bytes : Bytes}
    {effects : List Effect} {work : Nat} (consumed : Consume w k cfg c bytes d effects work) :
    ReadReady k cfg c → d.failed = true →
    ∃ pre a c' sealed wire, SendRecord w k cfg c' 21 (Tls.alertG.enc ⟨2, a⟩) sealed wire ∧
      effects = pre ++ [.wire wire, .log a, .failed a, .closeWrite] := by
  induction consumed with
  | empty c => intro ready fails; simp [ready.2.1] at fails
  | «prefix» c => intro ready fails; simp [ready.2.1] at fails
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    intro ready fails
    cases received with
    | accept _ order checked _ =>
      obtain ⟨pre, a, c', sealed, wire, record, rfl⟩ := ih (ready.commit supported order checked) fails
      exact ⟨_, a, c', sealed, wire, record, (List.append_assoc _ _ _).symm⟩
  | malformed => rename_i abort; intro ready _; exact abortWith ready abort
  | unknown => rename_i abort; intro ready _; exact abortWith ready abort
  | rejected => rename_i abort; intro ready _; exact abortWith ready abort
  | boundary => rename_i abort; intro ready _; exact abortWith ready abort
  | optional => rename_i abort; intro ready _; exact abortWith ready abort
where
  abortWith {c d : State} {a : UInt8} {effects : List Effect} (ready : ReadReady k cfg c)
      (abort : Abort w k cfg c a d effects) :
      ∃ pre a c' sealed wire, SendRecord w k cfg c' 21 (Tls.alertG.enc ⟨2, a⟩) sealed wire ∧
        effects = pre ++ [.wire wire, .log a, .failed a, .closeWrite] := by
    obtain ⟨sealed, wire, record, shape⟩ := ready.abort supported abort
    exact ⟨[], a, _, sealed, wire, record, shape⟩

theorem Deliver.readFailure (supported : Supported w k cfg) {c d : State} {kind : UInt8}
    {bytes : Bytes} {effects : List Effect} (ready : ReadReady k cfg c)
    (delivered : Deliver w k cfg c kind bytes d effects) (fails : d.failed = true) :
    ReadFailure w k cfg effects := by
  cases delivered with
  | handshake => rename_i consumed; exact Or.inr (consumed.readFailure supported ready fails)
  | fatal => exact Or.inl ⟨_, by assumption, by assumption, rfl⟩
  | rejected => rename_i abort; exact ready.abort_failure supported abort
  | canceledRejected => rename_i abort; exact ready.abort_failure supported abort
  | _ => simp [ready.2.1] at fails

theorem ReceiveRecord.readFailure (supported : Supported w k cfg) {c d : State}
    {r : TLSPlaintext} {effects : List Effect} (ready : ReadReady k cfg c)
    (received : ReceiveRecord w k cfg c r d effects) (fails : d.failed = true) :
    ReadFailure w k cfg effects := by
  cases received with
  | plain => rename_i delivered; exact delivered.readFailure supported ready fails
  | encrypted => rename_i delivered; exact delivered.readFailure supported ready.bumpRead fails
  | badHeader => rename_i abort; exact ready.abort_failure supported abort
  | badMac => rename_i abort; exact ready.abort_failure supported abort
  | badInner => rename_i abort; exact ready.abort_failure supported abort
  | skipExceeded => rename_i abort; exact ready.abort_failure supported abort
  | exhausted => rename_i abort; exact ready.abort_failure supported abort
  | ccs => simp [ready.2.1] at fails
  | skip => simp [ready.2.1] at fails

/-- Decision 12: a record step from a reachable endpoint that has not failed
and whose write side is open, and that fails the connection, either
delivered the peer's fatal alert or sealed its own alert record, under the
alert key of the state it failed in. It is never `Abort.held` (nothing is
held while a record is read) and never `Abort.exhausted` (the alert key has
a record left). RFC 8446 sections 5.3, 5.5 and 6.2. -/
theorem read_abort_wire {e : Endpoint} (supported : Supported w k cfg)
    (reach : Reachable w k cfg e) (running : e.connection.failed = false)
    (open_ : e.connection.writeClosed = false) {wire : Bytes} {d : State} {effects : List Effect}
    (step : Step w k cfg e.connection (.record wire) d effects) (fails : d.failed = true) :
    ReadFailure w k cfg effects := by
  have room := reachable_roomAll supported reach
  cases step with
  | receive =>
    rename_i reads _ received
    exact received.readFailure supported ⟨room, running, open_, reads.2.2⟩ fails
  | malformedRecord =>
    rename_i reads _ abort
    exact ReadReady.abort_failure supported ⟨room, running, open_, reads.2.2⟩ abort
  | ignored => rw [running] at fails; cases fails

/-- Decision 12: an endpoint that is not in the two windows of section 4.4.4
and 4.2.10 reaches, by drains and flushes alone, a state that reads: the same
connection with nothing held, where every record the transport hands over
has a step. No hypothesis beyond `Supported` and `Reachable`. -/
theorem read_enabled {e : Endpoint} (supported : Supported w k cfg) (reach : Reachable w k cfg e)
    (running : e.connection.failed = false)
    (flight : ¬ (cfg.side = .client ∧ e.connection.serverFinished = true ∧
      e.connection.clientFinished = false))
    (reply : ¬ (cfg.side = .server ∧ e.connection.phase = .answerHello)) :
    ∃ actions observations, Path w k cfg e actions observations
      ⟨{ e.connection with outgoing := [] }, []⟩ ∧
      (∀ a ∈ actions, a = .drain ∨ a = .input .flush) ∧
      ReadsRecords cfg { e.connection with outgoing := [] } ∧
      ∀ wire, ∃ d effects, Step w k cfg { e.connection with outgoing := [] } (.record wire) d effects := by
  obtain ⟨actions, observations, path, kinds⟩ := quiet_path supported running
  have reads : ReadsRecords cfg { e.connection with outgoing := [] } := ⟨flight, reply, rfl⟩
  refine ⟨actions, observations, path, kinds, reads, fun wire => ?_⟩
  have framing : CodecFraming w := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have aead : AeadServicesOk k := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact Step.record_exists framing aead (path.reachable reach).inv.1 (Or.inl reads) wire

#print axioms Abort.alert_nothing_held
#print axioms Step.wire_nothing_held
#print axioms Transition.pipeline
#print axioms reachable_pipeline
#print axioms read_abort_wire
#print axioms read_enabled

end TlsEngine
