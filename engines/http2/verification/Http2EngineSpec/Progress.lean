import Http2EngineSpec

/-!
# No deadlock

From every state of the HTTP/2 engine spec, and so from every reachable one,
the engine can make progress: each drain is accepted and removes the head of
its queue, so the three output queues empty in as many steps as they hold
entries; the clock then ticks; and an input whose effects fit is accepted.
No step here assumes anything about the peer or the application.
-/

namespace Http2Spec.Interface.Progress

/-- Whether the connection has failed, and its clock. -/
def clock (s : State) : Option ErrorCode × Nat := (s.engine.failure, s.engine.now)

/-- What a drain leaves besides its own queue: retained field fragments are
    dropped when no block is open, and content of failed streams is gone. -/
def settled (s : State) : State :=
  { s with
    fragments := if s.engine.block.isNone || s.engine.failure.isSome ||
      s.engine.transportClosed then {} else s.fragments
    content := s.content.change (fun id bytes => if (Lookup s.engine id).failed then [] else bytes) }

@[simp] theorem settled_content (s : State) (id : Nat) :
    (settled s).content id = if (Lookup s.engine id).failed then [] else s.content id := by
  apply Records.get_change
  intro _
  split <;> rfl

theorem drainWire_step (o : Options) (s : State) :
    admitted o s .drainWire = true ∧
    advance o s .drainWire =
      sweep { settled s with
        engine := stampWritten s s.engine, wire := s.wire.drop 1, prefaceDrained := true } := by
  refine ⟨by simp [admitted, Input.localSubmission], ?_⟩
  simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted,
    baseAdvance, contentAfter, enqueue, settled]
  have live : ¬ (s.engine.failure.isSome = true ∧ s.engine.failure = none) := by
    rintro ⟨failed, unfailed⟩
    simp [unfailed] at failed
  simp [live]
  rfl

theorem drainEvent_step (o : Options) (s : State) :
    admitted o s .drainEvent = true ∧
    advance o s .drainEvent = sweep { settled s with events := s.events.drop 1 } := by
  refine ⟨by simp [admitted, Input.localSubmission], ?_⟩
  simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted,
    baseAdvance, contentAfter, enqueue, settled]
  have live : ¬ (s.engine.failure.isSome = true ∧ s.engine.failure = none) := by
    rintro ⟨failed, unfailed⟩
    simp [unfailed] at failed
  have other : (Input.drainEvent == Input.drainWire) = false := by decide
  simp [live, other]

theorem drainFields_step (o : Options) (s : State) :
    admitted o s .drainFields = true ∧
    advance o s .drainFields =
      sweep { settled s with processFields := s.processFields.drop 1 } := by
  refine ⟨by simp [admitted, Input.localSubmission], ?_⟩
  simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted,
    baseAdvance, contentAfter, enqueue, settled]
  have live : ¬ (s.engine.failure.isSome = true ∧ s.engine.failure = none) := by
    rintro ⟨failed, unfailed⟩
    simp [unfailed] at failed
  have other : (Input.drainFields == Input.drainWire) = false := by decide
  simp [live, other]

/-- RFC 9113 section 6.5.3: a tick is always accepted on a failed
    connection, and on a live one when it stays inside the 64-bit clock
    (`clockMax`, owner decision 1). It queues nothing, and on a connection
    that has not failed it moves by the whole amount. -/
theorem tick_step (o : Options) (s : State) (ms : Nat)
    (room : s.engine.failure = none → s.engine.now + ms ≤ clockMax) :
    admitted o s (.tick ms) = true ∧
    (advance o s (.tick ms)).wire = s.wire ∧
    (advance o s (.tick ms)).events = s.events ∧
    (advance o s (.tick ms)).processFields = s.processFields ∧
    (s.engine.failure = none → (advance o s (.tick ms)).engine.now = s.engine.now + ms) := by
  by_cases live : s.engine.failure = none
  · have fits := room live
    refine ⟨by simp [admitted, Input.localSubmission, live, fits], ?_⟩
    simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted,
      baseAdvance, enqueue, Advance, live, emittedError, fits]
  · have failed : s.engine.failure.isSome = true := by
      cases h : s.engine.failure with
      | none => exact absurd h live
      | some _ => rfl
    refine ⟨by simp [admitted, Input.localSubmission, failed], ?_⟩
    simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted,
      baseAdvance, enqueue, Advance, live, failed, emittedError]

/-- Owner decision 1, fail closed: on a live connection, a tick that would
    carry the clock past `clockMax` is refused under every option set and
    changes nothing. -/
theorem tick_refused (o : Options) (s : State) (ms : Nat) (live : s.engine.failure = none)
    (past : clockMax < s.engine.now + ms) :
    admitted o s (.tick ms) = false ∧ advance o s (.tick ms) = s := by
  have out : Input.supported s (.tick ms) = false := by
    simp [Input.supported, live]; omega
  have no : admitted o s (.tick ms) = false := by simp only [admitted, out, Bool.false_and]
  exact ⟨no, by simp [advance, no]⟩

/-- Anything that steps as the spec says: an engine meeting its obligations
    at reachable states, or the spec transition itself at any state. -/
structure Stepper (σ : Type) where
  step : σ → Input → Bool × σ
  view : σ → State
  ok : σ → Prop
  submits : ∀ s i, ok s → Submission (view s) i (step s i).1 (view (step s i).2)
  keeps : ∀ s i, ok s → ok (step s i).2

namespace Stepper

variable {σ : Type} (m : Stepper σ)

def run (m : Stepper σ) (s : σ) : List Input → σ
  | [] => s
  | i :: is => run m (m.step s i).2 is

/-- Every input of the list is accepted when its turn comes. -/
def accepts (m : Stepper σ) (s : σ) : List Input → Prop
  | [] => True
  | i :: is => (m.step s i).1 = true ∧ accepts m (m.step s i).2 is

theorem run_append (s : σ) (a b : List Input) : m.run s (a ++ b) = m.run (m.run s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

theorem accepts_append (s : σ) (a b : List Input) :
    m.accepts s (a ++ b) ↔ m.accepts s a ∧ m.accepts (m.run s a) b := by
  induction a generalizing s with
  | nil => simp [accepts, run]
  | cons i is ih => simp [accepts, run, ih, and_assoc]

theorem ok_run (s : σ) (is : List Input) (h : m.ok s) : m.ok (m.run s is) := by
  induction is generalizing s with
  | nil => exact h
  | cons i is ih => exact ih _ (m.keeps s i h)

/-- A step whose result no receiver choice changes. -/
theorem fixed_step (s : σ) (i : Input) (h : m.ok s) (f : State → State)
    (fixed : ∀ o v, admitted o v i = true ∧ advance o v i = f v) :
    (m.step s i).1 = true ∧ m.view (m.step s i).2 = f (m.view s) := by
  obtain ⟨o, accepted, advanced⟩ := m.submits s i h
  exact ⟨accepted.symm.trans (fixed o _).1, advanced.symm.trans (fixed o _).2⟩

theorem run_drainWire (s : σ) (h : m.ok s) (n : Nat) :
    m.accepts s (List.replicate n .drainWire) ∧
    (m.view (m.run s (List.replicate n .drainWire))).wire = (m.view s).wire.drop n ∧
    (m.view (m.run s (List.replicate n .drainWire))).events = (m.view s).events ∧
    (m.view (m.run s (List.replicate n .drainWire))).processFields = (m.view s).processFields ∧
    clock (m.view (m.run s (List.replicate n .drainWire))) = clock (m.view s) := by
  induction n generalizing s with
  | zero => simp [accepts, run]
  | succ n ih =>
    have one := m.fixed_step s .drainWire h _ (fun o v => drainWire_step o v)
    have rest := ih (m.step s .drainWire).2 (m.keeps s _ h)
    simp only [List.replicate_succ, accepts, run]
    refine ⟨⟨one.1, rest.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [rest.2.1, one.2]; simp
    · rw [rest.2.2.1, one.2]; rfl
    · rw [rest.2.2.2.1, one.2]; rfl
    · rw [rest.2.2.2.2, one.2]; rfl

theorem run_drainEvent (s : σ) (h : m.ok s) (n : Nat) :
    m.accepts s (List.replicate n .drainEvent) ∧
    (m.view (m.run s (List.replicate n .drainEvent))).wire = (m.view s).wire ∧
    (m.view (m.run s (List.replicate n .drainEvent))).events = (m.view s).events.drop n ∧
    (m.view (m.run s (List.replicate n .drainEvent))).processFields = (m.view s).processFields ∧
    clock (m.view (m.run s (List.replicate n .drainEvent))) = clock (m.view s) := by
  induction n generalizing s with
  | zero => simp [accepts, run]
  | succ n ih =>
    have one := m.fixed_step s .drainEvent h _ (fun o v => drainEvent_step o v)
    have rest := ih (m.step s .drainEvent).2 (m.keeps s _ h)
    simp only [List.replicate_succ, accepts, run]
    refine ⟨⟨one.1, rest.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [rest.2.1, one.2]; rfl
    · rw [rest.2.2.1, one.2]; simp
    · rw [rest.2.2.2.1, one.2]; rfl
    · rw [rest.2.2.2.2, one.2]; rfl

theorem run_drainFields (s : σ) (h : m.ok s) (n : Nat) :
    m.accepts s (List.replicate n .drainFields) ∧
    (m.view (m.run s (List.replicate n .drainFields))).wire = (m.view s).wire ∧
    (m.view (m.run s (List.replicate n .drainFields))).events = (m.view s).events ∧
    (m.view (m.run s (List.replicate n .drainFields))).processFields =
      (m.view s).processFields.drop n ∧
    clock (m.view (m.run s (List.replicate n .drainFields))) = clock (m.view s) := by
  induction n generalizing s with
  | zero => simp [accepts, run]
  | succ n ih =>
    have one := m.fixed_step s .drainFields h _ (fun o v => drainFields_step o v)
    have rest := ih (m.step s .drainFields).2 (m.keeps s _ h)
    simp only [List.replicate_succ, accepts, run]
    refine ⟨⟨one.1, rest.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [rest.2.1, one.2]; rfl
    · rw [rest.2.2.1, one.2]; rfl
    · rw [rest.2.2.2.1, one.2]; simp
    · rw [rest.2.2.2.2, one.2]; rfl

end Stepper

/-- One drain for every queued transmission, notice and completed field block. -/
def drains (s : State) : List Input :=
  List.replicate s.wire.length .drainWire ++ List.replicate s.events.length .drainEvent ++
    List.replicate s.processFields.length .drainFields

/-- Every drain is accepted and the three queues end empty, with the
    connection's failure state and clock untouched. -/
theorem Stepper.drain_all {σ : Type} (m : Stepper σ) (s : σ) (h : m.ok s) :
    m.accepts s (drains (m.view s)) ∧
    (m.view (m.run s (drains (m.view s)))).wire = [] ∧
    (m.view (m.run s (drains (m.view s)))).events = [] ∧
    (m.view (m.run s (drains (m.view s)))).processFields = [] ∧
    clock (m.view (m.run s (drains (m.view s)))) = clock (m.view s) := by
  have w := m.run_drainWire s h (m.view s).wire.length
  have hw := m.ok_run s (List.replicate (m.view s).wire.length .drainWire) h
  have e := m.run_drainEvent _ hw (m.view s).events.length
  have he := m.ok_run _ (List.replicate (m.view s).events.length .drainEvent) hw
  have f := m.run_drainFields _ he (m.view s).processFields.length
  simp only [drains, Stepper.run_append, Stepper.accepts_append]
  refine ⟨⟨⟨w.1, e.1⟩, f.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [f.2.1, e.2.1, w.2.1]; simp
  · rw [f.2.2.1, e.2.2.1, w.2.2.1]; simp
  · rw [f.2.2.2.1, e.2.2.2.1, w.2.2.2.1]; simp
  · rw [f.2.2.2.2, e.2.2.2.2, w.2.2.2.2]

/-- Drain everything, then tick: every step is accepted, the queues end
    empty, and a connection that has not failed has its clock moved by the
    whole tick. Nothing is assumed about what the queues held or about any
    later input fitting. -/
theorem Stepper.drain_then_tick {σ : Type} (m : Stepper σ) (s : σ) (h : m.ok s) (ms : Nat)
    (room : (m.view s).engine.failure = none → (m.view s).engine.now + ms ≤ clockMax) :
    m.accepts s (drains (m.view s) ++ [.tick ms]) ∧
    (m.view (m.run s (drains (m.view s) ++ [.tick ms]))).wire = [] ∧
    (m.view (m.run s (drains (m.view s) ++ [.tick ms]))).events = [] ∧
    (m.view (m.run s (drains (m.view s) ++ [.tick ms]))).processFields = [] ∧
    ((m.view s).engine.failure = none →
      (m.view (m.run s (drains (m.view s) ++ [.tick ms]))).engine.now =
        (m.view s).engine.now + ms) := by
  have d := m.drain_all s h
  have hd := m.ok_run s (drains (m.view s)) h
  obtain ⟨o, accepted, advanced⟩ := m.submits (m.run s (drains (m.view s))) (.tick ms) hd
  have same := d.2.2.2.2
  simp only [clock, Prod.mk.injEq] at same
  have t := tick_step o (m.view (m.run s (drains (m.view s)))) ms
    (by rw [same.1, same.2]; exact room)
  simp only [Stepper.run_append, Stepper.accepts_append, Stepper.accepts, Stepper.run, and_true]
  refine ⟨⟨d.1, accepted.symm.trans t.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [← advanced, t.2.1, d.2.1]
  · rw [← advanced, t.2.2.1, d.2.2.1]
  · rw [← advanced, t.2.2.2.1, d.2.2.2.1]
  · intro live
    rw [← advanced, t.2.2.2.2 (by rw [same.1]; exact live), same.2]

/-- The spec transition itself, under any fixed receiver options, at any state. -/
noncomputable def specStepper (o : Options) : Stepper State where
  step s i := (admitted o s i, advance o s i)
  view s := s
  ok _ := True
  submits _ _ _ := ⟨o, rfl, rfl⟩
  keeps _ _ _ := trivial

/-- An engine that meets its obligations, at the states it reaches. -/
def engineStepper {σ : Type} (e : Engine σ) (h : Obligations e) (cfg : Config) : Stepper σ where
  step := e.step
  view := e.view
  ok := e.Reachable cfg
  submits s i reachable := h.step cfg s i reachable
  keeps s i reachable := .step s i reachable

theorem engineStepper_run {σ : Type} (e : Engine σ) (h : Obligations e) (cfg : Config)
    (s : σ) (is : List Input) : (engineStepper e h cfg).run s is = e.run s is := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

/-- No deadlock, for the spec: from any state at all, draining and then
    ticking inside the 64-bit clock is accepted step by step. -/
theorem drain_then_tick (o : Options) (s : State) (ms : Nat)
    (room : s.engine.failure = none → s.engine.now + ms ≤ clockMax) :
    (specStepper o).accepts s (drains s ++ [.tick ms]) ∧
    ((specStepper o).run s (drains s ++ [.tick ms])).wire = [] ∧
    ((specStepper o).run s (drains s ++ [.tick ms])).events = [] ∧
    ((specStepper o).run s (drains s ++ [.tick ms])).processFields = [] ∧
    (s.engine.failure = none →
      ((specStepper o).run s (drains s ++ [.tick ms])).engine.now = s.engine.now + ms) :=
  (specStepper o).drain_then_tick s trivial ms room

/-- No deadlock, for every engine that meets the obligations: from any
    reachable state it accepts one drain per queued item and then the tick,
    ends with nothing queued, and a live connection's clock has moved. -/
theorem reachable_drain_then_tick {σ : Type} (e : Engine σ) (h : Obligations e) (cfg : Config)
    (s : σ) (reachable : e.Reachable cfg s) (ms : Nat)
    (room : (e.view s).engine.failure = none → (e.view s).engine.now + ms ≤ clockMax) :
    (engineStepper e h cfg).accepts s (drains (e.view s) ++ [.tick ms]) ∧
    (e.view (e.run s (drains (e.view s) ++ [.tick ms]))).wire = [] ∧
    (e.view (e.run s (drains (e.view s) ++ [.tick ms]))).events = [] ∧
    (e.view (e.run s (drains (e.view s) ++ [.tick ms]))).processFields = [] ∧
    ((e.view s).engine.failure = none →
      (e.view (e.run s (drains (e.view s) ++ [.tick ms]))).engine.now =
        (e.view s).engine.now + ms) := by
  have r := (engineStepper e h cfg).drain_then_tick s reachable ms room
  rw [engineStepper_run] at r
  exact r

/-- Storage and protocol readiness jointly permit a local submission.
    A storage-only promise was false for flow-starved DATA. -/
theorem ready_fitting_accepted (o : Options) (s : State) (i : Input)
    (inside : i.supported s = true) (ready : localReady o s i = true)
    (fit : fits s (proposed o s i) = true) : admitted o s i = true := by
  simp only [admitted, inside, ready, fit, Bool.and_self, Bool.or_true]

/-- Inputs that are not local calls are never refused: received frames,
    reader errors, the clock inside its 64 bits, timers, transport loss,
    drains and retirement. -/
theorem other_accepted (o : Options) (s : State) (i : Input)
    (inside : i.supported s = true)
    (other : i.localSubmission = false) : admitted o s i = true :=
  admitted_of_not_local o s i inside other

/-- A drained live connection that is within its budgets accepts a PING: one
    descriptor, no new stream record, no field fragment. -/
theorem drained_ping_with_byte_room (o : Options) (s : State) (bytes : Bytes)
    (drained : outputWork s = 0) (room : 1 ≤ s.outputLimit)
    (byteRoom : 8 ≤ s.outputByteLimit)
    (within : fits s s = true) (eight : bytes.length = 8)
    (live : s.engine.failure = none) (open_ : s.engine.transportClosed = false) :
    admitted o s (.ping bytes) = true ∧
    (advance o s (.ping bytes)).wire = [.frame (.ping false bytes)] := by
  have empty : s.wire = [] ∧ s.events = [] ∧ s.processFields = [] := by
    simp only [outputWork, Nat.add_eq_zero_iff, List.length_eq_zero_iff] at drained
    exact ⟨drained.1.1, drained.1.2, drained.2⟩
  have sent := (ping_sent_outstanding (ch := {}) s.engine (pingKey bytes)).2
  have kernel : Advance {} s.engine (.frame .send 0 (.ping (pingKey bytes))) =
      HandleFrame {} s.engine .send 0 (.ping (pingKey bytes)) := by
    simp [Advance, live, open_, Assemble]
  have same : stored (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2 =
      stored s.engine := by
    simp [HandleFrame, Ignored, FrameError, AcceptFrame, MaxWindow, stored]
  have result : attempted o s (.ping bytes) =
      { s with
        engine := (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2
        wire := [.frame (.ping false bytes)]
        fragments := if (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2.block.isNone ||
          false || false then {} else s.fragments
        content := s.content.change (fun id data =>
          if (Lookup (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2 id).failed
          then [] else data) } := by
    simp [attempted, baseAdvance, contentAfter, eight, kernel, enqueue, empty.1, empty.2.1, empty.2.2,
      HandleFrame, Ignored, FrameError, AcceptFrame, MaxWindow, transmission, live, open_,
      emittedError, replaceError, CarriesFields]
  have fit : fits s (proposed o s (.ping bytes)) = true := by
    simp only [proposed, Input.peerDriven, Bool.false_and, Bool.false_eq_true, ↓reduceIte, result]
    have descriptor := fits_descriptors s s within
    have resources := fits_resources s s within
    simp only [descriptorsFit, Bool.and_eq_true, decide_eq_true_eq] at descriptor
    simp only [fits, Bool.and_eq_true]
    constructor
    · simp only [descriptorsFit, outputWork, same, empty.2.1, empty.2.2, List.length_cons, List.length_nil,
      Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨by omega, descriptor.1.1.2⟩, ?_⟩, ?_⟩
      · split
        · simp
        · exact descriptor.1.2
      · split
        · simp
        · exact descriptor.2
    · simp only [resourceFits, Bool.and_eq_true, decide_eq_true_eq] at resources ⊢
      constructor
      · simpa [queuedBytes, transmissionBytes, Http2.Frame.payload, empty.2.1, empty.2.2,
          eight] using byteRoom
      · have smaller := contentBytes_le s
          { s with
            engine := (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2
            wire := [.frame (.ping false bytes)]
            fragments := if (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2.block.isNone ||
              false || false then {} else s.fragments
            content := s.content.change (fun id data =>
              if (Lookup (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2 id).failed
              then [] else data) }
          (by simp [HandleFrame, Ignored, FrameError, AcceptFrame, MaxWindow])
          (by simp [HandleFrame, Ignored, FrameError, AcceptFrame, MaxWindow])
          (by
            intro id
            dsimp only
            rw [Records.get_change _ _ id (by intro _; split <;> rfl)]
            split <;> simp)
        have sameWindow :
            (HandleFrame {} s.engine .send 0 (.ping (pingKey bytes))).2.recvWindow =
              s.engine.recvWindow := by
          simp [HandleFrame, Ignored, FrameError, AcceptFrame, MaxWindow]
        unfold receiveReservation at resources ⊢
        simp only [sameWindow]
        omega
  have ready : localReady o s (.ping bytes) = true := by
    simp [localReady, baseAdvance, eight, kernel, enqueue, HandleFrame, Ignored,
      FrameError, AcceptFrame, MaxWindow, transmission, live, open_, CarriesFields]
  have accepted := ready_fitting_accepted o s _ rfl ready fit
  refine ⟨accepted, ?_⟩
  simp only [advance, accepted, ↓reduceIte, proposed, Input.peerDriven,
    Bool.false_and, Bool.false_eq_true, result, sweep_wire]

/-- A budget of one descriptor is accepted by the constructor, but a graceful
    finish that still owes its own GOAWAY queues two (RFC 9113 section 6.8:
    GOAWAY, then the transport close). With nothing queued at all it is
    refused, and it will be refused every time: the only ways out are a
    connection error or transport loss. A configuration needs room for the
    largest single command. -/
theorem one_descriptor_never_finishes :
    let s : State := {
      engine := { role := .client, prefaceReceived := true, goawayReceived := some 0 }
      outputLimit := 1 }
    outputWork s = 0 ∧ admitted {} s .finish = false ∧ advance {} s .finish = s ∧
      (attempted {} s .finish).wire =
        [.frame (.goaway 0 .noError []), .closeTransport] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms drained_ping_with_byte_room
#print axioms one_descriptor_never_finishes
#print axioms drain_then_tick
#print axioms reachable_drain_then_tick
#print axioms ready_fitting_accepted
#print axioms other_accepted

end Http2Spec.Interface.Progress
