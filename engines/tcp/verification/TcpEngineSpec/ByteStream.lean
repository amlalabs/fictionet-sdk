import TcpEngineSpec.Progress

/-!
TCP's application write carries the shared immutable owner. Admission is
against the local send buffer, not the peer window. The semantic TCB still
describes queued bytes with lists; these facts do not certify an owner store
or the full ByteStream.Service provider refinement.
-/

namespace TcpSpec.Owned

set_option pp.structureInstances false

abbrev Range := _root_.ByteStream.Service.Range
abbrev Limits := _root_.ByteStream.Ownership.Limits

/-- Item-independent space for the largest permitted range. TCP's urgent
flag remains a TCP-specific option; ordinary stream writes set it false. -/
def writeRoom (limits : Limits) (t : Tcb) : Prop :=
  writable t.state = true ∧ t.closeQueued = false ∧
    t.unsent.length + (t.sndNext - t.sndUna).toNat + limits.segment ≤ t.sendCapacity

def queued (t : Tcb) (span : Range) (urgent : Bool) : Tcb :=
  { t with
    unsent := t.unsent ++ span.bytes
    sndUp := if urgent then some (t.sndNext + t.unsent.length + span.bytes.length) else t.sndUp }

/-- Room and the agreed range bounds justify immediate admission. There
is no request, grant, incarnation or peer-window premise. -/
theorem core_write_taken {limits : Limits} {t : Tcb} {span : Range}
    (room : writeRoom limits t) (valid : span.footprint.Fits limits)
    (choice : Choice) (urgent : Bool) :
    stepCore t choice (.write span urgent) = (queued t span urgent, [.queued], false) := by
  obtain ⟨live, unsealed, space⟩ := room
  have phase : t.state ≠ .listen ∧ t.state ≠ .pending := by
    cases h : t.state <;> simp_all [writable]
  have positive : 0 < span.bytes.length := valid.1
  have nonempty : span.bytes ≠ [] := by intro empty; simp [empty] at positive
  have capacity : t.unsent.length + (t.sndNext - t.sndUna).toNat + span.bytes.length ≤ t.sendCapacity := by
    have segment : span.bytes.length ≤ limits.segment := valid.2.1
    omega
  simp [stepCore, phase.1, phase.2, live, unsealed, nonempty, capacity, queued]

/-- A write queues bytes without transmitting them. It preserves sequence
and receive state, and the timer bookkeeping cannot turn acceptance into
an error or an unsolicited writable grant. -/
theorem step_write_taken {limits : Limits} {t : Tcb} {span : Range}
    (room : writeRoom limits t) (valid : span.footprint.Fits limits)
    (choice : Choice) (urgent : Bool) :
    (step t choice t.now (.write span urgent)).1.unsent = t.unsent ++ span.bytes ∧
      (step t choice t.now (.write span urgent)).1.sndNext = t.sndNext ∧
      (step t choice t.now (.write span urgent)).1.sndUna = t.sndUna ∧
      (step t choice t.now (.write span urgent)).1.sendCapacity = t.sendCapacity ∧
      (step t choice t.now (.write span urgent)).1.state = t.state ∧
      (step t choice t.now (.write span urgent)).1.batchPending = t.batchPending ∧
      (step t choice t.now (.write span urgent)).1.deferredSegments = t.deferredSegments ∧
      (step t choice t.now (.write span urgent)).2 = [.queued] := by
  have noResend : resent t (queued t span urgent) = false := by
    cases h : t.outstanding <;> simp [resent, queued, h]
  have transition : step t choice t.now (.write span urgent) =
      finalize t choice false (queued t span urgent) [.queued] := by
    simp only [step, advance, max_self, quietBlocked, Bool.false_eq_true, ite_false]
    rw [core_write_taken room valid]
  rw [transition]
  unfold finalize
  simp only [noResend, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
  simp [finishEffects, queued, bareAck]

/-- The exact byte-buffer bound survives admission; an accepted write
does not need peer receive-window credit until dispatch. -/
theorem write_buffer_bound {limits : Limits} {t : Tcb} {span : Range}
    (room : writeRoom limits t) (valid : span.footprint.Fits limits)
    (choice : Choice) (urgent : Bool) :
    let next := (step t choice t.now (.write span urgent)).1
    next.unsent.length + (next.sndNext - next.sndUna).toNat ≤ next.sendCapacity := by
  have taken := step_write_taken room valid choice urgent
  dsimp only
  rw [taken.1, taken.2.1, taken.2.2.1, taken.2.2.2.1, List.length_append]
  have space := room.2.2
  have segment : span.bytes.length ≤ limits.segment := valid.2.1
  omega

#print axioms core_write_taken
#print axioms step_write_taken
#print axioms write_buffer_bound

/-- The public engine also reserves the result slot and completes pending
receive batches before taking an application write. -/
def engineWriteRoom (limits : Limits) (engine : Engine) : Prop :=
  writeRoom limits engine.tcb ∧ engine.Fits ∧
    engine.tcb.batchPending = false ∧ engine.userQueue.length < engine.userCapacity

theorem write_output_fits {limits : Limits} {engine : Engine} {span : Range}
    (room : engineWriteRoom limits engine) (valid : span.footprint.Fits limits)
    (choice : Choice) (urgent : Bool) :
    (enqueue engine (step engine.tcb choice engine.tcb.now (.write span urgent))).Fits := by
  have taken := step_write_taken room.1 valid choice urgent
  have tcb := enqueue_tcb_sameState engine _ taken.2.2.2.2.1
  have lengths := enqueue_lengths engine (step engine.tcb choice engine.tcb.now (.write span urgent))
  have capacities := enqueue_capacity engine (step engine.tcb choice engine.tcb.now (.write span urgent))
  rw [taken.2.2.2.2.2.2.2] at lengths
  simp only [ipCount, userCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Effect.toIp, Bool.false_eq_true, ite_false, Nat.add_zero] at lengths
  unfold Engine.Fits
  rw [tcb, taken.2.2.2.2.2.1, taken.2.2.2.2.2.2.1, lengths.1, lengths.2,
    capacities.1, capacities.2.1, capacities.2.2]
  have previous := room.2.1
  have output := room.2.2.2
  exact ⟨previous.1, by omega⟩

/-- The owned write uses the existing public EngineStep, including its
allowed-choice, reception-batch and output-capacity rules. -/
theorem public_write_taken {limits : Limits} {engine : Engine} {span : Range}
    (room : engineWriteRoom limits engine) (valid : span.footprint.Fits limits)
    (source : IssSource) (choice : Choice) (allowed : Allowed engine.tcb choice) (urgent : Bool) :
    ∃ next, EngineStep source engine (.event (.write span urgent)) .none next ∧
      next.tcb.unsent = engine.tcb.unsent ++ span.bytes ∧
      next.tcb.unsent.length + (next.tcb.sndNext - next.tcb.sndUna).toNat ≤ next.tcb.sendCapacity ∧
      next.userQueue = engine.userQueue ++ [.queued] := by
  let result := step engine.tcb choice engine.tcb.now (.write span urgent)
  have taken := step_write_taken room.1 valid choice urgent
  have tcb := enqueue_tcb_sameState engine result taken.2.2.2.2.1
  refine ⟨enqueue engine result, .event engine _ choice allowed (by trivial)
    (.inl (.inl room.2.2.1)) (write_output_fits room valid choice urgent), ?_, ?_, ?_⟩
  · rw [tcb]; exact taken.1
  · rw [tcb]; exact write_buffer_bound room.1 valid choice urgent
  · have effects : result.2 = [.queued] := taken.2.2.2.2.2.2.2
    have same : result.1.state = engine.tcb.state := taken.2.2.2.2.1
    have noRestore : ¬ (engine.tcb.state = .synReceived ∧ result.1.state = .listen) := by
      rw [same]
      simp_all
    unfold enqueue
    simp only [noRestore, ite_false, effects, List.foldl_cons, List.foldl_nil]

/-- Even when the peer advertises a zero receive window, local Room
continues to admit a write. Dispatch and persist handle that peer limit. -/
theorem zero_window_write {limits : Limits} {engine : Engine} {span : Range}
    (room : engineWriteRoom limits engine) (valid : span.footprint.Fits limits)
    (source : IssSource) (choice : Choice) (allowed : Allowed engine.tcb choice)
    (zero : engine.tcb.sndWindow = 0) :
    ∃ next, EngineStep source engine (.event (.write span false)) .none next ∧
      next.tcb.unsent = engine.tcb.unsent ++ span.bytes ∧ next.tcb.sndWindow = 0 := by
  have taken := step_write_taken room.1 valid choice false
  let result := step engine.tcb choice engine.tcb.now (.write span false)
  have tcb := enqueue_tcb_sameState engine result taken.2.2.2.2.1
  refine ⟨enqueue engine result, .event engine _ choice allowed (by trivial)
    (.inl (.inl room.2.2.1)) (write_output_fits room valid choice false), ?_, ?_⟩
  · rw [tcb]; exact taken.1
  · rw [tcb]
    have noResend : resent engine.tcb (queued engine.tcb span false) = false := by
      cases h : engine.tcb.outstanding <;> simp [resent, queued, h]
    change (step engine.tcb choice engine.tcb.now (.write span false)).1.sndWindow = 0
    simp only [step, advance, max_self, quietBlocked, Bool.false_eq_true, ite_false]
    rw [core_write_taken room.1 valid]
    unfold finalize
    simp only [noResend, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil]
    simp [finishEffects, queued, bareAck, zero]

#print axioms write_output_fits
#print axioms public_write_taken
#print axioms zero_window_write

end TcpSpec.Owned

