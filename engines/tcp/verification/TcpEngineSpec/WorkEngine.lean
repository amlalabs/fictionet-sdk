import TcpEngineSpec.WorkStep
import TcpEngineSpec.SendRun
import TcpEngineSpec.Capacity
import TcpEngineSpec.Progress

/-!
# Work of one engine step (check 5)

`enqueueW` counts `enqueue` and the `Engine.Fits` test. `EngineStepW` is
`EngineStep` with the work of the step, and `run_step_work` bounds that work
at every reachable state by `eventBound`, a formula in the configuration
(receive buffer `C`, send buffer `S`, IP and user queue capacities `Q` and
`U`, the RTO ceiling `R`) and the input's size.
-/

namespace TcpSpec.Work

set_option autoImplicit false

open TcpSpec.SendReach
open TcpSpec.Scoreboard (optionCells)
open TcpSpec.ReceiveReach (restoredOf)

/-- `enqueue`: for each of the `k` effects, the append to the IP or user
    queue (each at most its length before plus `k`), and for a segment the
    `find?` over the queue entries and `newData`'s walk of them. The
    TIME-WAIT bookkeeping reads scalars. -/
def enqueueWork (before : Engine) (result : Tcb × List Effect) : Nat :=
  result.2.length * (before.ipQueue.length + before.userQueue.length + result.2.length +
    2 * ((restoredOf before result).1.outstanding.length + 1) + 6) + 6

/-- `enqueue` and then the `Engine.Fits` test on its result: the lengths of
    the IP queue, the deferred segments and the user queue. -/
def enqueueW (before : Engine) (result : Tcb × List Effect) : Engine × Nat :=
  let next := enqueue before result
  (next, enqueueWork before result + (next.ipQueue.length + 1) +
    (next.tcb.deferredSegments.length + 1) + (next.userQueue.length + 1))

theorem enqueueW_result (before : Engine) (result : Tcb × List Effect) :
    (enqueueW before result).1 = enqueue before result := rfl

/-- `deadlines` builds a list of nine entries and `failureReady` reads the
    head of the queue. -/
def deadlinesWork : Nat := 12

/-- `TimerAdvance` with its work. A blocked tick carries the choice the
    engine tried: it charges that one attempt. -/
inductive TimerAdvanceW : Engine → Tick → Engine → Nat → Prop where
  | done (s : Engine) (target : Tick)
      (forward : s.tcb.now ≤ target)
      (clear : ∀ d ∈ deadlines s.tcb, target < d) :
      TimerAdvanceW s target { s with tcb := advance s.tcb target } deadlinesWork
  | service (s next : Engine) (target deadline : Tick) (c : Choice)
      (earliest : nextDeadline s.tcb = some deadline)
      (elapsed : max s.tcb.now deadline ≤ target)
      (choice : Allowed s.tcb c)
      (result : next = enqueue s (step s.tcb c target .poll))
      (room : next.Fits) :
      TimerAdvanceW s target next
        (deadlinesWork + (stepW s.tcb c target .poll).2 +
          (enqueueW s (step s.tcb c target .poll)).2)
  | blocked (s : Engine) (target deadline : Tick) (c : Choice)
      (earliest : nextDeadline s.tcb = some deadline)
      (elapsed : max s.tcb.now deadline ≤ target)
      (tried : Allowed s.tcb c)
      (full : ∀ c, Allowed s.tcb c →
        ¬(enqueue s (step s.tcb c target .poll)).Fits) :
      TimerAdvanceW s target { s with tcb := advance s.tcb target }
        (deadlinesWork + (stepW s.tcb c target .poll).2 +
          (enqueueW s (step s.tcb c target .poll)).2)

/-- The public step with its work, one constructor per `EngineStep`
    constructor. -/
inductive EngineStepW (src : IssSource) : Engine → Input → Observation → Engine → Nat → Prop where
  | event (s : Engine) (e : Event) (c : Choice)
      (choice : Allowed s.tcb c) (iss : e.freshIss (src.forPair s.pair) s.tcb.now)
      (batch : (s.tcb.batchPending = false ∨ ∃ a iss, e = .segment a iss) ∨ e = .finishBatch)
      (room : (enqueue s (step s.tcb c s.tcb.now e)).Fits) :
      EngineStepW src s (.event e) .none (enqueue s (step s.tcb c s.tcb.now e))
        ((stepW s.tcb c s.tcb.now e).2 + (enqueueW s (step s.tcb c s.tcb.now e)).2)
  | tick (s last : Engine) (milliseconds w : Nat)
      (batch : s.tcb.batchPending = false)
      (timers : TimerAdvanceW s (s.tcb.now + milliseconds) last w) :
      EngineStepW src s (.tick milliseconds) .none last w
  | drainIp (s : Engine) :
      EngineStepW src s .drainIp (.ip s.ipQueue.head?) { s with ipQueue := s.ipQueue.drop 1 } 1
  | drainUser (s : Engine) :
      EngineStepW src s .drainUser (.user s.userQueue.head?)
        { s with userQueue := s.userQueue.drop 1 } 1

theorem TimerAdvanceW.erase {s next : Engine} {target : Tick} {w : Nat}
    (h : TimerAdvanceW s target next w) : TimerAdvance s target next := by
  cases h
  · exact .done _ _ (by assumption) (by assumption)
  · exact .service _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption)
  · exact .blocked _ _ _ (by assumption) (by assumption) (by assumption)

/-- The default choice (no delayed ACK) is always allowed. -/
theorem allowed_default (t : Tcb) : Allowed t {} := fun d h => by cases h

/-- Every timer step has a counted one. A blocked tick is charged for the
    default choice, which is always allowed. -/
theorem TimerAdvance.counted {s next : Engine} {target : Tick} (h : TimerAdvance s target next) :
    ∃ w, TimerAdvanceW s target next w := by
  cases h
  · exact ⟨_, .done _ _ (by assumption) (by assumption)⟩
  · exact ⟨_, .service _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption)⟩
  · exact ⟨_, .blocked _ _ _ {} (by assumption) (by assumption) (allowed_default _)
      (by assumption)⟩

theorem EngineStepW.erase {src : IssSource} {s : Engine} {i : Input} {o : Observation}
    {s' : Engine} {w : Nat} (h : EngineStepW src s i o s' w) : EngineStep src s i o s' := by
  cases h
  · exact .event _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
  · exact .tick _ _ _ (by assumption) (TimerAdvanceW.erase (by assumption))
  · exact .drainIp _
  · exact .drainUser _

theorem EngineStep.counted {src : IssSource} {s : Engine} {i : Input} {o : Observation}
    {s' : Engine} (h : EngineStep src s i o s') : ∃ w, EngineStepW src s i o s' w := by
  cases h
  · exact ⟨_, .event _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)⟩
  · rename_i timers
    obtain ⟨w, tw⟩ := TcpSpec.Work.TimerAdvance.counted timers
    exact ⟨w, .tick _ _ _ w (by assumption) tw⟩
  · exact ⟨_, .drainIp _⟩
  · exact ⟨_, .drainUser _⟩

/-! ## The bound -/

/-- What an event brings in: octets and option cells. -/
def _root_.TcpSpec.Event.size : Event → Nat
  | .segment a _ => a.segment.data.length + optionCells a.segment + 1
  | .request syn _ => syn.segment.data.length + optionCells syn.segment + 1
  | .write span _ => span.bytes.length + 1
  | _ => 1

def _root_.TcpSpec.Input.size : Input → Nat
  | .event e => e.size
  | _ => 1

theorem eventCells_le (e : Event) : eventCells e ≤ e.size := by
  cases e <;> simp [eventCells, TcpSpec.Event.size]


theorem counts_length (l : List Effect) : ipCount l + userCount l = l.length := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    unfold ipCount userCount at *
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split <;> omega

/-- The TCB `enqueue` keeps: the step's, or the saved TIME-WAIT TCB, holds
    at most `S + 2` queue entries. -/
theorem restored_entries {S Y Q D : Nat} (s : Engine) (result : Tcb × List Effect)
    (ok : EngineSide S Y Q s) (h : Side S Y D result.1) :
    (restoredOf s result).1.outstanding.length ≤ S + 2 := by
  unfold restoredOf
  split
  · split
    · rename_i old saved
      obtain ⟨side, tw⟩ := savedOf_side s result ok old saved
      have hn : Side S Y Q { old with now := result.1.now } := side.of_view rfl
      exact entries_le _ (enterTimeWait_side _ (by show holdsSequence old.state = true; rw [tw]; rfl) hn)
    · exact entries_le _ h
  · exact entries_le _ h

/-- `enqueueW`'s bound from queues of at most `Q` and `U` entries, a result
    of at most `k` effects whose kept TCB holds at most `S + 2` entries and
    at most `Q + 12` deferred segments. -/
theorem enqueueW_le {S Y Q U D k : Nat} (s : Engine) (result : Tcb × List Effect)
    (ok : EngineSide S Y Q s) (h : Side S Y D result.1) (ip : s.ipQueue.length ≤ Q)
    (user : s.userQueue.length ≤ U) (len : result.2.length ≤ k)
    (defer : (enqueue s result).tcb.deferredSegments.length ≤ D) :
    (enqueueW s result).2 ≤ k * (Q + U + k + 2 * (S + 3) + 6) + 2 * (Q + U + k) + D + 9 := by
  have re := restored_entries s result ok h
  have ql := enqueue_lengths s result
  have cl := counts_length result.2
  have m := Nat.mul_le_mul len (show s.ipQueue.length + s.userQueue.length + result.2.length +
      2 * ((restoredOf s result).1.outstanding.length + 1) + 6 ≤ Q + U + k + 2 * (S + 3) + 6 by omega)
  unfold enqueueW enqueueWork
  dsimp only
  omega

/-! ## The bound of one engine step -/

/-- One `step` and the queueing of its result. -/
def stepEnqueueBound (C S Q U : Nat) (R : Option Tick) (size : Nat) : Nat :=
  stepBound C S wireSize Q size R +
    (Q + 14) * (Q + U + (Q + 14) + 2 * (S + 3) + 6) + 2 * (Q + U + (Q + 14)) + (Q + 12) + 9

/-- The work of one engine step, in the configuration (receive buffer `C`,
    send buffer `S`, IP and user queue capacities `Q` and `U`, RTO ceiling
    `R`) and the input's size: a timer step reads the deadlines, then one
    `step` and its queueing. Arrivals are decoded segments, so they carry at
    most `wireSize` cells. -/
def eventBound (C S Q U : Nat) (R : Option Tick) (size : Nat) : Nat :=
  deadlinesWork + stepEnqueueBound C S Q U R size

theorem stepBound_mono {C S Y D a b : Nat} {R : Option Tick} (le : a ≤ b) :
    stepBound C S Y D a R ≤ stepBound C S Y D b R := by
  unfold stepBound; omega

/-- The step and queueing of one result from a reachable engine, for the
    choice `c` the engine uses. -/
theorem stepEnqueue_le {C S Q U : Nat} {R : Option Tick} (s : Engine) (c : Choice) (time : Tick)
    (e : Event) (ok : EngineSide S wireSize Q s) (fine : Work.Fine C S wireSize Q s.tcb)
    (ceil : s.tcb.rtt.ceiling = R) (fits : EventFits wireSize e)
    (ip : s.ipQueue.length ≤ Q) (user : s.userQueue.length ≤ U) :
    (stepW s.tcb c time e).2 + (enqueueW s (step s.tcb c time e)).2 ≤
      stepEnqueueBound C S Q U R e.size := by
  have sw := stepWork_le s.tcb c time e fine fits
  rw [ceil] at sw
  have mono := stepBound_mono (C := C) (S := S) (Y := wireSize) (D := Q) (R := R) (eventCells_le e)
  have ss := step_side s.tcb c time e ok.1 fits
  have k := (ReceiveReach.enqueue_shape s (step s.tcb c time e)).1
  have defer : (enqueue s (step s.tcb c time e)).tcb.deferredSegments.length ≤ Q + 12 := by
    rw [k]
    unfold ReceiveReach.restoredOf
    split
    · split
      · rename_i old saved
        obtain ⟨side, _⟩ := savedOf_side s _ ok old saved
        have := side.deferredLen
        show old.deferredSegments.length ≤ Q + 12
        omega
      · exact ss.1.deferredLen
    · exact ss.1.deferredLen
  have en := enqueueW_le (k := Q + 14) s (step s.tcb c time e) ok ss.1 ip user
    (by have := ss.2; omega) defer
  have dl : (stepW s.tcb c time e).2 = stepWork s.tcb c time e := rfl
  unfold stepEnqueueBound
  omega


/-- Check 5, the whole step: every counted step from a reachable state of a
    run whose arrivals are decoded segments costs at most `eventBound` in
    the run's configuration and the input's size. -/
theorem run_step_work {src : IssSource} (r : Run src) (decoded : r.Decoded) (n w : Nat)
    (counted : EngineStepW src (r.state n) (r.input n) (r.observation n) (r.state (n + 1)) w) :
    w ≤ eventBound (r.state 0).tcb.receiveCapacity r.sendBuffer r.ipCap
      (r.state 0).userCapacity (r.state 0).tcb.rtt.ceiling (r.input n).size := by
  have ok := run_side r decoded n
  have fine : Fine (r.state 0).tcb.receiveCapacity r.sendBuffer wireSize r.ipCap (r.state n).tcb :=
    ⟨ok.1, (ReceiveReach.run_receiveOk r n).1⟩
  have ceil := (ReceiveReach.run_ceiling r n).1
  have fitsN := run_fits r n
  have cap := run_capacity r n
  have ip : (r.state n).ipQueue.length ≤ r.ipCap := by
    unfold Run.ipCap; rw [← cap.1]; have := fitsN.1; omega
  have user : (r.state n).userQueue.length ≤ (r.state 0).userCapacity := by
    rw [← cap.2.1]; exact fitsN.2
  have fitsIn := decoded_fits decoded n
  generalize hs : r.state n = s at ok fine ceil ip user counted
  generalize hi : r.input n = i at fitsIn counted ⊢
  generalize ho : r.observation n = o at counted
  generalize hs2 : r.state (n + 1) = s2 at counted
  have base : deadlinesWork ≤ eventBound (r.state 0).tcb.receiveCapacity r.sendBuffer r.ipCap
      (r.state 0).userCapacity (r.state 0).tcb.rtt.ceiling i.size := by
    unfold eventBound; omega
  have poll : ∀ (c : Choice) (target : Tick),
      deadlinesWork + (stepW s.tcb c target .poll).2 + (enqueueW s (step s.tcb c target .poll)).2 ≤
        eventBound (r.state 0).tcb.receiveCapacity r.sendBuffer r.ipCap
          (r.state 0).userCapacity (r.state 0).tcb.rtt.ceiling i.size := by
    intro c target
    have := stepEnqueue_le s c target .poll ok fine ceil trivial ip user
    have one : (Event.poll).size ≤ i.size := by
      have p : (Event.poll).size = 1 := rfl
      rw [p]
      cases i with
      | event e => cases e <;> simp [TcpSpec.Input.size, TcpSpec.Event.size]
      | _ => simp [TcpSpec.Input.size]
    have mono := stepBound_mono (C := (r.state 0).tcb.receiveCapacity) (S := r.sendBuffer)
      (Y := wireSize) (D := r.ipCap) (R := (r.state 0).tcb.rtt.ceiling) one
    unfold eventBound stepEnqueueBound at *
    omega
  cases counted
  · rename_i e c choice iss batch room
    have := stepEnqueue_le s c s.tcb.now e ok fine ceil (fitsIn e rfl) ip user
    have sz : (Input.event e).size = e.size := rfl
    unfold eventBound; rw [sz]; omega
  · rename_i timers
    cases timers
    · exact base
    · exact poll _ _
    · exact poll _ _
  · unfold deadlinesWork at base; omega
  · unfold deadlinesWork at base; omega

/-- The same with no hypothesis left on the step: every step of a run with
    decoded arrivals has a count, and every count is within `eventBound`. -/
theorem run_step_counted {src : IssSource} (r : Run src) (decoded : r.Decoded) (n : Nat) :
    ∃ w, EngineStepW src (r.state n) (r.input n) (r.observation n) (r.state (n + 1)) w ∧
      w ≤ eventBound (r.state 0).tcb.receiveCapacity r.sendBuffer r.ipCap
        (r.state 0).userCapacity (r.state 0).tcb.rtt.ceiling (r.input n).size := by
  obtain ⟨w, h⟩ := EngineStep.counted (r.follows n)
  exact ⟨w, h, run_step_work r decoded n w h⟩

/-- Arrivals the codec decoded: every segment input is `Segment.ofProto` of a
    segment `TcpProtoSpec.decode` returned. -/
def _root_.TcpSpec.Run.CodecDecoded {src : IssSource} (r : Run src) : Prop :=
  (∀ n a iss, r.input n = .event (.segment a iss) →
    ∃ net bytes seg, TcpProtoSpec.decode net bytes = .ok seg ∧ a.segment = Segment.ofProto seg) ∧
  (∀ n syn wait, r.input n = .event (.request syn wait) →
    ∃ net bytes seg, TcpProtoSpec.decode net bytes = .ok seg ∧ syn.segment = Segment.ofProto seg)

/-- A run whose arrivals come from the codec is `Decoded` (review
    CHECK5-TCP-D2): `decoded_fromWire`. -/
theorem codecDecoded_decoded {src : IssSource} (r : Run src) (h : r.CodecDecoded) : r.Decoded := by
  refine ⟨fun n a iss e => ?_, fun n syn wait e => ?_⟩
  · obtain ⟨net, bytes, seg, d, eq⟩ := h.1 n a iss e
    rw [eq]; exact decoded_fromWire d
  · obtain ⟨net, bytes, seg, d, eq⟩ := h.2 n syn wait e
    rw [eq]; exact decoded_fromWire d

/-- The whole-step bound for a run fed by the codec. -/
theorem run_step_work_codec {src : IssSource} (r : Run src) (fromCodec : r.CodecDecoded) (n : Nat) :
    ∃ w, EngineStepW src (r.state n) (r.input n) (r.observation n) (r.state (n + 1)) w ∧
      w ≤ eventBound (r.state 0).tcb.receiveCapacity r.sendBuffer r.ipCap
        (r.state 0).userCapacity (r.state 0).tcb.rtt.ceiling (r.input n).size :=
  run_step_counted r (codecDecoded_decoded r fromCodec) n

#print axioms run_step_work
#print axioms run_step_work_codec

end TcpSpec.Work
