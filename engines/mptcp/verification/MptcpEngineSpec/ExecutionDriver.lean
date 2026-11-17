import MptcpEngineSpec

namespace MptcpEngine.Execution

theorem step_at_same_time (random : RandomSource) (s : State) (time : Nat) (input : Input)
    (clock : s.now = time) (allowed : Allowed random s input) :
    Step random s time input (finish (act random s input)) := by
  refine ⟨by omega, (fun _ => clock.symm), allowed, ?_⟩
  have same : { s with now := time } = s := by rw [← clock]
  rw [same]

structure Quiet (s : State) : Prop where
  phase : s.phase = .closed
  signals : s.pendingSignals = []
  pendingOpen : s.pendingOpen = none
  syn : s.pendingSyn = none
  join : s.pendingJoin = none
  localJoin : s.pendingLocalJoin = none
  fin : s.dataFinDue = none
  paths : s.paths = []
  addresses : s.addressPending = []
  due : s.due = none

set_option maxHeartbeats 2000000 in
theorem quiet_tick (random : RandomSource) (s : State) (quiet : Quiet s) (time : Nat) :
    finish (tick random { s with now := time }) = { s with now := time } := by
  rcases quiet with ⟨hp, hsig, ho, hs, hj, hl, hf, hpaths, ha, hd⟩
  have unchanged : tick random { s with now := time } = { s with now := time } := by
    simp [tick, tick.tickTimers, dataFinTimeout, expired, hp, hsig, ho, hs,
      hj, hl, hf, hpaths, ha, hd]
  rw [unchanged]
  unfold finish
  rw [retire_of_live (by simp [hpaths])]
  simp [closeConnection, hp]

def eventOf (states : Nat → State) (commands : Nat → Nat × Input) (i : Nat) : Event :=
  ⟨(commands i).1, (commands i).2, states (i + 1)⟩

theorem overwrite_now (s : State) (before after : Nat) :
    { { s with now := before } with now := after } = { s with now := after } := rfl

theorem quiet_tick_step (random : RandomSource) (s : State) (quiet : Quiet s)
    (before after : Nat) (clock : before ≤ after) :
    Step random { s with now := before } after .tick { s with now := after } := by
  refine ⟨clock, (fun impossible => False.elim (impossible rfl)), True.intro, ?_⟩
  dsimp only [act]
  rw [overwrite_now]
  exact (quiet_tick random s quiet after).symm

def ByteIntegrityReady (s : State) : Prop :=
  s.sent.all (fun t => t.data == [] ||
    (t.data == [42] && t.ssn == 1 && t.dsn == 1)) = true ∧
  (s.paths = [] ∨ (s.sendBase = 1 ∧ s.sendQueue = [42]) ∨
    s.paths.all (fun p => 2 ≤ p.sndUna) = true)

theorem byte_integrity (s : State) (ready : ByteIntegrityReady s) :
    ∀ t ∈ s.sent, ∀ p, getPath s t.path = some p → p.phase ≠ .failed → p.phase ≠ .closed →
      ∀ i, i < t.data.length → p.sndUna ≤ t.ssn + i →
        s.sendBase ≤ t.dsn + i ∧ s.sendQueue[t.dsn + i - s.sendBase]? = t.data[i]? := by
  intro t ht p hp _ _ i hi ha
  have shape := List.all_eq_true.mp ready.1 t ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at shape
  rcases shape with empty | ⟨⟨data, ssn⟩, dsn⟩
  · simp [empty] at hi
  · rw [data] at hi
    have index : i = 0 := by simpa using hi
    subst i
    rcases ready.2 with paths | ⟨base, queue⟩ | acked
    · simp [getPath, paths] at hp
    · simp [base, queue, data, dsn]
    · have member : p ∈ s.paths := List.mem_of_find?_eq_some hp
      have lower := List.all_eq_true.mp acked p member
      simp only [decide_eq_true_eq] at lower
      omega

theorem run_of_steps (random : RandomSource) (states : Nat → State)
    (commands : Nat → Nat × Input)
    (steps : ∀ i, Step random (states i) (commands i).1 (commands i).2 (states (i + 1))) :
    ∀ n, Run random (states 0) ((List.range n).map (eventOf states commands)) := by
  have go : ∀ i n, Run random (states i) ((List.range' i n).map (eventOf states commands)) := by
    intro i n
    induction n generalizing i with
    | zero => trivial
    | succ n ih =>
      change Step random (states i) (commands i).1 (commands i).2 (states (i + 1)) ∧ _
      exact ⟨steps i, ih (i + 1)⟩
  intro n
  simpa only [List.range_eq_range'] using go 0 n

theorem indexed_get (events : Nat → Event) (n i : Nat) (e : Event)
    (present : ((List.range n).map events)[i]? = some e) : i < n ∧ e = events i := by
  have bound : i < n := by
    simpa using (List.getElem?_eq_some_iff.mp present).1
  have exactEvent : ((List.range n).map events)[i]? = some (events i) := by
    rw [List.getElem?_map, List.getElem?_range bound]
    rfl
  rw [exactEvent] at present
  cases present
  exact ⟨bound, rfl⟩

theorem conforms_of_indexed (random : RandomSource) (c : Config) (keys : List UInt64)
    (events : Nat → Event) (valid : ValidConfig c)
    (runs : ∀ n, Run random (Initial c keys) ((List.range n).map events))
    (intercepted : ∀ i r keep, (events (i + 1)).input = .packet r keep →
      congestionEligible r = false →
      .congestionAck r.path r.subAck ∉
        (events (i + 1)).state.output.drop (events i).state.output.length)
    (window : ∀ i, (events i).state.rcvNxt ≤ (events i).state.receiveEdge)
    (original : ∀ i, (events i).state.original.isSome = true →
      (events (i + 1)).state.phase ≠ .closed → (events (i + 1)).state.phase ≠ .listen →
      (events (i + 1)).state.original = (events i).state.original)
    (integrity : ∀ j t, t ∈ (events j).state.sent → ∀ p,
      getPath (events j).state t.path = some p → p.phase ≠ .failed → p.phase ≠ .closed →
      ∀ i, i < t.data.length → p.sndUna ≤ t.ssn + i →
        (events j).state.sendBase ≤ t.dsn + i ∧
        (events j).state.sendQueue[t.dsn + i - (events j).state.sendBase]? = t.data[i]?)
    (timers : ∀ i,
      (expired (events (i + 1)).time (events i).state.due = true ∨
       expired (events (i + 1)).time (events i).state.dataFinDue = true ∨
       (events i).state.paths.any (fun p => expired (events (i + 1)).time p.due ||
         expired (events (i + 1)).time p.removeDue) = true) →
      (events (i + 1)).input = .tick) :
    ∀ n, Conforms random c keys ((List.range n).map events) := by
  intro n
  refine ⟨valid, runs n, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i before e r keep hb he hp hc
    obtain ⟨_, rfl⟩ := indexed_get events n i before hb
    obtain ⟨_, rfl⟩ := indexed_get events n (i + 1) e he
    exact intercepted i r keep hp hc
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact window i
  · intro i e next he hn ho hc hl
    obtain ⟨_, rfl⟩ := indexed_get events n i e he
    obtain ⟨_, rfl⟩ := indexed_get events n (i + 1) next hn
    exact original i ho hc hl
  · intro e he t ht p hp hf hc i hi ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact integrity j t ht p hp hf hc i hi ha
  · intro i e next he hn due
    obtain ⟨_, rfl⟩ := indexed_get events n i e he
    obtain ⟨_, rfl⟩ := indexed_get events n (i + 1) next hn
    exact timers i due

#print axioms run_of_steps
#print axioms indexed_get
#print axioms conforms_of_indexed
#print axioms quiet_tick
#print axioms byte_integrity
#print axioms overwrite_now
#print axioms quiet_tick_step
#print axioms step_at_same_time

end MptcpEngine.Execution
