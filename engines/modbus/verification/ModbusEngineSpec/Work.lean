import ModbusEngineSpec.Adapters

/-! `transition_work_bound` covers state updates of every engine transition;
`run_work_bound` sums the charges along the same transition relation.
`Modbus.Work.stream_work_bound` separately covers executable TCP framing.
Units count list-cell visits and scalar branch tests;
payloads and backend application functions are shared values, not copied
or executed by these operations. Arbitrary precision arithmetic, allocation
and CPU time are outside this word-operation cost model.

Unlike an output-count bound, the timer charge includes each re-scan of
pending transactions, transport outputs, streams and confirmations. There
are at most `clientLimit` expiration iterations, independent of elapsed
milliseconds. The peer bound includes arbitrary trusted setup debt; fresh
trusted application demands are not untrusted peer input.
-/

namespace Spec.Work

open scoped Modbus
open Spec.Interface Spec.Capacity

def timerLists (s : State) : Nat :=
  s.pending.length + s.tcp.length + s.streams.length + s.confirmations.length

def expirationWork (now : Nat) (s : State) (p : Pending) : Nat :=
  match p.phase with
  | .awaiting deadline =>
      if deadline ≤ now then
        if p.retriesLeft = 0 then 4 + timerLists s
        else 4 + s.pending.length
      else 4
  | _ => 4

theorem expiration_work_bound (now : Nat) (s : State) (p : Pending) :
    expirationWork now s p ≤ timerLists s + 4 := by
  unfold expirationWork timerLists
  split <;> repeat' first | split | omega

/-- A timeout may append one confirmation. All other timer lists shrink
or retain their length, including the retry-ready update. -/
theorem expiration_lists (now : Nat) (s : State) (p : Pending) :
    timerLists (expireOne now s p) ≤ timerLists s + 1 := by
  have pending := List.length_filter_le (fun x : Pending => x.key != p.key) s.pending
  have tcp := List.length_filter_le (fun x : TcpOutput => !x.forRequest p.key) s.tcp
  have streams := List.length_filter_le (fun st : StreamSession => some st.key != p.stream) s.streams
  unfold expireOne
  split
  · split
    · split
      · simp only [timerLists, failPending, retire, List.length_append,
          List.length_cons, List.length_nil]
        omega
      · simp [timerLists]
    · omega
  · omega

/-- The first projection runs the same `expireOne` on the same evolving
state as `tick`'s fold. Its second projection charges those exact states,
so it includes confirmations appended by earlier expirations. -/
def timerFold (now : Nat) : List Pending → State → State × Nat
  | [], s => (s, 1)
  | p :: ps, s =>
      let next := expireOne now s p
      let rest := timerFold now ps next
      (rest.1, expirationWork now s p + 1 + rest.2)

theorem timerFold_state (now : Nat) (ps : List Pending) (s : State) :
    (timerFold now ps s).1 = ps.foldl (expireOne now) s := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem timerFold_work (now : Nat) (ps : List Pending) (s : State) :
    (timerFold now ps s).2 ≤ 1 + ps.length * (timerLists s + ps.length + 5) := by
  induction ps generalizing s with
  | nil => simp [timerFold]
  | cons p ps ih =>
    have rest := ih (expireOne now s p)
    have lists := expiration_lists now s p
    have first := expiration_work_bound now s p
    simp only [timerFold, List.length_cons]
    have mult := Nat.mul_le_mul_left ps.length lists
    nlinarith

def tickWithWork (s : State) (delta : Nat) : State × Nat :=
  let result := timerFold (s.now + delta) s.pending { s with now := s.now + delta }
  (result.1, result.2 + 1)

theorem tick_state (s : State) (delta : Nat) : (tickWithWork s delta).1 = tick s delta :=
  timerFold_state _ _ _

def peerTimerBudget (c : Config) (setup : State) : Nat :=
  c.clientLimit + 2 * c.tcpLimit +
    max (PeerMemory.load setup) (2 + c.clientLimit + c.tcpLimit)

theorem timer_lists_bound {c : Config} {data : DataModel} {setup s : State}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s) :
    timerLists s ≤ peerTimerBudget c setup := by
  obtain ⟨_, pending, _, tcp, _, streams, _⟩ :=
    Bounds.memory_bounded (reach.trans run.toCapacity)
  have confirmations := PeerMemory.confirmations_bounded reach run
  unfold timerLists peerTimerBudget
  omega

/-- This is a work bound on the timer transition itself, with no bound
premise on its current lists and no dependence on the clock delta. -/
theorem tick_work_bound {c : Config} {data : DataModel} {setup s : State}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s) (delta : Nat) :
    (tickWithWork s delta).2 ≤
      2 + c.clientLimit * (peerTimerBudget c setup + c.clientLimit + 5) := by
  have lists := timer_lists_bound reach run
  have pending := (Reach.inv_reach (reach.trans run.toCapacity)).clients
  have work := timerFold_work (s.now + delta) s.pending { s with now := s.now + delta }
  change _ ≤ 1 + s.pending.length * (timerLists s + s.pending.length + 5) at work
  have product := Nat.mul_le_mul pending (Nat.add_le_add_right (Nat.add_le_add lists pending) 5)
  change (timerFold _ _ _).2 + 1 ≤ _
  omega

theorem tick_transition_work {c : Config} {data : DataModel} {setup s : State}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s) (delta : Nat) :
    Transition c s (.tick delta) .none (tickWithWork s delta).1 ∧
    (tickWithWork s delta).2 ≤
      2 + c.clientLimit * (peerTimerBudget c setup + c.clientLimit + 5) := by
  rw [tick_state]
  exact ⟨.tick s delta, tick_work_bound reach run delta⟩

/-- Cell visits of the filters and maps in `close`. Left-associated append
visits the old confirmation list twice and the active list once more.
This charge deliberately retains those costs. -/
def closeWork (s : State) (conn : Nat) : Nat :=
  10 + 2 * s.pending.length + 2 * s.streams.length + s.connections.length +
    s.slots.length + s.tcp.length + s.backend.length + 2 * s.confirmations.length +
    2 * (s.pending.filter (fun p => p.connection == conn)).length +
    (s.streams.filter (fun st => st.connection == conn && !st.pending)).length

theorem close_work_bound {c : Config} {data : DataModel} {setup s : State}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s) (conn : Nat) :
    closeWork s conn ≤ 10 + c.transport.connectionLimit + 4 * c.clientLimit +
      2 * c.serverLimit + 4 * c.tcpLimit +
      2 * max (PeerMemory.load setup) (2 + c.clientLimit + c.tcpLimit) := by
  obtain ⟨connections, pending, slots, tcp, backend, streams, _⟩ :=
    Bounds.memory_bounded (reach.trans run.toCapacity)
  have confirmations := PeerMemory.confirmations_bounded reach run
  have active := List.length_filter_le (fun p : Pending => p.connection == conn) s.pending
  have idle := List.length_filter_le
    (fun st : StreamSession => st.connection == conn && !st.pending) s.streams
  unfold closeWork
  omega

/-- The total retained object count conservatively charges the one old
object prefix that `StreamSession.after` may copy on response acceptance.
It charges every object even when a restart discards the old prefix. -/
def objectVisits (s : State) : Nat := (s.streams.map (fun st => st.objects.length)).sum

theorem object_visits_bound {c : Config} {data : DataModel} {s : State}
    (reach : Steps c (initial data) s) : objectVisits s ≤ 256 * c.tcpLimit := by
  have perStream := Bounds.objects_bounded reach
  have total : ∀ streams : List StreamSession,
      (∀ st ∈ streams, st.objects.length ≤ 256) →
      (streams.map (fun st => st.objects.length)).sum ≤ 256 * streams.length := by
    intro streams
    induction streams with
    | nil => simp
    | cons st streams ih =>
      intro h
      have head := h st List.mem_cons_self
      have tail := ih (fun st hs => h st (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact (total s.streams perStream).trans
    (Nat.mul_le_mul_left 256 (Bounds.streams_bounded reach))

/-! The following is a structural cost semantics for the state-transforming
part of a transition. Each list primitive charges all cells it may visit:
`map`, `filter`, `find?` and left append. Record updates share payloads.
Twenty units cover fixed record/constructor/scalar work per update. Timer
iteration uses the measured evaluator above, rather than an atomic charge.

Premises such as `Executes`, `AddressOk` and `Confined` describe backend
facts, not algorithms for deciding arbitrary propositions. Their evaluation
is not smuggled into a constant-cost oracle here: this semantics covers
engine state updates, not a backend implementation or a scheduler that
searches for an enabled rule. Framing is charged separately in `ModbusWork`.
-/

inductive UpdateWork (s : State) : State → Nat → Prop where
  | unchanged : UpdateWork s s 20
  | opened (conn remote lp rp role) :
      UpdateWork s { s with
        nextConnection := conn + 1,
        connections := s.connections ++ [⟨conn, remote, lp, rp, role, true⟩] }
        (20 + s.connections.length)
  | close (conn) : UpdateWork s (close s conn) (closeWork s conn)
  | submit (c d conn tid unit target q stream) :
      UpdateWork s (submit c s d conn tid unit target q stream)
        (20 + s.connections.length + s.pending.length + s.tcp.length)
  | deny (d why) :
      UpdateWork s { s with confirmations := s.confirmations ++ [.negative d why] }
        (20 + s.confirmations.length)
  | startStream (c d conn tid unit target code) :
      UpdateWork s
        (submit c { s with streams := s.streams ++
          [⟨s.nextKey, d, conn, unit, target, code, 0, [], true⟩] }
          d conn tid unit target (.readDeviceIdentification code 0) (some s.nextKey))
        (20 + s.streams.length + s.connections.length + s.pending.length + s.tcp.length)
  | continueStream (c) (st : StreamSession) (tid) :
      UpdateWork s
        (submit c { s with streams := s.streams.map (fun x =>
          if x.key = st.key then { x with pending := true } else x) }
          st.demand st.connection tid st.unit st.target
          (.readDeviceIdentification st.code st.nextObject) (some st.key))
        (20 + s.streams.length + s.connections.length + s.pending.length + s.tcp.length)
  | retry (p tid) : UpdateWork s (retryPending s p tid)
      (20 + s.pending.length + s.tcp.length + s.connections.length)
  | sent (p : Pending) (timeout : Nat) :
      UpdateWork s { s with pending := s.pending.map (fun x => if x.key = p.key then
        { x with phase := .awaiting (s.now + timeout) } else x) }
        (20 + s.pending.length)
  | fail (p why) : UpdateWork s (failPending s p why)
      (20 + timerLists s)
  | tick (delta) : UpdateWork s (tick s delta) (tickWithWork s delta).2
  | busy (conn tid unit fc) :
      UpdateWork s { s with tcp := s.tcp ++
        [responseOutput none conn tid unit (.exception (fc + 128) 6)] }
        (20 + s.tcp.length)
  | refuse (conn tid unit fc code) : UpdateWork s (refuse s conn tid unit fc code)
      (20 + s.slots.length)
  | accept (conn tid unit q) :
      UpdateWork s { s with
        nextKey := s.nextKey + 1,
        slots := s.slots ++ [⟨s.nextKey, conn, tid, unit, .executing q⟩],
        backend := s.backend ++ [⟨s.nextKey, conn, q⟩] }
        (20 + s.slots.length + s.backend.length)
  | finish (slot m r) : UpdateWork s (finish s slot m r)
      (20 + s.slots.length + s.backend.length)
  | queue (slot : Slot) (r) :
      UpdateWork s { s with tcp := s.tcp ++
        [responseOutput (some slot.key) slot.connection slot.tid slot.unit r] }
        (20 + s.tcp.length)
  | application (m wrong) :
      UpdateWork s { s with data := m, wrongStateFor := wrong } 20
  | response (p unit r) : UpdateWork s (acceptResponse s p unit r)
      (20 + s.pending.length + s.tcp.length + 2 * s.streams.length +
        2 * s.confirmations.length + objectVisits s + 1)
  | drainTcp : UpdateWork s (drainTcp s).2 (20 + s.pending.length + s.slots.length)
  | drainBackend : UpdateWork s { s with backend := s.backend.tail } 20
  | drainConfirmation : UpdateWork s { s with confirmations := s.confirmations.tail } 20

/-- Every constructor of the actual transition relation is covered. This
is one direction; costing does not permit an extra engine transition. -/
theorem transition_update {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) : ∃ work, UpdateWork s t work := by
  cases step
  all_goals first
    | exact ⟨_, .unchanged⟩
    | exact ⟨_, .opened ..⟩
    | exact ⟨_, .close ..⟩
    | exact ⟨_, .submit ..⟩
    | exact ⟨_, .deny ..⟩
    | exact ⟨_, .startStream ..⟩
    | exact ⟨_, .continueStream ..⟩
    | exact ⟨_, .retry ..⟩
    | exact ⟨_, .sent ..⟩
    | exact ⟨_, .fail ..⟩
    | exact ⟨_, .tick ..⟩
    | exact ⟨_, .busy ..⟩
    | exact ⟨_, .refuse ..⟩
    | exact ⟨_, .accept ..⟩
    | exact ⟨_, .finish ..⟩
    | exact ⟨_, .queue ..⟩
    | exact ⟨_, .application ..⟩
    | exact ⟨_, .response ..⟩
    | exact ⟨_, .drainTcp⟩
    | exact ⟨_, .drainBackend⟩
    | exact ⟨_, .drainConfirmation⟩

def eventBudget (c : Config) (setup : State) : Nat :=
  40 + 4 * (c.transport.connectionLimit + c.clientLimit + c.serverLimit +
    c.tcpLimit + max (PeerMemory.load setup) (2 + c.clientLimit + c.tcpLimit)) +
    256 * c.tcpLimit +
    c.clientLimit * (peerTimerBudget c setup + c.clientLimit + 5)

theorem update_work_bound {c : Config} {data : DataModel} {setup s t : State} {work : Nat}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s)
    (update : UpdateWork s t work) : work ≤ eventBudget c setup := by
  obtain ⟨connections, pending, slots, tcp, backend, streams, _⟩ :=
    Bounds.memory_bounded (reach.trans run.toCapacity)
  have confirmations := PeerMemory.confirmations_bounded reach run
  have objects := object_visits_bound (reach.trans run.toCapacity)
  have timers := timer_lists_bound reach run
  cases update with
  | close conn =>
    have bound := close_work_bound reach run conn
    unfold eventBudget
    omega
  | tick delta =>
    have bound := tick_work_bound reach run delta
    unfold eventBudget
    omega
  | _ => unfold eventBudget timerLists at *; omega

/-- The existing engine relation, with a work witness for every state
update and a uniform per-event bound throughout an arbitrary peer run.
No cost-bound premise is supplied by its caller. -/
theorem transition_work_bound {c : Config} {data : DataModel} {setup s t : State}
    {i : Input} {o : Observation}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s)
    (step : Transition c s i o t) :
    ∃ work, Transition c s i o t ∧ UpdateWork s t work ∧ work ≤ eventBudget c setup := by
  obtain ⟨work, update⟩ := transition_update step
  exact ⟨work, step, update, update_work_bound reach run update⟩

inductive ChargedRun (c : Config) : State → State → Nat → Nat → Prop where
  | refl (s) : ChargedRun c s s 0 0
  | tail {s t u : State} {events work next : Nat} {i : Input} {o : Observation}
      (before : ChargedRun c s t events work) (step : Transition c t i o u)
      (admitted : PeerMemory.Admitted t i) (cost : UpdateWork t u next) :
      ChargedRun c s u (events + 1) (work + next)

theorem ChargedRun.toPeer {c : Config} {s t : State} {events work : Nat}
    (run : ChargedRun c s t events work) : PeerMemory.Steps c s t := by
  induction run with
  | refl => exact .refl _
  | tail _ step admitted _ ih => exact ih.tail step admitted

theorem ChargedRun.trans {c : Config} {s t u : State} {n m a b : Nat}
    (before : ChargedRun c s t n a) (after : ChargedRun c t u m b) :
    ChargedRun c s u (n + m) (a + b) := by
  induction after with
  | refl => simpa using before
  | tail _ step admitted cost ih =>
    simpa only [Nat.add_assoc] using ih.tail step admitted cost

theorem feed_work_bound {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {data : DataModel} {setup : State}
    (initial : Steps c (initial data) setup)
    (role : Role) (conn : Nat) (adus : List Modbus.Adu) (s : σ)
    (reach : e.Reachable c s) (before : PeerMemory.Steps c setup (e.view s))
    (wf : ∀ a ∈ adus, a.WellFormed) (room : e.FeedRoom c role conn s adus) :
    ∃ work, ChargedRun c (e.view s) (e.view (e.feed role conn s adus)) adus.length work ∧
      work ≤ adus.length * eventBudget c setup := by
  induction adus generalizing s with
  | nil => exact ⟨0, .refl _, by simp⟩
  | cons a adus ih =>
    have enabled := e.inbound_enabled h role conn s a (wf a List.mem_cons_self) room.1
    have step := h.step _ _ reach enabled
    have admitted := PeerMemory.inbound_admitted role conn s a room.1
    obtain ⟨first, _, update, firstBound⟩ := transition_work_bound initial before step
    have firstRun : ChargedRun c (e.view s)
        (e.view (e.step s (e.inbound role conn s a)).2) 1 first := by
      simpa using ChargedRun.tail (.refl _) step admitted update
    obtain ⟨rest, restRun, restBound⟩ := ih _ (.step _ _ reach enabled)
      (before.tail step admitted) (fun a ha => wf a (List.mem_cons_of_mem _ ha)) room.2
    refine ⟨first + rest, ?_, ?_⟩
    · simpa only [Engine.feed, List.length_cons, Nat.add_comm 1] using firstRun.trans restRun
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The byte read's actual sequence of engine inputs, costed in the same
relation. Admission and frame-error handling are discharged internally.
The trusted setup is the state before the read, reached by the engine's
own transition contract. -/
theorem read_update_work {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {role : Role} {conn : Nat}
    {s t : σ} {b b' : RecvBuffer} {more : Bytes}
    (reach : e.Reachable c s) (buffer : b.Incomplete)
    (read : e.Read c role conn s b more t b') :
    ∃ events work, ChargedRun c (e.view s) (e.view t) events work ∧
      events ≤ more.length + 260 ∧ work ≤ (more.length + 260) * eventBudget c (e.view s) := by
  obtain ⟨data, initial⟩ := PeerMemory.reachable_steps h reach
  cases read with
  | stopped => exact ⟨0, 0, .refl _, by simp, by simp⟩
  | blocked => exact ⟨0, 0, .refl _, by simp, by simp⟩
  | needMore buf more adus rest _ room _ decoded =>
    obtain ⟨work, charged, bound⟩ := feed_work_bound h initial role conn adus _ reach (.refl _)
      (Modbus.Interface.readStream_bytes decoded).1 room
    have count := Modbus.Work.stream_adu_bound (buf ++ more)
    simp only [decoded, List.length_append] at count
    have retained := Agreement.receive_memory_bounded buffer
    change buf.length < 260 at retained
    have events : adus.length ≤ more.length + 260 := by omega
    exact ⟨adus.length, work, charged, events,
      bound.trans (Nat.mul_le_mul_right _ events)⟩
  | error buf more adus _ hd i _ room errorRoom decoded last =>
    have wf : ∀ a ∈ adus, a.WellFormed := fun a ha =>
      Modbus.Interface.readStream_wellFormed (by rw [decoded]; exact ha)
    obtain ⟨work, charged, bound⟩ := feed_work_bound h initial role conn adus _ reach (.refl _) wf room
    have count := Modbus.Work.stream_adu_bound (buf ++ more)
    simp only [decoded, List.length_append] at count
    have retained := Agreement.receive_memory_bounded buffer
    change buf.length < 260 at retained
    cases i with
    | none =>
      have events : adus.length ≤ more.length + 260 := by omega
      exact ⟨adus.length, work, charged, events,
        bound.trans (Nat.mul_le_mul_right _ events)⟩
    | some i =>
      have enabled := last.enabled c _ errorRoom i rfl
      have step := h.step _ _ (e.feed_reachable h _ _ _ _ reach wf room) enabled
      have admitted : PeerMemory.Admitted (e.view (e.feed role conn s adus)) i := by
        cases last <;> exact ⟨rfl, by intro conn env impossible; cases impossible⟩
      obtain ⟨next, _, update, nextBound⟩ := transition_work_bound initial charged.toPeer step
      have events : adus.length + 1 ≤ more.length + 260 := by omega
      refine ⟨adus.length + 1, work + next, charged.tail step admitted update, events, ?_⟩
      have combined : work + next ≤ (adus.length + 1) * eventBudget c (e.view s) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      exact combined.trans (Nat.mul_le_mul_right _ events)

def readFramingWork : RecvBuffer → Bytes → Nat
  | .stopped, _ => 0
  | .bytes buf, more => buf.length + Modbus.Work.streamWork (buf ++ more)

/-- End-to-end specification bound for a TCP read: all frame scans and all
engine state updates cost at most a configuration/setup coefficient times
consumed bytes plus one maximum retained prefix. The implementation must
still refine this cost semantics to obtain a Rust work theorem. -/
theorem read_work_bound {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {role : Role} {conn : Nat}
    {s t : σ} {b b' : RecvBuffer} {more : Bytes}
    (reach : e.Reachable c s) (buffer : b.Incomplete)
    (read : e.Read c role conn s b more t b') :
    ∃ events work, ChargedRun c (e.view s) (e.view t) events work ∧
      events ≤ more.length + 260 ∧ work + readFramingWork b more ≤
        (eventBudget c (e.view s) + 771) * (more.length + 260) := by
  obtain ⟨events, work, charged, count, bound⟩ := read_update_work h reach buffer read
  have framing : readFramingWork b more ≤ 771 * (more.length + 260) := by
    cases b with
    | stopped => exact Nat.zero_le _
    | bytes buf =>
      have scans := Adapters.read_framing_work (more := more) buffer
      have retained := Agreement.receive_memory_bounded buffer
      change buf.length < 260 at retained
      change buf.length + Modbus.Work.streamWork (buf ++ more) ≤ _
      omega
  refine ⟨events, work, charged, count, ?_⟩
  calc
    work + readFramingWork b more ≤
        (more.length + 260) * eventBudget c (e.view s) + 771 * (more.length + 260) :=
      Nat.add_le_add bound framing
    _ = (eventBudget c (e.view s) + 771) * (more.length + 260) := by ring

/-- The bound scales with the number of real input events, including
automatic continuation, timeouts and drains. It is not a bound on an
unrelated observation counter. -/
theorem run_work_bound {c : Config} {data : DataModel} {setup s : State}
    (reach : Steps c (initial data) setup) (run : PeerMemory.Steps c setup s) :
    ∃ events work, ChargedRun c setup s events work ∧ work ≤ events * eventBudget c setup := by
  induction run with
  | refl => exact ⟨0, 0, .refl _, by simp⟩
  | tail before step admitted ih =>
    obtain ⟨events, work, charged, bound⟩ := ih
    obtain ⟨next, _, update, nextBound⟩ := transition_work_bound reach before step
    refine ⟨events + 1, work + next, charged.tail step admitted update, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

def configuredBudget (c : Config) : Nat :=
  let debt := 2 + c.clientLimit + c.tcpLimit
  40 + 4 * (c.transport.connectionLimit + c.clientLimit + c.serverLimit + c.tcpLimit + debt) +
    256 * c.tcpLimit +
    c.clientLimit * (c.clientLimit + 2 * c.tcpLimit + debt + c.clientLimit + 5)

/-- Starting from the engine's initial state leaves only configuration in
the per-event budget. No peer can increase the coefficient by sending a
longer history. Trusted demands can instead be included in the finite
setup explicitly charged by `run_work_bound`. -/
theorem initial_run_work_bound {c : Config} {data : DataModel} {s : State}
    (run : PeerMemory.Steps c (initial data) s) :
    ∃ events work, ChargedRun c (initial data) s events work ∧
      work ≤ events * configuredBudget c := by
  obtain ⟨events, work, charged, bound⟩ := run_work_bound (Relation.ReflTransGen.refl) run
  refine ⟨events, work, charged, ?_⟩
  simpa only [eventBudget, peerTimerBudget, PeerMemory.load, PeerMemory.idle,
    initial, List.length_nil, List.filter_nil, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _),
    configuredBudget] using bound

#print axioms timerFold_state
#print axioms tick_state
#print axioms tick_work_bound
#print axioms tick_transition_work
#print axioms close_work_bound
#print axioms object_visits_bound
#print axioms transition_update
#print axioms update_work_bound
#print axioms transition_work_bound
#print axioms feed_work_bound
#print axioms read_update_work
#print axioms read_work_bound
#print axioms run_work_bound
#print axioms initial_run_work_bound

end Spec.Work
