import DhcpEngineSpec.Satisfiable

/-! RFC 2131 sections 3.3 and 4.3.2: durable writes precede ACKs.
The storage protocol must still permit output drains and advancing time
at every reachable state, including while storage completion is pending. -/

namespace DhcpEngineSpec.ServerProgress

/-- A durable write. -/
def isPersist : ServerOutput → Bool
  | .persist _ _ => true
  | _ => false

def StorageSafe (s : ServerState) : Prop :=
  ((s.outputs.countP isPersist = 0) ∨
    (s.outputs.countP isPersist = 1 ∧ s.storage = .queued)) ∧
  s.afterStored.countP isPersist = 0

private theorem ready_has_no_write {s : ServerState} (safe : StorageSafe s)
    (ready : s.storage = .ready) : s.outputs.countP isPersist = 0 := by
  rcases safe.1 with empty | ⟨_, queued⟩
  · exact empty
  · rw [ready] at queued
    cases queued

private theorem receive_preserves {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {received : Received} (step : ServerReceive c r s received t)
    (safe : StorageSafe s) (ready : s.storage = .ready) : StorageSafe t := by
  have empty := ready_has_no_write safe ready
  cases step
  all_goals
    simp_all [StorageSafe, recordOffer, commitBinding, quarantine, serverRelease,
      isPersist, List.countP_append]

private theorem probe_preserves {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {address : Dhcp.IPv4} {result : ProbeResult} (step : ServerProbe c r s address result t)
    (safe : StorageSafe s) (ready : s.storage = .ready) : StorageSafe t := by
  have empty := ready_has_no_write safe ready
  cases step
  all_goals
    simp_all [StorageSafe, recordOffer, quarantine, isPersist, List.countP_append]

theorem transition_storage_safe {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {action : ServerAction} {observation : ServerObservation}
    (step : ServerTransition c r s action observation t) (safe : StorageSafe s) :
    StorageSafe t := by
  cases step with
  | tick => exact safe
  | receive receive ready _ => exact receive_preserves receive safe ready
  | probe ready _ probe => exact probe_preserves probe safe ready
  | busyReceive | busyProbe | fullReceive | fullProbe | drainEmpty => exact safe
  | stored waiting =>
    have empty : s.outputs.countP isPersist = 0 := by
      rcases safe.1 with empty | ⟨_, queued⟩
      · exact empty
      · rw [waiting] at queued
        cases queued
    simp [StorageSafe, List.countP_append, empty, safe.2]
  | drain output rest queue ordinary =>
    cases output <;> simp_all [StorageSafe, isPersist]
  | drainStore bindings unavailable rest queue queued =>
    simp only [StorageSafe, queue, List.countP_cons, isPersist, reduceIte] at safe
    simp only [StorageSafe]
    exact ⟨.inl (by omega), safe.2⟩

/-- Persistence requests cannot become undrainable behind a mismatched
storage phase, for any sequence of peer inputs and storage responses. -/
theorem run_storage_safe {c : ServerConfig} {r : Entropy} {now committed unavailable actions observations s}
    (run : ServerRun c r now committed unavailable actions observations s) : StorageSafe s := by
  induction run with
  | nil => simp [StorageSafe, serverInitial, serverTick]
  | append _ step ih => exact transition_storage_safe step ih

/-- A drain is enabled at every storage-safe state. -/
theorem drain_enabled {c : ServerConfig} {r : Entropy} {s : ServerState}
    (safe : StorageSafe s) :
    ∃ output next, ServerTransition c r s .drain (.output output) next := by
  cases queue : s.outputs with
  | nil => exact ⟨none, s, .drainEmpty s queue⟩
  | cons output rest =>
    cases output with
    | persist bindings unavailable =>
      have queued : s.storage = .queued := by
        rcases safe.1 with empty | ⟨_, queued⟩
        · simp [queue, isPersist] at empty
        · exact queued
      exact ⟨some (.persist bindings unavailable), _, .drainStore s _ _ rest queue queued⟩
    | send | checkAddress | noAddress | conflict | released =>
      exact ⟨some _, _, .drain s _ rest queue (by intros; simp)⟩

/-- A drain is enabled at the end state of every spec run. -/
theorem drain_enabled_run {c : ServerConfig} {r : Entropy}
    {now committed unavailable actions observations s}
    (run : ServerRun c r now committed unavailable actions observations s) :
    ∃ o t, ServerTransition c r s .drain o t :=
  let ⟨_, next, drain⟩ := drain_enabled (c := c) (r := r) (run_storage_safe run)
  ⟨_, next, drain⟩

/-- From every reachable server state, drain one output (or observe an
empty queue), then advance time. This includes queued and waiting writes;
neither operation depends on another datagram or on storage completion. -/
theorem reachable_drain_then_tick {c : ServerConfig} {r : Entropy}
    {now committed unavailable actions observations s}
    (run : ServerRun c r now committed unavailable actions observations s) (milliseconds : Nat) :
    ∃ output next, ServerTransition c r s .drain (.output output) next ∧
      ServerTransition c r next (.tick milliseconds) .consumed (serverTick next milliseconds) := by
  obtain ⟨output, next, drain⟩ := drain_enabled (run_storage_safe run)
  exact ⟨output, next, drain, .tick next milliseconds⟩

/-- The same progress property holds for the example's actual step
function at every state it reaches, rather than only as an existential
choice in the transition relation. A positive tick advances its clock. -/
theorem model_drain_then_tick {c : ServerConfig} {r : Entropy}
    {now committed unavailable s}
    (sound : c.Sound) (database : DatabaseSound now committed unavailable)
    (reachable : (Satisfiable.server c).Reachable c r now committed unavailable s)
    (milliseconds : Nat) :
    let result := (Satisfiable.server c).step r s .drain
    ∃ output, result.1 = some (.output output) ∧
      ServerTransition c r s .drain (.output output) result.2 ∧
      (Satisfiable.server c).step r result.2 (.tick milliseconds) =
        (some .consumed, serverTick result.2 milliseconds) := by
  obtain ⟨_, _, run⟩ := Satisfiable.server_reachable_run sound database reachable
  obtain ⟨output, next, drain⟩ := drain_enabled (run_storage_safe run)
  have enabled : ∃ o t, ServerTransition c r s .drain o t := ⟨_, next, drain⟩
  have actual := Satisfiable.serverStep_spec enabled
  have all : ∀ observation state, ServerTransition c r s .drain observation state →
      ∃ out, observation = .output out := by
    intro observation state step
    cases step <;> exact ⟨_, rfl⟩
  obtain ⟨out, observed⟩ := all _ _ actual
  have reported : (Satisfiable.server c).step r s .drain =
      (some (Satisfiable.serverStep c r s .drain).1, (Satisfiable.serverStep c r s .drain).2) :=
    Satisfiable.serverReport_enabled enabled
  simp only [reported]
  refine ⟨out, by rw [observed], observed ▸ actual, ?_⟩
  have ticked : ∃ o t, ServerTransition c r (Satisfiable.serverStep c r s .drain).2
      (.tick milliseconds) o t := ⟨_, _, .tick _ milliseconds⟩
  show Satisfiable.serverReport c r _ _ = _
  rw [Satisfiable.serverReport_enabled ticked]
  have tick : Satisfiable.serverStep c r (Satisfiable.serverStep c r s .drain).2
      (.tick milliseconds) =
      (.consumed, serverTick (Satisfiable.serverStep c r s .drain).2 milliseconds) := by
    apply Satisfiable.serverStep_eq (.tick _ milliseconds)
    intro observation state step
    cases step
    exact ⟨rfl, rfl⟩
  rw [tick]

#print axioms transition_storage_safe
#print axioms run_storage_safe
#print axioms drain_enabled_run
#print axioms reachable_drain_then_tick
#print axioms model_drain_then_tick

end DhcpEngineSpec.ServerProgress
