import Capacity

/-! Optional IPv4 resolution policy wraps the RFC machine. It counts only
requests actually drained towards the network. A failed internal advice
attempt stays pending while ordinary output draining remains available. -/

namespace LinkAdapters

open LinkEngineSpec

abbrev Counts := List (Bytes × Nat)

def pendingKeys (s : State) : List Bytes :=
  (s.arpPending.map (·.destination)).eraseDups

theorem eraseDups_length {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  match xs with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons]
    have shorter := List.length_filter_le (fun y => !(y == x)) xs
    have rest := eraseDups_length (xs.filter (fun y => !(y == x)))
    simp only [List.length_cons]
    omega
termination_by xs.length
decreasing_by have := List.length_filter_le (fun y => !(y == x)) xs; simp_all

def count (counts : Counts) (destination : Bytes) : Nat :=
  ((counts.find? fun entry => entry.1 == destination).map (·.2)).getD 0

/-- One bounded counter for each currently pending destination. No cache or
packet is copied into the adapter. A completed resolution retires its key. -/
def sync (probes : Nat) (s : State) (counts : Counts) : Counts :=
  (pendingKeys s).map fun key => (key, min (count counts key) (probes + 1))

structure GiveUp where
  engine : State
  counts : Counts := []
  deriving DecidableEq, Repr

/-- The suppressed output is a broadcast request beyond the selected retry
policy. Advice never suppresses a reply or an ARP validation unicast poll. -/
def observe (probes : Nat) (s : State) (counts : Counts) (o : Option Output) :
    Option Output × Counts :=
  let counts := sync probes s counts
  match o with
  | some (.arp destination packet) =>
    if destination == List.replicate 6 255 && packet.op == 1 &&
        (pendingKeys s).contains packet.tpa then
      let attempts := min (count counts packet.tpa + 1) (probes + 1)
      let counts := counts.map fun entry =>
        if entry.1 == packet.tpa then (entry.1, attempts) else entry
      (if probes < attempts then none else o, counts)
    else (o, counts)
  | some (.ipv4 _ packet) =>
    (o, counts.map fun entry => if entry.1 == packet.destination then (entry.1, 0) else entry)
  | some (.unresolved4 packet) =>
    (o, counts.map fun entry => if entry.1 == packet.destination then (entry.1, 0) else entry)
  | _ => (o, counts)

/-- At most one higher-layer advice action is attempted per external step.
If its complete effects do not fit, core admission leaves it unconsumed;
its counter remains due, and the caller can continue draining. -/
def settle (probes : Nat) (s : GiveUp) (c : Choices) : GiveUp :=
  let counts := sync probes s.engine s.counts
  match counts.find? (fun entry => probes < entry.2) with
  | none => ⟨s.engine, counts⟩
  | some entry =>
    let next := step s.engine (.arpFailure entry.1) c
    ⟨next.2, sync probes next.2 counts⟩

def giveUpStep (probes : Nat) (s : GiveUp) (a : Action) (c : Choices) :
    Option Output × GiveUp :=
  let next := step s.engine a c
  let observed := observe probes next.2 s.counts next.1
  (observed.1, settle probes ⟨next.2, observed.2⟩ c)

theorem sync_keys (probes : Nat) (s : State) (counts : Counts) :
    (sync probes s counts).map (·.1) = pendingKeys s := by
  simp [sync, List.map_map, Function.comp_def]

theorem sync_bound (probes : Nat) (s : State) (counts : Counts) :
    (sync probes s counts).length ≤ s.arpPending.length := by
  simp only [sync, List.length_map, pendingKeys]
  exact (eraseDups_length _).trans (by simp)

theorem sync_counter_bound (probes : Nat) (s : State) (counts : Counts)
    (entry : Bytes × Nat) (member : entry ∈ sync probes s counts) :
    entry.2 ≤ probes + 1 := by
  obtain ⟨key, _, rfl⟩ := List.mem_map.mp member
  exact Nat.min_le_right _ _

theorem settle_keys (probes : Nat) (s : GiveUp) (c : Choices) :
    ((settle probes s c).counts.map (·.1)) = pendingKeys (settle probes s c).engine := by
  unfold settle
  dsimp only
  split <;> exact sync_keys _ _ _

theorem settle_bound (probes : Nat) (s : GiveUp) (c : Choices) :
    (settle probes s c).counts.length ≤ (settle probes s c).engine.arpPending.length := by
  unfold settle
  dsimp only
  split <;> exact sync_bound _ _ _

theorem settle_counter_bound (probes : Nat) (s : GiveUp) (c : Choices)
    (entry : Bytes × Nat) (member : entry ∈ (settle probes s c).counts) :
    entry.2 ≤ probes + 1 := by
  unfold settle at member
  dsimp only at member
  split at member <;> exact sync_counter_bound _ _ _ _ member

/-- Adapter storage is bounded after every step, even if its input record
contained obsolete keys. The bound comes from core pending work. -/
theorem giveUp_memory (probes : Nat) (s : GiveUp) (a : Action) (c : Choices) :
    let next := (giveUpStep probes s a c).2
    next.counts.length ≤ next.engine.arpPending.length ∧
      next.counts.map (·.1) = pendingKeys next.engine ∧
      ∀ entry ∈ next.counts, entry.2 ≤ probes + 1 := by
  exact ⟨settle_bound _ _ _, settle_keys _ _ _, settle_counter_bound _ _ _⟩

/-- Every hidden state change is a real core transition, using only the
existing higher-layer advice action. The proof does not assume refinement. -/
theorem settle_run (probes : Nat) (s : GiveUp) (c : Choices) :
    ∃ actions observations,
      Run s.engine actions observations (settle probes s c).engine ∧
      (actions = [] ∨ ∃ destination, actions = [.arpFailure destination]) := by
  unfold settle
  dsimp only
  split
  · exact ⟨[], [], .nil _, Or.inl rfl⟩
  · rename_i entry _
    exact ⟨[.arpFailure entry.1], [(step s.engine (.arpFailure entry.1) c).1],
      .cons ⟨c, rfl⟩ (.nil _), Or.inr ⟨entry.1, rfl⟩⟩

theorem giveUp_step_run (probes : Nat) (s : GiveUp) (a : Action) (c : Choices) :
    ∃ advice observations,
      Run s.engine (a :: advice) observations (giveUpStep probes s a c).2.engine ∧
      (advice = [] ∨ ∃ destination, advice = [.arpFailure destination]) := by
  obtain ⟨actions, observations, run, shape⟩ := settle_run probes
    ⟨(step s.engine a c).2, (observe probes (step s.engine a c).2 s.counts
      (step s.engine a c).1).2⟩ c
  exact ⟨actions, (step s.engine a c).1 :: observations,
    .cons ⟨c, rfl⟩ run, shape⟩

/-- Suppression is restricted to an actual broadcast ARP request. All
non-ARP observations, replies, and unicast polls pass through unchanged. -/
theorem observe_suppressed (probes : Nat) (s : State) (counts : Counts) (o : Option Output)
    (different : (observe probes s counts o).1 ≠ o) :
    ∃ destination packet, o = some (.arp destination packet) ∧
      destination = List.replicate 6 255 ∧ packet.op = 1 ∧
      packet.tpa ∈ pendingKeys s ∧ (observe probes s counts o).1 = none := by
  cases o with
  | none => simp [observe] at different
  | some o =>
    cases o <;> simp only [observe] at different ⊢
    all_goals try exact False.elim (different rfl)
    rename_i destination packet
    by_cases guard : (destination == List.replicate 6 255 && packet.op == 1 &&
        (pendingKeys s).contains packet.tpa) = true
    · simp only [ite_eq_left guard] at different ⊢
      by_cases limit : probes < min (count (sync probes s counts) packet.tpa + 1) (probes + 1)
      · simp only [ite_eq_left limit] at different ⊢
        have condition := guard
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at condition
        exact ⟨destination, packet, rfl, condition.1.1, condition.1.2, condition.2, True.intro⟩
      · simp only [ite_eq_right limit] at different
        exact False.elim (different rfl)
    · simp only [ite_eq_right guard] at different
      exact False.elim (different rfl)

#print axioms giveUp_memory
#print axioms giveUp_step_run
#print axioms observe_suppressed

inductive AdapterOutput where
  | core (output : Output)
  | noRow4 (packet : Packet4)
  | noRow6 (packet : Packet6)
  deriving DecidableEq, Repr

structure DropWhenFull where
  inner : GiveUp
  dropped : UInt64 := 0
  deriving DecidableEq, Repr

/-- Saturating telemetry cannot itself grow without bound under a flood. -/
def recordDrop (s : DropWhenFull) : DropWhenFull :=
  { s with dropped := if s.dropped = 18446744073709551615 then s.dropped else s.dropped + 1 }

def peerInput : Action → Bool
  | .arp _ | .nd .. => true
  | _ => false

/-- A refused send is returned directly to its owner. This distinguishes
row pressure from output backpressure, which must keep the send pending. -/
def refusedSend (s : State) (a : Action) (c : Choices) : Option AdapterOutput :=
  let next := (effects s a c).2
  if next.out.length ≤ next.config.outputCapacity ∧
      next.config.workCapacity < workReserve next then
    match a with
    | .send4 packet => some (.noRow4 packet)
    | .send6 packet => some (.noRow6 packet)
    | _ => none
  else none

/-- This adapter consumes only the row refusal. Output backpressure keeps
the input with the caller. The inner GiveUp policy remains an independent
machine; successful inputs use its step without duplicating its counters. -/
def dropWhenFullStep (probes : Nat) (s : DropWhenFull) (a : Action) (c : Choices) :
    Option AdapterOutput × DropWhenFull :=
  if peerInput a && (step s.inner.engine a c).1 == some .full then
    (none, recordDrop s)
  else if (refusedSend s.inner.engine a c).isSome then
    (refusedSend s.inner.engine a c, recordDrop s)
  else
    let next := giveUpStep probes s.inner a c
    (next.1.map AdapterOutput.core, { s with inner := next.2 })

/-- A discarded input preserves the complete wrapped state, not merely a
view of its caches. Only the finite telemetry counter can change. -/
theorem drop_changes_only_counter (probes : Nat) (s : DropWhenFull) (a : Action) (c : Choices)
    (full : (peerInput a && ((step s.inner.engine a c).1 == some .full)) = true) :
    (dropWhenFullStep probes s a c).1 = none ∧
      (dropWhenFullStep probes s a c).2.inner = s.inner := by
  simp [dropWhenFullStep, full, recordDrop]

/-- Stacking the policies preserves the core transition relation. A drop
is network loss (zero core actions); GiveUp adds only higher-layer advice. -/
theorem stacked_step_run (probes : Nat) (s : DropWhenFull) (a : Action) (c : Choices) :
    ∃ actions observations,
      Run s.inner.engine actions observations (dropWhenFullStep probes s a c).2.inner.engine ∧
      (actions = [] ∨ ∃ advice, actions = a :: advice ∧
        (advice = [] ∨ ∃ destination, advice = [.arpFailure destination])) := by
  unfold dropWhenFullStep
  split
  · exact ⟨[], [], .nil _, Or.inl rfl⟩
  · split
    · exact ⟨[], [], .nil _, Or.inl rfl⟩
    · obtain ⟨advice, observations, run, shape⟩ := giveUp_step_run probes s.inner a c
      exact ⟨a :: advice, observations, run, Or.inr ⟨advice, rfl, shape⟩⟩

def CountersBounded (probes : Nat) (s : GiveUp) : Prop :=
  s.counts.length ≤ s.engine.arpPending.length ∧
    s.counts.map (·.1) = pendingKeys s.engine ∧
    ∀ entry ∈ s.counts, entry.2 ≤ probes + 1

def start (config : Config) (c : Choices) : DropWhenFull :=
  ⟨⟨LinkEngineSpec.initial config c, []⟩, 0⟩

set_option maxHeartbeats 1000000 in
theorem start_counters (probes : Nat) (config : Config) (c : Choices) :
    CountersBounded probes (start config c).inner := by
  have pending : pendingKeys (LinkEngineSpec.initial config c) = [] := by
    unfold pendingKeys LinkEngineSpec.initial installAddress
    dsimp only
    split_ifs <;> rfl
  simp only [CountersBounded, start]
  exact ⟨Nat.zero_le _, pending.symm, by simp⟩

theorem stacked_memory (probes : Nat) (s : DropWhenFull) (a : Action) (c : Choices)
    (before : CountersBounded probes s.inner) :
    CountersBounded probes (dropWhenFullStep probes s a c).2.inner := by
  unfold dropWhenFullStep
  split
  · exact before
  · split
    · exact before
    · exact giveUp_memory _ _ _ _

inductive Execution (probes : Nat) : DropWhenFull → DropWhenFull → Prop where
  | nil (s) : Execution probes s s
  | cons {s t u} (a : Action) (c : Choices) :
      (dropWhenFullStep probes s a c).2 = t → Execution probes t u → Execution probes s u

theorem execution_refines {probes : Nat} {s t : DropWhenFull} (run : Execution probes s t) :
    ∃ actions observations, Run s.inner.engine actions observations t.inner.engine := by
  induction run with
  | nil => exact ⟨[], [], .nil _⟩
  | @cons s t u a c next rest ih =>
    obtain ⟨actions, observations, first, _⟩ := stacked_step_run probes s a c
    rw [next] at first
    obtain ⟨tailActions, tailObservations, tail⟩ := ih
    exact ⟨actions ++ tailActions, observations ++ tailObservations,
      LinkCapacity.run_append first tail⟩

theorem execution_memory {probes : Nat} {s t : DropWhenFull} (run : Execution probes s t)
    (before : CountersBounded probes s.inner) : CountersBounded probes t.inner := by
  induction run with
  | nil => exact before
  | @cons s t u a c next rest ih =>
    apply ih
    have bounded := stacked_memory probes s a c before
    rw [next] at bounded
    exact bounded

/-- All core memory bounds carry through an arbitrary stacked execution;
adapter counters use no additional peer-controlled storage limit. -/
theorem execution_core_bounds {probes : Nat} {s t : DropWhenFull}
    (run : Execution probes s t) (start : Initial s.inner.engine) :
    workReserve t.inner.engine ≤ t.inner.engine.config.workCapacity ∧
      t.inner.engine.out.length ≤ t.inner.engine.config.outputCapacity := by
  obtain ⟨actions, observations, coreRun⟩ := execution_refines run
  obtain ⟨work, output, _⟩ := LinkCapacity.reachable_resources start coreRun
  exact ⟨work, output⟩

set_option maxHeartbeats 1000000 in
/-- The complete stacked memory result starts at the actual constructor.
No premise assumes that adapter counters or future effects fit. -/
theorem initialized_execution_memory {probes : Nat} {config : Config} {c : Choices}
    {t : DropWhenFull} (valid : config.Valid) (run : Execution probes (start config c) t) :
    CountersBounded probes t.inner ∧
      workReserve t.inner.engine ≤ t.inner.engine.config.workCapacity ∧
      t.inner.engine.out.length ≤ t.inner.engine.config.outputCapacity := by
  have coreStart : Initial (LinkEngineSpec.initial config c) := ⟨config, c, valid, rfl⟩
  have counters := execution_memory (s := start config c) (t := t) run
    (start_counters probes config c)
  have bounds := execution_core_bounds (s := start config c) (t := t) run
    (by simpa only [start] using coreStart)
  exact ⟨counters, bounds⟩

#print axioms execution_refines
#print axioms execution_memory
#print axioms execution_core_bounds
#print axioms initialized_execution_memory

def request4 : Output := .arp (List.replicate 6 255)
  { hrd := 1, pro := 0x0800, op := 1, sha := Examples.config.mac.toList,
    spa := Examples.data4.source, tha := Examples.config.arpRequestHardware.toList,
    tpa := Examples.data4.destination }

/-- The third request is forwarded; the fourth triggers the optional
policy. Both examples use a destination that really has waiting packets. -/
example : (observe 3 Examples.requested [(Examples.data4.destination, 2)]
    (some request4)).1 = some request4 := by decide

example : (observe 3 Examples.requested [(Examples.data4.destination, 3)]
    (some request4)).1 = none := by decide

/-- A unicast validation poll is independent of unresolved-packet retry
policy, even when its destination's request counter has reached the limit. -/
example :
    let poll := some (Output.arp Link.Examples.yMac.toList Examples.request)
    (observe 0 Examples.requested [(Examples.data4.destination, 1)] poll).1 = poll := by decide

/-- Full storage can discard a peer frame without mutating either the RFC
machine or the independently stacked resolution counters. -/
example :
    let before : DropWhenFull := ⟨⟨initial { Examples.config with workCapacity := 11 }
      Examples.choices, []⟩, 0⟩
    let next := dropWhenFullStep 3 before (.arp Examples.reply) Examples.choices
    next.1 = none ∧ next.2.inner = before.inner ∧ next.2.dropped = 1 := by decide

example :
    let before : DropWhenFull := ⟨⟨initial { Examples.config with workCapacity := 11 }
      Examples.choices, []⟩, 0⟩
    let next := dropWhenFullStep 3 before (.send4 Examples.data4) Examples.choices
    next.1 = some (.noRow4 Examples.data4) ∧
      next.2.inner = before.inner ∧ next.2.dropped = 1 := by decide

/-- A zero-retry policy suppresses the first request and uses real
higher-layer advice to return the waiting packet. No packet is copied or
silently removed by the adapter. -/
example :
    let before : GiveUp := ⟨{ Examples.requested with out := [request4] }, []⟩
    let next := giveUpStep 0 before .drain Examples.choices
    next.1 = none ∧ next.2.engine.arpPending = [] ∧
      next.2.engine.out = [.unresolved4 Examples.data4] ∧ next.2.counts = [] := by decide

end LinkAdapters
