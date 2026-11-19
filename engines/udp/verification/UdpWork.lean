import UdpSpecDone

/-! # Work of UDP transitions

`run_work_bound` is the end-to-end specification result: a run from a
configured start has at most a linear byte charge plus a fixed charge per
event, with the latter depending only on trusted configuration.

The units are byte visits, fixed-width comparisons, queue cells and table
rows. Table searches charge a complete pass, including vacant rows and
the final test; early exits save work. The row charge covers sixteen-octet
addresses, tags and ports, including constructing canonical order keys.
Queue accounting includes computing the lengths
of held payloads in the list-based spec; Rust caches these lengths. Binding
charges the full ephemeral search and quadratic canonical enumeration in
the spec, and queue initialization/removal in Rust. None of these charges
depends on how many inputs have previously arrived.

`rows` and `cells` name physical table and queue sizes, so the charge also
covers sparse tables and unused queue storage in translated Rust. IP
service calls, buffer access and source polling are primitive operations:
their trusted implementations' internal work is outside UDP. Byte-slice
buffers are used by the closed translated engine. This is an abstract work
measure, not a bound on compiler instructions, allocation or wall time.
-/

namespace UdpSpec

/-- Count queue-cell visits and payload-length traversals. Opaque options
and ICMP quotations are retained by reference and are never rescanned. -/
def queueWork : List Delivery → Nat
  | [] => 0
  | .datagram r :: rest => 1 + r.payload.length + queueWork rest
  | .icmpError _ :: rest => 1 + queueWork rest

theorem queueWork_bound (s : State) (b : Binding) :
    queueWork (s.inbox b) ≤ (s.inbox b).length + used s b := by
  unfold used
  generalize s.inbox b = q
  induction q with
  | nil => simp [queueWork]
  | cons d rest ih => cases d <;> simp_all [queueWork] <;> omega

/-- Work of looking up and appending/accounting for one selected inbox. -/
def inboxWork (s : State) (address : Address) (port : Nat) : Nat :=
  match lookup s address port with
  | none => 0
  | some b => 2 * queueWork (s.inbox b) + 1

def queueBudget (s : State) : Nat :=
  2 * (s.receiveBuffer / 8 + s.reportCapacity + s.receiveBuffer) + 1

theorem inboxWork_bound {s : State} (h : Bounded s) (address : Address) (port : Nat) :
    inboxWork s address port ≤ queueBudget s := by
  unfold inboxWork
  split
  · simp [queueBudget]
  · rename_i b _
    have hq := queueWork_bound s b
    have hl := h.inbox_length b
    have hd := h.data b
    unfold queueBudget
    omega

/-- Each physical table pass visits every row at most once. -/
def tableWork (rows : Nat) : Nat := 64 * (rows + 1)

/-- Inclusive configured search interval; it is never replaced by a
policy cap. Port zero may require this many table searches. -/
def PortRange.count (r : PortRange) : Nat := r.high.val + 1 - r.low.val

/-- Full search charge, including failed probes and the last free port.
This recurrence records a separate table pass for every candidate. -/
def probeWork (rows : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tableWork rows + 1 + probeWork rows n

theorem probeWork_eq (rows n : Nat) : probeWork rows n = n * (tableWork rows + 1) := by
  induction n with
  | zero => simp [probeWork]
  | succ n ih => simp [probeWork, ih, Nat.add_mul, Nat.add_comm]

/-- Sorting a canonical binding enumeration charges at most one scan of
the already sorted suffix per insertion. Runtime insertion is cheaper. -/
def orderWork : Nat → Nat
  | 0 => 0
  | n + 1 => tableWork n + orderWork n

theorem orderWork_bound (n : Nat) : orderWork n ≤ 64 * (n + 1) * (n + 1) := by
  induction n with
  | zero => simp [orderWork]
  | succ n ih =>
    simp only [orderWork, tableWork]
    nlinarith

/-- Number of externally offered octets, including malformed inputs and
refused sends. No validation hypothesis is needed for the work theorem. -/
def Action.workOctets : Action → Nat
  | .ipStep (some i) => i.octets
  | .userStep (some (.send c)) => c.payload.length + c.options.length
  | _ => 0

def ipWork (s : State) (i : IpInput) : Nat :=
  256 + 16 * i.octets + 2 * tableWork s.socketCapacity +
    match i with
    | .datagram p =>
      match validate s.requireChecksum p with
      | .error _ => 0
      | .ok h => inboxWork s p.specificDestination h.dstPort
    | .icmp e =>
      match e.quoted with
      | a :: b :: _ => inboxWork s e.localAddress (word a b)
      | _ => 0

def commandWork (cells : Nat) (s : State) : Command → Nat
  | .bind _ _ =>
      256 + 17 * s.addresses.length + cells +
        probeWork s.socketCapacity s.ephemeralPorts.count +
        2 * tableWork s.socketCapacity + orderWork (s.bound.length + 1)
  | .unbind _ => 256 + tableWork s.socketCapacity + cells
  | .send c => 256 + 16 * (c.payload.length + c.options.length) +
      tableWork s.socketCapacity + 17 * s.addresses.length
  | _ => 256

/-- Work charged to each kind of public operation. Bytes are scanned a
constant number of times and binding searches occur outside byte loops. -/
def Action.work (cells : Nat) (s : State) : Action → Nat
  | .ipStep none => 1
  | .ipStep (some i) => ipWork s i
  | .userStep none => 1
  | .userStep (some c) => if userRoom s then commandWork cells s c else 1
  | .drainUser _ => 256 + tableWork s.socketCapacity
  | .drainAnswer => 1
  | .drainIp => 256
  | .setHost _ => 256

/-- The fixed charge per event from the settings. The host's address list,
which the host may change, is charged per event on top (`step_work_bound`). -/
def eventBudget (cells : Nat) (s : State) : Nat :=
  1024 + cells +
    probeWork s.socketCapacity s.ephemeralPorts.count +
    4 * tableWork s.socketCapacity +
    64 * (s.socketCapacity + 2) * (s.socketCapacity + 2) + queueBudget s

theorem ipWork_bound {s : State} (h : Bounded s) (i : IpInput) :
    ipWork s i ≤ 16 * i.octets + 256 + 2 * tableWork s.socketCapacity + queueBudget s := by
  have hb : ∀ a p, inboxWork s a p ≤ queueBudget s := inboxWork_bound h
  cases i with
  | datagram p =>
    simp only [ipWork]
    split
    · omega
    · rename_i h' _
      have := hb p.specificDestination h'.dstPort
      omega
  | icmp e =>
    simp only [ipWork]
    split
    · rename_i a b rest _
      have := hb e.localAddress (word a b)
      omega
    · omega

theorem commandWork_bound {s : State} (h : Bounded s) (cells : Nat) (c : Command) :
    commandWork cells s c ≤ eventBudget cells s + 17 * s.addresses.length +
      16 * (Action.userStep (some c)).workOctets := by
  have ho := orderWork_bound (s.bound.length + 1)
  have ht := h.table
  have hs : 64 * (s.bound.length + 1 + 1) * (s.bound.length + 1 + 1) ≤
      64 * (s.socketCapacity + 2) * (s.socketCapacity + 2) := by
    have le : s.bound.length + 1 + 1 ≤ s.socketCapacity + 2 := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 64 le) le
  cases c <;> simp only [commandWork, Action.workOctets, eventBudget] <;> omega

theorem step_work_bound {s t : State} {a : Action} {o : Observation}
    (_step : Transition s a o t) (h : Bounded s) (cells : Nat) :
    a.work cells s ≤ eventBudget cells s + 17 * s.addresses.length + 16 * a.workOctets := by
  cases a with
  | ipStep i =>
    cases i with
    | none => simp [Action.work, Action.workOctets, eventBudget]; omega
    | some i =>
      have hb := ipWork_bound h i
      simp only [Action.work, Action.workOctets, eventBudget]
      omega
  | userStep c =>
    cases c with
    | none => simp [Action.work, Action.workOctets, eventBudget]; omega
    | some c =>
      have hb := commandWork_bound h cells c
      simp only [Action.work]
      split
      · exact hb
      · unfold eventBudget; omega
  | drainUser b => simp [Action.work, Action.workOctets, eventBudget]; omega
  | drainAnswer => simp [Action.work, Action.workOctets, eventBudget]; omega
  | drainIp => simp [Action.work, Action.workOctets, eventBudget]; omega
  | setHost v => simp [Action.work, Action.workOctets, eventBudget]; omega

/-- A work-labelled step is exactly an engine step with its workload.
No transition is removed and no input size restriction is added. -/
def WorkTransition (cells : Nat) (s : State) (a : Action) (o : Observation) (t : State)
    (work : Nat) : Prop := Transition s a o t ∧ work = a.work cells s

inductive WorkRun (cells : Nat) : State → List Action → List Observation → State → Nat → Prop where
  | nil (s : State) : WorkRun cells s [] [] s 0
  | cons {s u t : State} {a : Action} {o : Observation} {acts : List Action}
      {obs : List Observation} {w v : Nat} :
      WorkTransition cells s a o u w → WorkRun cells u acts obs t v →
      WorkRun cells s (a :: acts) (o :: obs) t (w + v)

theorem Transition.ephemeral {s t : State} {a : Action} {o : Observation}
    (h : Transition s a o t) : t.ephemeralPorts = s.ephemeralPorts := by
  cases h <;>
    first
    | rfl
    | (simp only [UdpSpec.ipInput, receive, receiveIcmp, unreachable, release, drop, enqueue]
       repeat' split
       all_goals rfl)
    | (simp only [userOutput, ipOutput]; repeat' split; all_goals rfl)
    | exact (setHost_keeps _ _).2.2.2.2.2.2.2.1

theorem Transition.eventBudget {s t : State} {a : Action} {o : Observation}
    (h : Transition s a o t) (cells : Nat) : eventBudget cells t = eventBudget cells s := by
  obtain ⟨hc, hd, hr, -⟩ := h.fixed
  simp only [UdpSpec.eventBudget, queueBudget, hc, hd, hr, h.ephemeral]

/-- Every view the host gives in `acts`, and its view before them, list at
most `n` addresses. -/
def HostWithin (n : Nat) (v : HostView) (acts : List Action) : Prop :=
  v.addresses.length ≤ n ∧ ∀ w, Action.setHost w ∈ acts → w.addresses.length ≤ n

theorem HostWithin.tail {n : Nat} {v : HostView} {a : Action} {acts : List Action}
    (h : HostWithin n v (a :: acts)) : HostWithin n (a.viewAfter v) acts := by
  refine ⟨?_, fun w hw => h.2 w (List.mem_cons_of_mem _ hw)⟩
  cases a with
  | setHost w => exact h.2 w List.mem_cons_self
  | _ => exact h.1

theorem Run.with_work {s t : State} {acts : List Action} {obs : List Observation}
    (run : Run s acts obs t) (cells : Nat) : ∃ w, WorkRun cells s acts obs t w := by
  induction run with
  | nil => exact ⟨0, .nil _⟩
  | cons step _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, .cons ⟨step, rfl⟩ hw⟩

theorem WorkRun.erase {cells : Nat} {s t : State} {acts : List Action}
    {obs : List Observation} {w : Nat} (run : WorkRun cells s acts obs t w) : Run s acts obs t := by
  induction run with
  | nil => exact .nil _
  | cons step _ ih => exact .cons step.1 ih

theorem WorkRun.bound {cells : Nat} {s t : State} {acts : List Action}
    {obs : List Observation} {w : Nat} (run : WorkRun cells s acts obs t w) (h : Bounded s)
    {n : Nat} (within : HostWithin n s.view acts) :
    w ≤ acts.length * (eventBudget cells s + 17 * n) + 16 * (acts.map Action.workOctets).sum := by
  induction run with
  | nil => simp
  | @cons s u t a o acts obs w v step tail ih =>
    have hb := step_work_bound step.1 h cells
    have hi := ih (step.1.bounded h) (by rw [step.1.view]; exact within.tail)
    rw [step.1.eventBudget cells] at hi
    have hn : s.addresses.length ≤ n := within.1
    rw [step.2]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 17 * s.addresses.length ≤ 17 * n := Nat.mul_le_mul_left 17 hn
    generalize hK : eventBudget cells s + 17 * n = K at hi ⊢
    rw [Nat.add_one_mul, Nat.mul_add 16]
    omega

/-- Every behavior of the engine, including rejected and empty events,
admits the work bound. It holds for arbitrary trusted configurations: `n`
bounds the length of every address list the host gives. -/
theorem run_work_bound (cells : Nat) (c : Config) (addresses : List Address) (ip : IpServices)
    {acts : List Action} {obs : List Observation} {t : State}
    (run : Run (c.start addresses ip) acts obs t) {n : Nat}
    (within : HostWithin n ⟨addresses, ip⟩ acts) :
    ∃ w, WorkRun cells (c.start addresses ip) acts obs t w ∧
      w ≤ acts.length * (eventBudget cells (c.start addresses ip) + 17 * n) +
        16 * (acts.map Action.workOctets).sum := by
  obtain ⟨w, hw⟩ := run.with_work cells
  exact ⟨w, hw, hw.bound (start_bounded c addresses ip) within⟩

#print axioms step_work_bound
#print axioms run_work_bound

end UdpSpec
