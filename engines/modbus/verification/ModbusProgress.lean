import ModbusEngineSpec

/-! TCP guide 4.4.2.5 requires a ready server reply to be handed to TCP management.
The current fairness interface permits a busy reply to refill the sole TCP output
slot before the ready reply can be scheduled. -/

namespace ModbusEngineImpossibility

open Spec Modbus

def opened (data : Spec.DataModel) : State :=
  { initial data with
    nextConnection := 1
    connections := [⟨0, 0, 502, 1025, .server, true⟩] }

def slot : Slot :=
  ⟨0, 0, 0, Wire.byte 255, .ready (.exception 135 1)⟩

def idle (data : Spec.DataModel) : State :=
  { opened data with nextKey := 1, slots := [slot] }

def busy : TcpOutput :=
  responseOutput none 0 0 (Wire.byte 255) (.exception 135 6)

def full (data : Spec.DataModel) : State :=
  { idle data with tcp := [busy] }

def serial : Input :=
  .indication 0 ⟨0, 0, Wire.byte 255, .serialOnly 7⟩

theorem step_open (c : Config) (data : Spec.DataModel)
    (listen : 502 ∈ c.transport.listeningPorts) :
    Transition c (initial data) (.opened 0 0 502 1025 .server) .none
      (opened data) := by
  simpa [opened, initial] using
    (Transition.opened (c := c) (initial data) 0 0 502 1025 .server
      (by simp [initial]) listen)

theorem step_serial (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) :
    Transition c (opened data) serial .none (idle data) := by
  have live : Open (opened data) 0 .server := by
    simp [Open, opened, initial]
  have room : (opened data).slots.length < c.serverLimit := by
    simp [opened, initial, serverOne]
  have outputRoom : TcpRoom c (opened data) := by
    simpa [TcpRoom, opened, initial] using c.tcpPositive
  simpa [serial, idle, opened, initial, refuse, slot] using
    (Transition.serialOnly (c := c) (opened data) 0 0 (Wire.byte 255) 7
      live (by simp) room outputRoom)

theorem step_busy (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) :
    Transition c (idle data) serial .none (full data) := by
  have live : Open (idle data) 0 .server := by
    simp [Open, idle, opened, initial]
  have h := Transition.busySerial (c := c) (idle data) 0 0 (Wire.byte 255) 7
    live (by simp) (by simp [idle, serverOne])
    (by simpa [TcpRoom, idle, opened, initial] using c.tcpPositive)
  simpa [serial, full, idle, opened, initial, busy, responseOutput] using h

theorem step_drain (c : Config) (data : Spec.DataModel) :
    Transition c (full data) .drainTcp (.tcp (some busy)) (idle data) := by
  simpa [full, idle, opened, initial, drainTcp, busy, responseOutput] using
    (Transition.drainTcp (c := c) (full data))

theorem full_internal_stutters (c : Config) (data : Spec.DataModel)
    (tcpOne : c.tcpLimit = 1) (i : Input) (o : Observation) (t : State)
    (hi : i.isInternal = true) (h : Transition c (full data) i o t) :
    t = full data := by
  have noWaiting : ∀ sl q, ¬Waiting (full data) sl q := by
    intro sl q hw
    rcases hw with ⟨hs, hp, _⟩
    simp [full, idle, opened, initial] at hs
    subst sl
    cases hp
  cases h <;> simp_all [Input.isInternal, TcpRoom, full, idle,
    opened, initial, Stale, slot]

theorem open_unique (c : Config) (data : Spec.DataModel) (o : Observation)
    (t : State) (h : Transition c (initial data)
      (.opened 0 0 502 1025 .server) o t) :
    o = .none ∧ t = opened data := by
  cases h
  simp_all [opened, initial]

theorem serial_unique (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) (o : Observation) (t : State)
    (h : Transition c (opened data) serial o t) :
    o = .none ∧ t = idle data := by
  cases h <;> simp_all [opened, idle, initial, Open, refuse,
    slot, TcpRoom]

theorem busy_unique (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) (o : Observation) (t : State)
    (h : Transition c (idle data) serial o t) :
    o = .none ∧ t = full data := by
  cases h <;> simp_all [opened, idle, initial, full, Open,
    busy, responseOutput, slot, TcpRoom]

theorem drain_unique (c : Config) (data : Spec.DataModel) (o : Observation)
    (t : State) (h : Transition c (full data) .drainTcp o t) :
    o = .tcp (some busy) ∧ t = idle data := by
  cases h
  simp [full, idle, opened, initial, drainTcp, busy, responseOutput]

theorem empty_confirmation_unique (c : Config) (data : Spec.DataModel)
    (o : Observation) (t : State)
    (h : Transition c (full data) .drainConfirmation o t) :
    o = .confirmation none ∧ t = full data := by
  cases h
  simp [full, idle, opened, initial]

variable {σ : Type}

open Spec.Interface

def offered (e : Engine σ) (s : σ) : Input :=
  (e.internal s).getD .drainConfirmation

theorem offered_full (c : Config) (data : Spec.DataModel)
    (tcpOne : c.tcpLimit = 1) (e : Engine σ)
    (h : EngineObligations c e) (s : σ)
    (reach : e.Reachable c s) (view : e.view s = full data) :
    Enabled c (e.view s) (offered e s) ∧
      e.view (e.step s (offered e s)).2 = full data := by
  cases hi : e.internal s with
  | none =>
    have enabled : Enabled c (e.view s) (.drainConfirmation) := by
      rw [view]
      exact ⟨_, _, Transition.drainConfirmation _⟩
    have step := h.step s .drainConfirmation reach enabled
    have result := (empty_confirmation_unique c data _ _
      (view ▸ step)).2
    simpa [offered, hi] using And.intro enabled result
  | some i =>
    obtain ⟨internal, enabled⟩ := h.internal s i reach hi
    have step := h.step s i reach enabled
    have result := full_internal_stutters c data tcpOne i _ _ internal
      (view ▸ step)
    simpa [offered, hi] using And.intro enabled result

def scheduleInput (e : Engine σ) : Nat → σ → Input
  | 0, _ => .opened 0 0 502 1025 .server
  | 1, _ => serial
  | 2, _ => serial
  | n + 3, s => if n % 3 = 0 then offered e s
      else if n % 3 = 1 then .drainTcp else serial

def traceStates (e : Engine σ) (data : Spec.DataModel) : Nat → σ
  | 0 => e.start data
  | n + 1 => (e.step (traceStates e data n)
      (scheduleInput e n (traceStates e data n))).2

def traceInputs (e : Engine σ) (data : Spec.DataModel) (n : Nat) : Input :=
  scheduleInput e n (traceStates e data n)

def target (data : Spec.DataModel) : Nat → State
  | 0 => initial data
  | 1 => opened data
  | 2 => idle data
  | n + 3 => if n % 3 = 2 then idle data else full data

theorem successor (c : Config) (data : Spec.DataModel)
    (listen : 502 ∈ c.transport.listeningPorts)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1)
    (e : Engine σ) (h : EngineObligations c e)
    (n : Nat) (s : σ) (reach : e.Reachable c s)
    (view : e.view s = target data n) :
    Enabled c (e.view s) (scheduleInput e n s) ∧
      e.view (e.step s (scheduleInput e n s)).2 = target data (n + 1) := by
  match n with
  | 0 =>
    have en : Enabled c (e.view s) (.opened 0 0 502 1025 .server) := by
      rw [view]
      exact ⟨_, _, step_open c data listen⟩
    have tr := h.step s (.opened 0 0 502 1025 .server) reach en
    have result := (open_unique c data _ _ (view ▸ tr)).2
    simpa [scheduleInput, target] using And.intro en result
  | 1 =>
    have en : Enabled c (e.view s) serial := by
      rw [view]
      exact ⟨_, _, step_serial c data serverOne⟩
    have tr := h.step s serial reach en
    have result := (serial_unique c data serverOne _ _ (view ▸ tr)).2
    simpa [scheduleInput, target] using And.intro en result
  | 2 =>
    have en : Enabled c (e.view s) serial := by
      rw [view]
      exact ⟨_, _, step_busy c data serverOne⟩
    have tr := h.step s serial reach en
    have result := (busy_unique c data serverOne _ _ (view ▸ tr)).2
    simpa [scheduleInput, target] using And.intro en result
  | k + 3 =>
    by_cases z : k % 3 = 0
    · have current : e.view s = full data := by
        simpa [target, z] using view
      obtain ⟨en, result⟩ := offered_full c data tcpOne e h s reach current
      have next : (k + 1) % 3 ≠ 2 := by omega
      simpa [scheduleInput, target, z, next, Nat.add_assoc] using
        And.intro en result
    · by_cases o : k % 3 = 1
      · have current : e.view s = full data := by
          have notTwo : k % 3 ≠ 2 := by omega
          simpa [target, notTwo] using view
        have en : Enabled c (e.view s) .drainTcp := by
          rw [current]
          exact ⟨_, _, step_drain c data⟩
        have tr := h.step s .drainTcp reach en
        have result := (drain_unique c data _ _ (current ▸ tr)).2
        have next : (k + 1) % 3 = 2 := by omega
        simpa [scheduleInput, target, z, o, next, Nat.add_assoc] using
          And.intro en result

      · have two : k % 3 = 2 := by omega
        have current : e.view s = idle data := by
          simpa [target, two] using view
        have en : Enabled c (e.view s) serial := by
          rw [current]
          exact ⟨_, _, step_busy c data serverOne⟩
        have tr := h.step s serial reach en
        have result := (busy_unique c data serverOne _ _ (current ▸ tr)).2
        have next : (k + 1) % 3 ≠ 2 := by omega
        simpa [scheduleInput, target, z, o, next, Nat.add_assoc] using
          And.intro en result

theorem trace_invariant (c : Config) (data : Spec.DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification)
    (listen : 502 ∈ c.transport.listeningPorts)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1)
    (e : Engine σ) (h : EngineObligations c e) (n : Nat) :
    e.Reachable c (traceStates e data n) ∧
      e.view (traceStates e data n) = target data n := by
  induction n with
  | zero =>
    exact ⟨Engine.Reachable.start data valid,
      by simpa [traceStates, target] using h.start data valid⟩
  | succ n ih =>
    obtain ⟨reach, view⟩ := ih
    obtain ⟨en, next⟩ := successor c data listen serverOne tcpOne e h n
      (traceStates e data n) reach view
    exact ⟨by simpa [traceStates] using
      (Engine.Reachable.step (traceStates e data n)
        (scheduleInput e n (traceStates e data n)) reach en),
      by simpa [traceStates] using next⟩

theorem engine_trace (c : Config) (data : Spec.DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification)
    (listen : 502 ∈ c.transport.listeningPorts)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1)
    (e : Engine σ) (h : EngineObligations c e) :
    e.Trace c data (traceStates e data) (traceInputs e data) := by
  refine ⟨valid, rfl, ?_, ?_⟩
  · intro n
    obtain ⟨reach, view⟩ := trace_invariant c data valid listen serverOne tcpOne e h n
    exact (successor c data listen serverOne tcpOne e h n
      (traceStates e data n) reach view).1
  · intro n
    rfl

theorem target_queues_empty (data : Spec.DataModel) (n : Nat) :
    (target data n).backend = [] ∧ (target data n).confirmations = [] := by
  match n with
  | 0 => simp [target, initial]
  | 1 => simp [target, opened, initial]
  | 2 => simp [target, idle, opened, initial]
  | k + 3 =>
    by_cases two : k % 3 = 2
    · simp [target, two, idle, opened, initial]
    · simp [target, two, full, idle, opened, initial]

theorem consumers (c : Config) (data : Spec.DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification)
    (listen : 502 ∈ c.transport.listeningPorts)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1)
    (e : Engine σ) (h : EngineObligations c e) :
    ConsumersFair (fun n => e.view (traceStates e data n)) (traceInputs e data) := by
  constructor
  · intro n
    refine ⟨3 * n + 4, by omega, Or.inr ?_⟩
    simp [traceInputs, scheduleInput]
  constructor
  · intro n
    refine ⟨n, Nat.le_refl _, Or.inl ?_⟩
    change (e.view (traceStates e data n)).backend = []
    rw [(trace_invariant c data valid listen serverOne tcpOne e h n).2]
    exact (target_queues_empty data n).1
  · intro n
    refine ⟨n, Nat.le_refl _, Or.inl ?_⟩
    change (e.view (traceStates e data n)).confirmations = []
    rw [(trace_invariant c data valid listen serverOne tcpOne e h n).2]
    exact (target_queues_empty data n).2

theorem internal_fair (e : Engine σ) (data : Spec.DataModel) :
    e.InternalFair (traceStates e data) (traceInputs e data) := by
  intro n
  refine ⟨3 * n + 3, by omega, ?_⟩
  cases hi : e.internal (traceStates e data (3 * n + 3)) with
  | none => exact Or.inl rfl
  | some i =>
    right
    simp [traceInputs, scheduleInput, offered, hi]

theorem target_slot (data : Spec.DataModel) (n : Nat) (hn : 2 ≤ n) :
    slot ∈ (target data n).slots := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => simp [target, idle]
  | k + 3 =>
    by_cases two : k % 3 = 2
    · simp [target, two, idle]
    · simp [target, two, full, idle]

theorem not_engine_progress (c : Config) (data : Spec.DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification)
    (listen : 502 ∈ c.transport.listeningPorts)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1)
    (e : Engine σ) (h : EngineObligations c e) :
    ¬Progress c (fun n => e.view (traceStates e data n)) := by
  intro hp
  have atTwo : slot ∈ (e.view (traceStates e data 2)).slots := by
    rw [(trace_invariant c data valid listen serverOne tcpOne e h 2).2]
    exact target_slot data 2 (by omega)
  obtain ⟨m, hm, gone⟩ := hp.2.1 2 slot (.exception 135 1) atTwo rfl
  apply gone
  refine ⟨slot, ?_, rfl⟩
  change slot ∈ (e.view (traceStates e data m)).slots
  rw [(trace_invariant c data valid listen serverOne tcpOne e h m).2]
  exact target_slot data m (by omega)

theorem no_engine (c : Config) (data : Spec.DataModel)
    (valid : data.WellFormed c.caps.supportsIdentification)
    (listen : 502 ∈ c.transport.listeningPorts)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1) :
    ¬∃ (σ : Type) (e : Engine σ), EngineObligations c e := by
  rintro ⟨σ, e, h⟩
  exact not_engine_progress c data valid listen serverOne tcpOne e h
    (h.progress data (traceStates e data) (traceInputs e data)
      (engine_trace c data valid listen serverOne tcpOne e h)
      (consumers c data valid listen serverOne tcpOne e h)
      (internal_fair e data))

def witnessData : Spec.DataModel :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none,
    fun _ _ => none, fun _ => none, fun _ => none, 1, false, []⟩

def witnessTransport : TransportRequirements :=
  { listeningPorts := [502]
    servicePort := 502
    listens := by decide
    portRange := by decide
    defaultCorrect := rfl
    noDelay := true
    reuseAddress := true
    keepalive := true
    options := by decide
    receiveBuffer := 260
    sendBuffer := 260
    driverResources := 1024
    flowControl := by decide
    localAddress := 167772161
    subnetMask := 4294967040
    defaultGateway := 167772414
    gatewayNonzero := by decide
    gatewayOnLink := Or.inl (by decide) }

def witnessConfig : Config :=
  { clientLimit := 1
    serverLimit := 1
    limits := by decide
    tcpLimit := 1
    tcpPositive := by decide
    timeoutMs := 1000
    reasonableResponseMs := 100
    timeoutPositive := by decide
    retries := 0
    retryDelay := by simp
    caps :=
      { supportsFunction := fun _ => false
        supportsCanopen := false
        supportsIdentification := false
        overlay := fun _ _ => False
        extension := fun _ _ _ _ => False
        programming := fun _ => false }
    transport := witnessTransport }

theorem witness_valid :
    witnessData.WellFormed witnessConfig.caps.supportsIdentification := by
  simp [Spec.DataModel.WellFormed, witnessData, witnessConfig]

theorem no_engine_witness :
    ¬∃ (σ : Type) (e : Engine σ), EngineObligations witnessConfig e := by
  exact no_engine witnessConfig witnessData witness_valid (by decide) rfl rfl

#print axioms step_open
#print axioms step_serial
#print axioms step_busy
#print axioms step_drain
#print axioms full_internal_stutters
#print axioms open_unique
#print axioms serial_unique
#print axioms busy_unique
#print axioms drain_unique
#print axioms empty_confirmation_unique
#print axioms trace_invariant
#print axioms engine_trace
#print axioms consumers
#print axioms internal_fair
#print axioms not_engine_progress
#print axioms no_engine
#print axioms no_engine_witness

end ModbusEngineImpossibility
