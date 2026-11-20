import ModbusEngineSpec.Reach

/-! # The old progress counterexample, rejected

TCP guide 4.4.2.5 requires a ready server reply to be handed to TCP
management. Under the former admission rule (`tcp.length < tcpLimit`) a busy
reply could refill the sole TCP output place before the ready reply was
scheduled, forever: open a server connection, take one request into the
only server slot (its reply ready), then let every further request get a
busy reply that takes the free place, drain it, and repeat. Every engine
meeting `EngineObligations` was then forced through that loop, so no engine
could meet them (commit b1d0cb59ed proved this for `serverLimit = 1` and
`tcpLimit = 1`).

Under the fixed rule each admitted transaction holds the output place its
reply needs (`held`, `TcpRoom`), so the step that refilled the queue is no
longer allowed, the looping state is unreachable, and the ready reply can
always be queued. -/

namespace ModbusEngineImpossibility

open Spec Modbus Spec.Interface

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

/-- The first two steps of the old schedule are still allowed. -/
theorem step_open (c : Config) (data : Spec.DataModel)
    (listen : 502 ∈ c.transport.listeningPorts) :
    Transition c (initial data) (.opened 0 0 502 1025 .server) .none
      (opened data) := by
  simpa [opened, initial] using
    (Transition.opened (c := c) (initial data) 0 0 502 1025 .server
      (by simp [initial, Admission.Unused]) listen
      (by simpa [ConnectionRoom, initial] using c.transport.connectionPositive))

theorem step_serial (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) :
    Transition c (opened data) serial .none (idle data) := by
  have live : Open (opened data) 0 .server := by
    simp [Open, opened, initial]
  have room : (opened data).slots.length < c.serverLimit := by
    simp [opened, initial, serverOne]
  have outputRoom : TcpRoom c (opened data) := by
    simpa [TcpRoom, held, opened, initial] using c.tcpPositive
  simpa [serial, idle, opened, initial, refuse, slot] using
    (Transition.serialOnly (c := c) (opened data) 0 0 (Wire.byte 255) 7
      live (by simp) room outputRoom)

/-- The slot whose reply is ready holds the one output place. -/
theorem idle_held (data : Spec.DataModel) : held (idle data) = 1 := by
  simp [held, idle, opened, initial]

/-- The old third step, a busy reply into the place the ready reply needs,
is refused at admission: no request is read [TCP 4.1, 4.3.2, 4.4.2.5]. -/
theorem busy_rejected (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1) :
    ¬Enabled c (idle data) serial := by
  rintro ⟨o, t, h⟩
  have noRoom : ¬TcpRoom c (idle data) := by
    unfold TcpRoom; rw [idle_held, tcpOne]; omega
  cases h with
  | wrongProtocol _ _ _ bad => exact bad rfl
  | closedIndication _ _ closed => exact closed (by simp [Open, idle, opened, initial])
  | busySerial _ _ _ _ _ _ _ room => exact noRoom room
  | serialOnly _ _ _ _ _ _ room => simp [idle, serverOne] at room

/-- So the old step to `full` is not a transition. -/
theorem not_step_busy (c : Config) (data : Spec.DataModel)
    (serverOne : c.serverLimit = 1) (tcpOne : c.tcpLimit = 1) :
    ¬Transition c (idle data) serial .none (full data) :=
  fun h => busy_rejected c data serverOne tcpOne ⟨_, _, h⟩

/-- The looping state of the old schedule is unreachable: its slot and its
busy reply would hold two places of one. -/
theorem full_unreachable (c : Config) (data : Spec.DataModel) (tcpOne : c.tcpLimit = 1) :
    ¬Relation.ReflTransGen (fun s t : State => ∃ i o, Transition c s i o t)
      (initial data) (full data) := by
  intro h
  have := (Reach.inv_reach h).places
  simp [held, full, idle, opened, initial, busy, responseOutput, TcpOutput.unheld, tcpOne] at this

/-- And the ready reply can be queued, which the old schedule prevented. -/
theorem reply_enabled (c : Config) (data : Spec.DataModel) :
    Enabled c (idle data) (.queueResponse 0) :=
  ⟨_, _, Transition.queueResponse (c := c) (idle data) slot (.exception 135 1)
    (by simp [idle]) rfl (by simp [Open, idle, opened, initial, slot])
    (by simp [idle, opened, initial]) (by simpa [idle, opened, initial] using c.tcpPositive)⟩

def witnessData : Spec.DataModel :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none,
    fun _ _ => none, fun _ => none, fun _ => none, 1, false, []⟩

def witnessTransport : TransportRequirements :=
  { connectionLimit := 1
    connectionPositive := by decide
    listeningPorts := [502]
    servicePort := 502
    listens := by decide
    portRange := by decide
    portsInRange := by decide
    management := .automatic
    policy :=
      { securityMode := false
        permission := fun _ => none
        marked := fun _ => false
        priorityCapacity := 0
        ordinaryCapacity := 2
        priorityPeerLimit := fun _ => 0
        prioritySlots := []
        clientCapacity := 2 }
    policyOk := by simp [Modbus.ConnectionPolicy.WellFormed]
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
    ip := by unfold Modbus.IpConfigurationOk; decide }

/-- The configuration of the old proof. -/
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

/-- The old counterexample's configuration and data, rejected by the fixed
spec: the schedule's first two steps run, its busy step does not. -/
theorem old_schedule_rejected :
    Transition witnessConfig (initial witnessData) (.opened 0 0 502 1025 .server) .none
        (opened witnessData) ∧
      Transition witnessConfig (opened witnessData) serial .none (idle witnessData) ∧
      ¬Enabled witnessConfig (idle witnessData) serial ∧
      Enabled witnessConfig (idle witnessData) (.queueResponse 0) :=
  ⟨step_open _ _ (by decide), step_serial _ _ rfl, busy_rejected _ _ rfl rfl,
    reply_enabled _ _⟩

#print axioms busy_rejected
#print axioms full_unreachable
#print axioms reply_enabled
#print axioms old_schedule_rejected

end ModbusEngineImpossibility
