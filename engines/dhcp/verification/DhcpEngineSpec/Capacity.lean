import DhcpEngineSpec

/-! Specification checks for RFC 2131 sections 3.1, 4.1 and 4.3.
These are not proofs about the Rust implementation. -/

namespace DhcpEngineSpec.Capacity

/-- Queued durable writes and the effects waiting on their completion
share one budget. A response is reserved before its write is issued. -/
def outputSize (s : ServerState) : Nat := s.outputs.length + s.afterStored.length

private theorem receive_growth {c : ServerConfig} {r : Entropy}
    {s t : ServerState} {packet : Received} (h : ServerReceive c r s packet t) :
    outputSize t ≤ outputSize s + 2 := by
  cases h <;>
    simp only [outputSize, recordOffer, commitBinding, quarantine, serverRelease,
      List.length_append, List.length_singleton] <;> omega

private theorem probe_growth {c : ServerConfig} {r : Entropy}
    {s t : ServerState} {a : Dhcp.IPv4} {result : ProbeResult}
    (h : ServerProbe c r s a result t) : outputSize t ≤ outputSize s + 2 := by
  cases h <;>
    simp only [outputSize, recordOffer, quarantine,
      List.length_append, List.length_singleton] <;> omega

private theorem tick_size (s : ServerState) (ms : Nat) :
    outputSize (serverTick s ms) = outputSize s := rfl

/-- Every transition preserves the output bound. In particular, durable
completion transfers the reservation instead of allocating a new slot. -/
theorem output_step {c : ServerConfig} {r : Entropy}
    {s t : ServerState} {a : ServerAction} {o : ServerObservation}
    (h : ServerTransition c r s a o t) (bound : outputSize s ≤ c.outputCapacity) :
    outputSize t ≤ c.outputCapacity := by
  cases h with
  | tick => exact bound
  | receive received _ room =>
    have growth := receive_growth received
    rw [tick_size] at growth
    exact growth.trans room.1
  | probe _ room probed =>
    have growth := probe_growth probed
    rw [tick_size] at growth
    exact growth.trans room.1
  | busyReceive => exact bound
  | busyProbe => exact bound
  | fullReceive => exact bound
  | fullProbe => exact bound
  | stored => simpa [outputSize, List.length_append] using bound
  | drainEmpty => exact bound
  | drain _ _ head _ =>
    simp only [outputSize] at bound ⊢
    rw [head, List.length_cons] at bound
    omega
  | drainStore _ _ _ head _ =>
    simp only [outputSize] at bound ⊢
    rw [head, List.length_cons] at bound
    omega

/-- Every finite server schedule respects the configured output capacity,
including restarts with arbitrary trusted databases. -/
theorem output_bounded {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) :
    outputSize s ≤ c.outputCapacity := by
  induction run with
  | nil => simp [outputSize, serverInitial, serverTick]
  | append _ transition ih => exact output_step transition ih

/-- A full engine does not consume the next datagram or probe result.
UDP owns receive-buffer refusal; the application keeps blocked input. -/
theorem full_receive {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {packet : Received} (full : ¬ ServerRoom c s (packet.message.msgType == .discover)) :
    ¬ ServerTransition c r s (.receive packet) .consumed t := by
  intro h
  cases h with
  | receive _ _ room => exact full room

theorem full_probe {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {a : Dhcp.IPv4} {result : ProbeResult} (full : ¬ ServerRoom c s (result == .clear)) :
    ¬ ServerTransition c r s (.probe a result) .consumed t := by
  intro h
  cases h with
  | probe _ room _ => exact full room

/-- Durable completion moves the reserved response into the public queue
without increasing the total charge, even with no spare output slots. -/
theorem stored_size (s : ServerState) :
    outputSize { s with
      storage := .ready
      outputs := s.outputs ++ s.afterStored
      afterStored := [] } = outputSize s := by
  simp [outputSize, List.length_append]

/-- The two slots reserved at admission cover a persistence request and
its deferred conflict notice; neither effect is dropped at capacity. -/
theorem quarantine_fits {c : ServerConfig} {s : ServerState} (a : Dhcp.IPv4)
    (room : ServerRoom c s) :
    outputSize (quarantine s a) ≤ c.outputCapacity ∧
    (quarantine s a).outputs = s.outputs ++
      [.persist (quarantine s a).bindings (quarantine s a).unavailable] ∧
    (quarantine s a).afterStored = [.conflict a] := by
  refine ⟨?_, rfl, rfl⟩
  simp only [outputSize, quarantine, List.length_append, List.length_singleton]
  have room := room.1
  omega

private def emptyPool : ServerConfig := {
  addresses := [0xc0000201]
  pools := [{
    network := 0xc0000200
    mask := 0xffffff00
    addresses := []
    defaultLease := .seconds 3600
    maximumLease := .seconds 7200 }]
  interfacePools := [(0xc0000201, 0)]
  relayPools := []
  reachableIdentifiers := [(0, [0xc0000201])]
  registeredClients := none
  addressOverrides := []
  probesDisabled := []
  renewalAuthority := []
  offerMilliseconds := 60000
  explicitDefaults := []
  recognizesHostParameter := fun _ => true
  clientParameters := []
  classParameters := []
  subnetParameters := []
  outputCapacity := 2 }

private def discover : Received := {
  message := { msgType := .discover, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 1 }
  interfaceAddress := 0xc0000201 }

private def flood (n : Nat) : ServerState :=
  { outputs := List.replicate n (.noAddress (clientKey discover.message)) }

private theorem emptyPool_sound : emptyPool.Sound := by
  simp [ServerConfig.Sound, emptyPool, Dhcp.durLe]

private theorem flood_receive (r : Entropy) (n : Nat) :
    ServerReceive emptyPool r (serverTick (flood n) 0) discover (flood (n + 1)) := by
  have h := ServerReceive.discoverEmpty (c := emptyPool) (entropy := r)
    (serverTick (flood n) 0) discover 0 rfl rfl rfl (by rfl)
  simpa [flood, serverTick, List.replicate_succ'] using h

/-- The old receive rule, restricted to the same legal DISCOVER repeated
without drains. It had only the storage-ready premise, with no admission.
Its reflexive transitive closure is a finite run of the former engine. -/
def UnbufferedSteps (c : ServerConfig) (r : Entropy) := Relation.ReflTransGen
  (fun s t : ServerState => s.storage = .ready ∧
    ServerReceive c r (serverTick s 0) discover t)

private theorem flood_run (r : Entropy) (n : Nat) :
    UnbufferedSteps emptyPool r {} (flood n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .tail ih ⟨rfl, flood_receive r n⟩

/-- For every bound the old rule admits a finite run exceeding it, even
with no allocatable addresses and only one peer. -/
theorem unbuffered_unbounded (r : Entropy) (bound : Nat) :
    ∃ s, emptyPool.Sound ∧ UnbufferedSteps emptyPool r {} s ∧ bound < outputSize s := by
  exact ⟨flood (bound + 1), emptyPool_sound, flood_run r (bound + 1), by
    simp [outputSize, flood]⟩

/-- Admission permits an input, blocks the same flood without consuming
it, and resumes on that exact input after the output is drained. -/
theorem drain_resume (r : Entropy) :
    ServerRun emptyPool r 0 [] []
      [.receive discover, .receive discover, .drain, .receive discover]
      [.consumed, .blocked, .output (some (.noAddress (clientKey discover.message))), .consumed]
      (flood 1) := by
  have initial : ServerRun emptyPool r 0 [] [] [] [] {} :=
    .nil emptyPool_sound (by simp [DatabaseSound])
  have received : ServerTransition emptyPool r (flood 0) (.receive discover) .consumed (flood 1) :=
    .receive (flood_receive r 0) rfl (by decide)
  have blocked : ServerTransition emptyPool r (flood 1) (.receive discover) .blocked (flood 1) :=
    .fullReceive _ _ (by decide)
  have drained : ServerTransition emptyPool r (flood 1) .drain
      (.output (some (.noAddress (clientKey discover.message)))) (flood 0) :=
    .drain _ _ [] rfl (by intro bs unavailable h; cases h)
  exact .append (.append (.append (.append initial received) blocked) drained) received

theorem old_flood_rejected (r : Entropy) :
    ¬ ServerRun emptyPool r 0 [] []
      (List.replicate 3 (.receive discover)) (List.replicate 3 .consumed) (flood 3) := by
  intro run
  have h := output_bounded run
  change 3 ≤ 2 at h
  omega

#print axioms unbuffered_unbounded
#print axioms output_bounded
#print axioms drain_resume
#print axioms full_receive
#print axioms full_probe
#print axioms stored_size
#print axioms quarantine_fits
#print axioms old_flood_rejected

end DhcpEngineSpec.Capacity
