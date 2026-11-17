import DhcpEngineSpec.Probes
import DhcpEngineSpec.OfferCapacity
import DhcpEngineSpec.BindingCapacity

/-! Specification checks for RFC 2131 sections 3.1, 4.1 and 4.3.
These are not proofs about the Rust implementation. -/

namespace DhcpEngineSpec.Capacity

/-- Every schedule bounds all allocation history and provisional offers.
Committed records never exceed the trusted initial database plus one per
configured address; offers never exceed their table. -/
theorem records_bounded {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) :
    s.bindings.length ≤ committed.length + (c.pools.flatMap (·.addresses)).length ∧
      s.offers.length ≤ c.offerCapacity :=
  ⟨BindingCapacity.bindings_bounded run, OfferCapacity.offers_bounded run⟩

#print axioms records_bounded

private def historyBinding (n : Nat) : Binding := {
  key := .clientId (List.replicate (n + 2) 0)
  address := 0xc000020a
  pool := 0
  committedAt := 0
  expires := some 3600000
  active := false
  parameters := [] }

private def history : Nat → List Binding
  | 0 => []
  | n + 1 => historyBinding n :: history n

private theorem history_length (n : Nat) : (history n).length = n := by
  induction n <;> simp_all [history]

private theorem history_member {n : Nat} {b : Binding} (h : b ∈ history n) :
    ∃ k < n, b = historyBinding k := by
  induction n with
  | zero => simp [history] at h
  | succ n ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, Nat.lt_succ_self _, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

/-- The former commit/release fragment retained every other client key.
The common address and all initialization parameters stay fixed. -/
def HistoricalSteps := Relation.ReflTransGen (fun old next : List Binding =>
  ∃ n, next = ({ historyBinding n with active := true } ::
      old.filter (fun b => b.key != (historyBinding n).key)).map
        (fun b => if b.key == (historyBinding n).key then { b with active := false } else b))

private theorem history_steps (n : Nat) : HistoricalSteps [] (history n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine .tail ih ⟨n, ?_⟩
    have fresh : ∀ b ∈ history n, b.key ≠ (historyBinding n).key := by
      intro b hb eq
      obtain ⟨k, hk, rfl⟩ := history_member hb
      have heq : List.replicate (k + 2) (0 : UInt8) = List.replicate (n + 2) 0 := by
        exact ClientKey.clientId.inj eq
      have := congrArg List.length heq
      simp only [List.length_replicate] at this
      omega
    have filtered : (history n).filter (fun b => b.key != (historyBinding n).key) = history n := by
      exact List.filter_eq_self.mpr (by intro b hb; simpa using fresh b hb)
    rw [filtered]
    simp only [List.map_cons]
    have mapped : (history n).map
        (fun b => if b.key == (historyBinding n).key then { b with active := false } else b) = history n := by
      calc
        _ = (history n).map id := List.map_congr_left (by
          intro b hb
          simp [fresh b hb])
        _ = history n := List.map_id _
    rw [mapped]
    simp [history, historyBinding]

/-- A one-address history exceeds every bound under the former update.
Output drains and durable completion never removed these records. -/
theorem historical_unbounded (bound : Nat) :
    ∃ bs, HistoricalSteps [] bs ∧ bound < bs.length := by
  exact ⟨history (bound + 1), history_steps _, by rw [history_length]; omega⟩

/-- The old update relation cannot also satisfy a finite record bound. -/
theorem historical_conflict :
    ¬ ∃ bound, ∀ bs, HistoricalSteps [] bs → bs.length ≤ bound := by
  rintro ⟨bound, bounded⟩
  obtain ⟨bs, run, overflow⟩ := historical_unbounded bound
  have := bounded bs run
  omega

theorem old_history_rejected {c : ServerConfig} {r : Entropy}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (overflow : s.bindings = history ((c.pools.flatMap (·.addresses)).length + 1)) :
    ¬ ServerRun c r 0 [] [] actions observations s := by
  intro run
  have bound := (records_bounded run).1
  rw [overflow, history_length] at bound
  simp only [List.length_nil, Nat.zero_add] at bound
  omega

/-- RELEASE removes the allocation from the live set immediately, while
retaining optional initialization history until that storage is needed. -/
theorem released_inactive (s : ServerState) (m : Message) :
    ∀ b ∈ (serverRelease s m).bindings,
      b.key = clientKey m → b.address = m.ciaddr → b.active = false := by
  intro b hb key address
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hb
  by_cases test : (old.key == clientKey m && old.address == m.ciaddr) = true
  · simp only [ite_eq_left test]
  · simp only [ite_eq_right test] at key address ⊢
    have yes : (old.key == clientKey m && old.address == m.ciaddr) = true := by simp [key, address]
    exact False.elim (test yes)

/-- Reassignment retires every earlier record of that address and of that
client. The new binding is the only record of its address, so history
cannot accumulate across the clients of one address. -/
theorem reassigned_history_retired {s : ServerState} {request reply : Message} {pool : Nat}
    {duration : Dhcp.Duration} {dest : Dest} :
    ∀ b ∈ (commitBinding s request reply pool duration dest).bindings,
      b.address = reply.yiaddr ∨ b.key = clientKey request →
        b.key = clientKey request ∧ b.address = reply.yiaddr ∧ b.active = true := by
  intro b hb same
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ⟨rfl, rfl, rfl⟩
  · have keep := (List.mem_filter.mp hb).2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at keep
    rcases same with address | key
    · exact absurd address keep.2
    · exact absurd key keep.1

#print axioms historical_unbounded
#print axioms historical_conflict
#print axioms old_history_rejected
#print axioms released_inactive
#print axioms reassigned_history_retired

private def Marks (c : ServerConfig) (initial : List Dhcp.IPv4) (s : ServerState) : Prop :=
  ∃ added : List Dhcp.IPv4, added.Nodup ∧
    (∀ a ∈ added, a ∈ c.pools.flatMap (·.addresses)) ∧ s.unavailable = added ++ initial

private theorem quarantine_marks {c : ServerConfig} {initial : List Dhcp.IPv4}
    {s : ServerState} (inv : Marks c initial s) (a : Dhcp.IPv4) :
    Marks c initial (quarantine s a (c.pools.flatMap (·.addresses))) := by
  obtain ⟨added, unique, subset, eq⟩ := inv
  unfold quarantine
  split
  · rename_i mark
    simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at mark
    refine ⟨a :: added, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨?_, unique⟩
      intro member
      have inside : a ∈ s.unavailable := by
        rw [eq]
        exact List.mem_append_left _ member
      have yes := List.contains_iff_mem.mpr inside
      rw [mark.2] at yes
      contradiction
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mark.1
      · exact subset x hx
    · simp [eq]
  · exact ⟨added, unique, subset, eq⟩

private theorem receive_marks {c : ServerConfig} {r : Entropy} {initial : List Dhcp.IPv4}
    {s t : ServerState} {packet : Received} (h : ServerReceive c r s packet t)
    (inv : Marks c initial s) : Marks c initial t := by
  cases h <;> first
    | exact inv
    | exact quarantine_marks inv _

private theorem probe_marks {c : ServerConfig} {r : Entropy} {initial : List Dhcp.IPv4}
    {s t : ServerState} {a : Dhcp.IPv4} {result : ProbeResult}
    (h : ServerProbe c r s a result t) (inv : Marks c initial s) : Marks c initial t := by
  cases h <;> first
    | exact inv
    | exact quarantine_marks inv _

private theorem transition_marks {c : ServerConfig} {r : Entropy} {initial : List Dhcp.IPv4}
    {s t : ServerState} {a : ServerAction} {o : ServerObservation}
    (h : ServerTransition c r s a o t) (inv : Marks c initial s) : Marks c initial t := by
  cases h <;> first
    | exact inv
    | exact receive_marks (s := serverTick s 0) (by assumption) inv
    | exact probe_marks (s := serverTick s 0) (by assumption) inv

/-- Forged DECLINE addresses do not grow state outside the configured
allocation domain. Trusted restored marks are retained without a limit. -/
theorem unavailable_bounded {c : ServerConfig} {r : Entropy} {now : Nat}
    {committed : List Binding} {unavailable : List Dhcp.IPv4}
    {actions : List ServerAction} {observations : List ServerObservation} {s : ServerState}
    (run : ServerRun c r now committed unavailable actions observations s) :
    s.unavailable.length ≤ unavailable.length + (c.pools.flatMap (·.addresses)).length := by
  have inv : Marks c unavailable s := by
    induction run with
    | nil => exact ⟨[], by simp, by simp, rfl⟩
    | append _ step ih => exact transition_marks step ih
  obtain ⟨added, unique, subset, eq⟩ := inv
  have le := unique.length_le_of_subset subset
  rw [eq, List.length_append]
  omega

/-- Expiry closes allocation immediately, independently of any input or
storage completion. The optional history is reclaimable by the next commit. -/
theorem expired_inactive (s : ServerState) (ms : Nat) :
    ∀ b ∈ (serverTick s ms).bindings,
      DhcpEngineSpec.reached (s.now + ms) b.expires = true → b.active = false := by
  intro b hb expired
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hb
  by_cases test : reached (s.now + ms) old.expires = true
  · simp only [ite_eq_left test]
  · simp only [ite_eq_right test] at expired ⊢
    exact False.elim (test expired)

#print axioms unavailable_bounded
#print axioms expired_inactive

/-- An address outside the immutable allocation catalog is unavailable
to every discovery already, whether or not a forged DECLINE names it. -/
theorem foreign_not_offered {c : ServerConfig} {s : ServerState} {m : Message}
    {pool : Nat} {a : Dhcp.IPv4} (foreign : a ∉ c.pools.flatMap (·.addresses)) :
    a ∉ offerAddresses c s m pool := by
  intro offered
  exact foreign (Probes.offer_mem offered)

#print axioms foreign_not_offered

theorem foreign_not_acknowledged {c : ServerConfig} {s : ServerState} {m : Message}
    {pool : Nat} {a : Dhcp.IPv4} (foreign : a ∉ c.pools.flatMap (·.addresses))
    (requested : requestAddress m = a) :
    mayAcknowledge c (quarantine s a (c.pools.flatMap (·.addresses))) m pool = false := by
  let closed := quarantine s a (c.pools.flatMap (·.addresses))
  change mayAcknowledge c closed m pool = false
  have absent : ∀ b ∈ closed.bindings, b.address ≠ a := by
    intro b hb
    have filter : b ∈ s.bindings.filter (fun x => x.address != a) := by
      simpa [closed, quarantine, foreign] using hb
    exact by simpa using (List.mem_filter.mp filter).2
  have found : ∀ b, bindingFor closed (clientKey m) = some b → b.address ≠ a := by
    intro b hb
    exact absent b (List.mem_of_find?_eq_some hb)
  cases hp : c.pools[pool]? with
  | none => simp [mayAcknowledge, hp]
  | some p =>
    have outside : a ∉ p.addresses := by
      intro ha
      exact foreign (List.mem_flatMap.mpr ⟨p, List.mem_of_getElem? hp, ha⟩)
    cases hk : requestKind m with
    | none => simp [mayAcknowledge, hp, hk]
    | some kind =>
      cases kind with
      | selecting server address =>
        have same : address = a := by simpa [requestAddress, hk] using requested
        simp [mayAcknowledge, hp, hk, same, outside]
      | rebooting address =>
        have same : address = a := by simpa [requestAddress, hk] using requested
        cases hb : bindingFor closed (clientKey m) with
        | none => simp [mayAcknowledge, hp, hk, hb]
        | some b =>
          have different := found b hb
          simp [mayAcknowledge, hp, hk, hb, same, different]
      | extending address =>
        have same : address = a := by simpa [requestAddress, hk] using requested
        cases hb : bindingFor closed (clientKey m) with
        | none => simp [mayAcknowledge, hp, hk, hb, same, outside]
        | some b =>
          have different := found b hb
          simp [mayAcknowledge, hp, hk, hb, same, different, outside]

#print axioms foreign_not_acknowledged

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
    exact growth.trans room
  | probe _ room probed =>
    have growth := probe_growth probed
    rw [tick_size] at growth
    exact growth.trans room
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
    {packet : Received} (full : ¬ ServerRoom c s) :
    ¬ ServerTransition c r s (.receive packet) .consumed t := by
  intro h
  cases h with
  | receive _ _ room => exact full room

theorem full_probe {c : ServerConfig} {r : Entropy} {s t : ServerState}
    {a : Dhcp.IPv4} {result : ProbeResult} (full : ¬ ServerRoom c s) :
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
  change s.outputs.length + s.afterStored.length + 2 ≤ c.outputCapacity at room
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
