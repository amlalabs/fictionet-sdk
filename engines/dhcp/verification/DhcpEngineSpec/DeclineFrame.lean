import DhcpEngineSpec.ServerRunSemantics

/-! RFC 2131 section 4.3.3 quarantines an address; it does not revoke a
different client's lease. The former address-wide mutation contradicted
the protocol's preservation of bindings belonging to other client keys. -/

namespace DhcpEngineSpec.DeclineFrame

open Satisfiable

def owner : Binding where
  key := .clientId [1, 1]
  address := 0xc000020a
  pool := 0
  committedAt := 0
  expires := some 3600000
  renewalTime := some (.seconds 1800)
  rebindingTime := some (.seconds 3150)
  active := true
  parameters := []

def before : ServerState := serverInitial 0 [owner] []

def request : Received where
  message := {
    msgType := .decline, htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], xid := 0x12345678,
    broadcast := true, requestedIp := some 0xc000020a, serverId := some 0xc0000201,
    clientId := some [2, 2] }
  interfaceAddress := 0xc0000201

def requestWire : Dhcp.Message := {
  discoverWire with opts := Dhcp.collect [
    (53, [4]), (54, [192, 0, 2, 1]), (50, [192, 0, 2, 10]), (61, [2, 2])] }

def requestPayload : Dhcp.Bytes :=
  ethernetPayload 1 true [0, 0, 0, 0]
    [53, 1, 4, 54, 4, 192, 0, 2, 1, 50, 4, 192, 0, 2, 10, 61, 2, 2, 2, 255]

def formerQuarantine (s : ServerState) (a : Dhcp.IPv4) (catalog : List Dhcp.IPv4) : ServerState :=
  let unavailable := if catalog.contains a && !s.unavailable.contains a then a :: s.unavailable
    else s.unavailable
  let bindings := if catalog.contains a then
      s.bindings.map (fun b => if b.address == a then { b with active := false } else b)
    else s.bindings.filter (fun b => b.address != a)
  { s with unavailable, bindings, offers := s.offers.filter (fun o => o.address != a), checks := s.checks.filter (fun o => o.address != a), storage := .queued, afterStored := [.conflict a], outputs := s.outputs ++ [.persist bindings unavailable] }

def formerAfter : ServerState :=
  formerQuarantine (serverTick before 0) 0xc000020a (exampleServer.pools.flatMap (·.addresses))

/-- The exact former DECLINE receive rule, with its storage admission. -/
inductive FormerDecline (c : ServerConfig) : ServerState → Received → ServerState → Prop where
  | receive (s : ServerState) (r : Received) (a server : Dhcp.IPv4) :
      r.message.msgType = .decline → r.message.serverId = some server → server ∈ c.addresses →
      r.message.requestedIp = some a → s.storage = .ready → ServerRoom c s →
      FormerDecline c s r (formerQuarantine (serverTick s 0) a (c.pools.flatMap (·.addresses)))

def ownerKey : Dhcp.ClientKey := .scoped 0xc0000200 (.clientId [1, 1])

def projected (s : ServerState) : Dhcp.ServerDb where
  binding := fun key => if key = ownerKey then
    (bindingFor s owner.key).map (fun b => {
      addr := b.address, expiry := b.expires.map (· / 1000),
      t1 := some 1800, t2 := some 3150, params := fun _ => none, released := !b.active })
    else none
  unavailable := fun a => a ∉ exampleServer.pools.flatMap (·.addresses) ∨ a ∈ s.unavailable
  offered := fun _ => none

theorem former_step :
    DatabaseSound 0 [owner] [] ∧ FormerDecline exampleServer before request formerAfter ∧
    (server exampleServer).receive ⟨requestPayload, 0xc0000201, true⟩ = some request := by
  refine ⟨?_, ?_, ?_⟩
  · simp [DatabaseSound, owner]
  · exact .receive _ _ _ _ rfl rfl (by decide) rfl rfl (by decide)
  · decide +kernel

theorem former_breaks_protocol :
    ¬ Dhcp.ServerStep ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      (projected before) requestWire none (projected formerAfter) := by
  intro follows
  have frame := follows.2.2.2 ownerKey (by decide)
  have changed := congrArg (fun b => b.map Dhcp.Binding.released) frame
  change some true = some false at changed
  cases changed

theorem former_engine_conflict (step : ServerState → Received → ServerState) :
    ¬ ((∀ s r t, FormerDecline exampleServer s r t → step s r = t) ∧
      Dhcp.ServerStep ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
        (projected before) requestWire none (projected (step before request))) := by
  rintro ⟨refines, conforms⟩
  rw [refines before request formerAfter former_step.2.1] at conforms
  exact former_breaks_protocol conforms

private theorem find_scoped (bs : List Binding) (a : Dhcp.IPv4) (client key : ClientKey)
    (different : key ≠ client) :
    (bs.map (fun b => if b.address == a && b.key == client then { b with active := false } else b)).find?
      (fun b => b.key == key) = bs.find? (fun b => b.key == key) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases change : (b.address == a && b.key == client) = true
    · have own : b.key = client := by
        have parts := change
        simp only [Bool.and_eq_true, beq_iff_eq] at parts
        exact parts.2
      have other : client ≠ key := Ne.symm different
      have absent : (b.key == key) = false := by simpa [own] using other
      simp only [List.map_cons, ite_eq_left change, List.find?_cons, absent]
      exact ih
    · simp only [List.map_cons, ite_eq_right change, List.find?_cons]
      split <;> simp_all

/-- Every other client's binding survives a DECLINE exactly, including
its active flag, expiration, parameters and advertised timer metadata. -/
theorem quarantine_preserves_other (s : ServerState) (a : Dhcp.IPv4)
    (catalog : List Dhcp.IPv4) (client key : ClientKey) (different : key ≠ client) :
    bindingFor (quarantine s a catalog (some client)) key = bindingFor s key :=
  find_scoped _ _ _ _ different

/-- A server's address probe changes no committed lease at all. -/
theorem probe_preserves_bindings (s : ServerState) (a : Dhcp.IPv4) (catalog : List Dhcp.IPv4) :
    (quarantine s a catalog none).bindings = s.bindings := rfl

def after : ServerState :=
  quarantine (serverTick before 0) 0xc000020a (exampleServer.pools.flatMap (·.addresses))
    (some (clientKey request.message))

theorem fixed_run :
    ServerRun exampleServer exampleEntropy 0 [owner] [] [.receive request] [.consumed] after := by
  have start : ServerRun exampleServer exampleEntropy 0 [owner] [] [] [] before :=
    .nil exampleServer_sound former_step.1
  exact .append start (.receive (.decline _ _ _ _ rfl rfl (by decide) rfl) rfl (by decide))

theorem fixed_protocol :
    Dhcp.ServerStep ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      (projected before) requestWire none (projected after) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro a
    change (a ∉ ([0xc000020a] : List Dhcp.IPv4) ∨ a ∈ ([0xc000020a] : List Dhcp.IPv4)) ↔
      ((a ∉ ([0xc000020a] : List Dhcp.IPv4) ∨ a ∈ ([] : List Dhcp.IPv4)) ∨
        (some 0xc000020a : Option Dhcp.IPv4) = some a)
    simp only [List.mem_singleton, List.not_mem_nil, or_false, Option.some.injEq, eq_comm]
  · rfl
  · exact fun _ _ => rfl

/-- The old address-wide mutation is rejected: the fixed input preserves
the other client's live record while still marking the address unavailable. -/
theorem former_change_rejected : after.bindings ≠ formerAfter.bindings ∧
    after.unavailable = formerAfter.unavailable := by
  constructor <;> decide

/-- The former restore condition additionally rejected an address that
was both leased and unavailable for new allocations. -/
def FormerDatabaseSound (now : Nat) (committed : List Binding) (unavailable : List Dhcp.IPv4) : Prop :=
  (committed.map (·.key)).Nodup ∧
  ∀ b ∈ committed, b.active = true → reached now b.expires = false →
    b.address ∉ unavailable ∧ ∀ other ∈ committed, other.active = true →
      reached now other.expires = false → other.address = b.address → other.key = b.key

theorem former_restore_rejects_legal_state :
    ¬ FormerDatabaseSound 0 after.bindings after.unavailable := by
  intro sound
  have live := sound.2 owner (by decide) rfl (by decide)
  exact live.1 (by decide)

theorem fixed_database_sound : DatabaseSound 0 after.bindings after.unavailable := by
  change DatabaseSound 0 [owner] [0xc000020a]
  simp [DatabaseSound, owner]

/-- The exact durable output can be restored, with the other client's
lease still active and the conflicted address unavailable for allocation. -/
theorem persisted_database_restorable :
    after.outputs = [.persist after.bindings after.unavailable] ∧
    DatabaseSound 0 after.bindings after.unavailable ∧
    bindingFor after owner.key = some owner ∧ owner.active = true ∧
    owner.address ∈ after.unavailable := by
  exact ⟨rfl, fixed_database_sound, by decide, rfl, by decide⟩

#print axioms former_step
#print axioms former_breaks_protocol
#print axioms former_engine_conflict
#print axioms quarantine_preserves_other
#print axioms probe_preserves_bindings
#print axioms fixed_run
#print axioms fixed_protocol
#print axioms former_change_rejected
#print axioms former_restore_rejects_legal_state
#print axioms fixed_database_sound
#print axioms persisted_database_restorable

end DhcpEngineSpec.DeclineFrame
