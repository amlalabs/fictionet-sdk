import DhcpEngineSpec.SemanticSatisfiable
import DhcpEngineSpec.ServerAdmission

namespace DhcpEngineSpec.InformCapacity

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem filter_payload_le (xs : List (UInt8 × Nat)) (code : UInt8) :
    ((xs.filter (fun x => x.1 == code)).map Prod.snd).sum ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    split <;> simp_all
    omega

private theorem payload_le_field (xs : List (UInt8 × Nat)) :
    (xs.map Prod.snd).sum ≤ fieldLength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fieldLength, List.map_cons, List.sum_cons] at *; omega

/-- Even allowing both overloaded fields, an echoed identifier cannot
exceed the total physical space available for option payloads. This
deliberately loose bound suffices to expose impossible mandatory echoes. -/
theorem fits_identifier_bound {m : Message} {limit : Nat} {identifier : Dhcp.Bytes}
    (fits : Fits m limit) (present : m.clientId = some identifier) :
    identifier.length ≤ limit + 190 := by
  rcases fits with ⟨placement, _, lengths, _, file, serverName, capacity⟩
  have member : (61, identifier.length) ∈ optionLengths m := by
    simp [optionLengths, present]
  have exactLength := lengths _ member
  have selected := filter_payload_le
    (placement.options ++ placement.file ++ placement.sname) 61
  have total := payload_le_field
    (placement.options ++ placement.file ++ placement.sname)
  have combined := selected.trans total
  rw [exactLength] at combined
  have fileBound : fieldLength placement.file ≤ 127 := by
    rcases file with empty | ⟨_, bound⟩
    · simp [empty, fieldLength]
    · omega
  have nameBound : fieldLength placement.sname ≤ 63 := by
    rcases serverName with empty | ⟨_, bound⟩
    · simp [empty, fieldLength]
    · omega
  simp only [fieldLength, List.map_append, List.sum_append] at combined
  change identifier.length ≤ fieldLength placement.options + fieldLength placement.file + fieldLength placement.sname at combined
  omega

#print axioms fits_identifier_bound

open Satisfiable

def received : Received where
  message := {
    msgType := .inform
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    broadcast := true
    ciaddr := 0xc000020a
    maximumSize := some 576
    clientId := some SemanticSatisfiable.longId }
  interfaceAddress := 0xc0000201

theorem received_projection :
    Interface.ofWire SemanticSatisfiable.longInform = some received.message := by
  decide +kernel

theorem no_engine_reply : ¬ ∃ reply, InformReply exampleServer received 0 reply := by
  rintro ⟨reply, server, _, packed⟩
  have identity : reply.clientId = some SemanticSatisfiable.longId :=
    congrArg Message.clientId packed.1
  have fits := packed.2.2.2.2.2.1
  have length := fits_identifier_bound fits identity
  change 800 ≤ 576 + 190 at length
  omega

/-- The former known-subnet INFORM case required such a reply. Preserve
that exact send case separately so the disabled-input conflict remains
checkable after adding the unrepresentable-input refusal. -/
def FormerInformReceive (next : ServerState) : Prop :=
  ∃ reply dest, InformReply exampleServer received 0 reply ∧
    ReplyRoute received.message reply received.directUnicastPossible dest ∧
    next = { sv0 with outputs := [.send ⟨reply, dest⟩] }

theorem former_receive_impossible (next : ServerState) : ¬ FormerInformReceive next := by
  rintro ⟨reply, _, allowed, _⟩
  exact no_engine_reply ⟨reply, allowed⟩

theorem fixed_receive : ServerTransition exampleServer exampleEntropy sv0
    (.receive received) .consumed sv0 := by
  apply ServerTransition.receive
  · apply ServerReceive.informUnrepresentable (pool := 0) (p := exampleServer.pools[0])
    · rfl
    · decide
    · rfl
    · decide
    · decide
    · exact no_engine_reply
  · rfl
  · decide

theorem fixed_protocol (database : Dhcp.ServerDb) :
    Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      database SemanticSatisfiable.longInform none database := by
  exact ⟨SemanticSatisfiable.longInform_refused _ _ _ _ _, by intros; contradiction⟩

private theorem unrepresentable_unchanged {c : ServerConfig} {entropy : Entropy}
    {s next : ServerState} {request : Received} {pool : Nat}
    (kind : request.message.msgType = .inform) (scope : receivePool c request = some pool)
    (impossible : ¬ ∃ reply, InformReply c request pool reply)
    (step : ServerReceive c entropy s request next) : next = s := by
  cases step with
  | inform pool' _ reply _ _ scope' _ _ _ allowed _ =>
    rw [scope] at scope'
    cases scope'
    exact (impossible ⟨reply, allowed⟩).elim
  | _ => all_goals first | rfl | simp_all [selectedOther, requestKind]

theorem actual_model_consumes :
    (server exampleServer).step exampleEntropy sv0 (.receive received) = (some .consumed, sv0) := by
  apply serverReport_of_step ⟨_, _, fixed_receive⟩
  apply serverStep_eq fixed_receive
  intro observation next step
  cases step with
  | receive receive _ _ =>
    exact ⟨rfl, unrepresentable_unchanged rfl (by decide) no_engine_reply receive⟩
  | busyReceive _ busy => exact (busy rfl).elim
  | fullReceive _ full => exact (full (by decide)).elim

theorem actual_model_receives :
    (server exampleServer).receive ⟨SemanticSatisfiable.longPayload, 0xc0000201, true⟩ =
      some received := by
  decide +kernel

/-- The same conforming request is accepted by the actual wire adapter,
consumed without a reply by the actual engine, and refused legally by the
full protocol contract. The former mandatory-send case cannot handle it. -/
theorem same_request_refines (database : Dhcp.ServerDb) :
    Dhcp.ServerRequestOk SemanticSatisfiable.longInform ∧
    (server exampleServer).receive ⟨SemanticSatisfiable.longPayload, 0xc0000201, true⟩ =
      some received ∧
    (server exampleServer).step exampleEntropy sv0 (.receive received) = (some .consumed, sv0) ∧
    Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      database SemanticSatisfiable.longInform none database ∧
    (∀ next, ¬ FormerInformReceive next) :=
  ⟨SemanticSatisfiable.longInform_requestOk, actual_model_receives,
    actual_model_consumes, fixed_protocol database, former_receive_impossible⟩

#print axioms received_projection
#print axioms no_engine_reply
#print axioms former_receive_impossible
#print axioms fixed_receive
#print axioms fixed_protocol
#print axioms actual_model_consumes
#print axioms actual_model_receives
#print axioms same_request_refines

end DhcpEngineSpec.InformCapacity
