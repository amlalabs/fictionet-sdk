import DhcpEngineSpec.ServerRefinement

namespace DhcpEngineSpec.ServerAdmission

open Dhcp (Bytes IPv4)
open Satisfiable

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- This client and relay are both on the server's configured subnet,
but that relay has no entry in the trusted relay-to-pool configuration. -/
def relayInform : Dhcp.Message :=
  { ServerRefinement.remoteInform with ciaddr := 0xc000020a, giaddr := 0xc00002fe }

def relayReceived : Received :=
  { ServerRefinement.remoteReceived with message :=
    { ServerRefinement.remoteReceived.message with ciaddr := 0xc000020a, giaddr := 0xc00002fe } }

/-- The former allocation-only lookup, retained for the rejected case. -/
def FormerReceivePool (c : ServerConfig) (r : Received) : Option Nat :=
  let table := if r.message.giaddr == 0 then c.interfacePools else c.relayPools
  let address := if r.message.giaddr == 0 then r.interfaceAddress else r.message.giaddr
  (table.find? (fun x => x.1 == address)).map (·.2)

theorem inform_known_subnet (c : ServerConfig) (r : Received)
    (hkind : r.message.msgType = .inform) (haddr : r.message.ciaddr ≠ 0)
    (known : ∃ (i : Nat) (p : Pool), c.pools[i]? = some p ∧ onSubnet p r.message.ciaddr = true) :
    ∃ (i : Nat) (p : Pool), receivePool c r = some i ∧ c.pools[i]? = some p ∧
      onSubnet p r.message.ciaddr = true := by
  obtain ⟨i, p, hget, hsubnet⟩ := known
  have hmember : (p, i) ∈ c.pools.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hget
  have hex : ((c.pools.zipIdx).find? (fun entry => onSubnet entry.1 r.message.ciaddr)).isSome :=
    List.find?_isSome.mpr ⟨(p, i), hmember, hsubnet⟩
  obtain ⟨entry, hfind⟩ := Option.isSome_iff_exists.mp hex
  have hmatched := List.find?_some hfind
  refine ⟨entry.2, entry.1, ?_, ?_, hmatched⟩
  · simp [receivePool, hkind, haddr, hfind]
  · exact List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)

theorem allocation_lookup_unchanged (c : ServerConfig) (r : Received)
    (hkind : r.message.msgType ≠ .inform) : receivePool c r = FormerReceivePool c r := by
  simp [receivePool, FormerReceivePool, hkind]

/-- The three former INFORM branches, with their original lookup. -/
inductive FormerInformReceive (c : ServerConfig) : ServerState → Received → ServerState → Prop
  | unknown (s : ServerState) (r : Received) :
      r.message.msgType = .inform → FormerReceivePool c r = none →
      FormerInformReceive c s r s
  | inconsistent (s : ServerState) (r : Received) (pool : Nat) (p : Pool) :
      r.message.msgType = .inform → FormerReceivePool c r = some pool → c.pools[pool]? = some p →
      (r.message.ciaddr = 0 ∨ onSubnet p r.message.ciaddr = false) → FormerInformReceive c s r s
  | accepted (s : ServerState) (r : Received) (pool : Nat) (p : Pool)
      (reply : Message) (dest : Dest) :
      r.message.msgType = .inform → FormerReceivePool c r = some pool → c.pools[pool]? = some p →
      r.message.ciaddr ≠ 0 → onSubnet p r.message.ciaddr = true →
      InformReply c r pool reply → ReplyRoute r.message reply r.directUnicastPossible dest →
      FormerInformReceive c s r { s with outputs := s.outputs ++ [.send ⟨reply, dest⟩] }

/-- The former raw admission rule, including busy and capacity refusals. -/
def FormerInformStep (c : ServerConfig) (s : ServerState) (r : Received)
    (out : ServerObservation) (next : ServerState) : Prop :=
  (s.storage = .ready ∧ ServerRoom c s ∧ out = .consumed ∧
    FormerInformReceive c (serverTick s 0) r next) ∨
  ((s.storage ≠ .ready ∨ ¬ ServerRoom c s) ∧ out = .blocked ∧ next = s)

/-- The exact initial call consequence of the old engine obligations. -/
def FormerInformObligation {σ : Type} (impl : Interface.Server σ) : Prop :=
  impl.view (impl.start 0 [] []) = sv0 ∧
    ∃ o, (impl.step exampleEntropy (impl.start 0 [] []) (.receive relayReceived)).1 = some o ∧
      FormerInformStep exampleServer (impl.view (impl.start 0 [] [])) relayReceived o
        (impl.view (impl.step exampleEntropy (impl.start 0 [] []) (.receive relayReceived)).2)

private def relayBytes (op : UInt8) (options : Bytes) : Bytes :=
  [op, 1, 6, 0, 18, 52, 86, 120, 0, 0, 0, 0, 192, 0, 2, 10] ++
    List.replicate 8 0 ++ [192, 0, 2, 254, 2, 0, 0, 0, 0, 1] ++
    List.replicate 202 0 ++ Dhcp.cookie ++ options

def relayPayload : Bytes := relayBytes 1 [53, 1, 8, 57, 2, 2, 64, 255]

private def ack : Dhcp.Message :=
  { relayInform with
    op := .bootReply
    opts := Dhcp.collect [(53, [5]), (54, [192, 0, 2, 1])] }

private def ackPayload : Bytes := relayBytes 2 [53, 1, 5, 54, 4, 192, 0, 2, 1, 255]

private def ackDest : Dhcp.Dest := ⟨some 0xc0000201, 0xc000020a, 68, false, none, 20⟩

theorem relayInform_conforms : Dhcp.Conforms relayPayload relayInform := by
  refine ⟨⟨relayInform, [(53, [8]), (57, [2, 64])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

theorem relayInform_requestOk : Dhcp.ServerRequestOk relayInform := by
  refine ⟨relayPayload, .inform 0xc000020a, relayInform_conforms, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro c
  unfold Dhcp.clientOptionRule Dhcp.Req.mustHold
  split <;> decide +revert +kernel

theorem relayInform_projected : Interface.ofWire relayInform = some relayReceived.message := by
  decide +kernel

private theorem ack_decodes : Dhcp.decode ackPayload =
    .ok ⟨ack, [(53, [5]), (54, [192, 0, 2, 1])], []⟩ := by
  with_unfolding_all rfl

private theorem ack_must :
    Dhcp.ServerSendMust ServerRunSemantics.self (.ackInform relayInform) ack := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, trivial, rfl, rfl,
    rfl, rfl, rfl, ?_, ?_, ⟨0xc0000201, rfl, rfl⟩, trivial⟩
  · intro c
    unfold Dhcp.serverOptionRule Dhcp.Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    cases h

theorem relayInform_full_reply (db : Dhcp.ServerDb) :
    Dhcp.ServerReplyOk ServerRunSemantics.self ServerRunSemantics.config 0xc0000201 db
      relayInform (.ackInform relayInform, ack, ackPayload, ackDest) := by
  have hc : Dhcp.Conforms ackPayload ack :=
    ⟨⟨ack, [(53, [5]), (54, [192, 0, 2, 1])], []⟩, ack_decodes, rfl, rfl⟩
  have hb : Dhcp.ServerBytesMust (.ackInform relayInform) ackPayload := by
    constructor
    · intro rd h
      rw [ack_decodes] at h
      cases h
      decide
    · change ackPayload.length + 28 ≤ 576
      decide
  refine ⟨⟨fun _ => none, ?_, hc, ack_must, ?_, ?_, hb, ?_, trivial⟩,
    ?_, Dhcp.Interface.datagramSize_of_conforms ackDest rfl hc, ?_, ?_, ?_⟩
  · simp [Dhcp.ServerConfig.SelectOk, Dhcp.ServerConfig.choices, Dhcp.ServerConfig.hostReq,
      Dhcp.ServerConfig.later, ServerRunSemantics.config]
  · intro a b ha
    cases ha
  · exact ServerRunSemantics.no_selected_parameters (by rfl)
  · intro l h
    cases h
  · exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · change ackPayload.length + 20 + 8 ≤ 576
    decide
  · exact ⟨0xc0000201, rfl, rfl⟩
  · exact ⟨0xc0000201, rfl, rfl, rfl⟩

theorem former_relayInform_transition : FormerInformStep exampleServer sv0 relayReceived
    .consumed sv0 := by
  exact Or.inl ⟨rfl, by decide, rfl, .unknown _ _ rfl (by decide)⟩

theorem former_relayInform_transition_unique {o : ServerObservation} {next : ServerState}
    (h : FormerInformStep exampleServer sv0 relayReceived o next) :
    o = .consumed ∧ next = sv0 := by
  have hp : FormerReceivePool exampleServer relayReceived = none := by decide
  rcases h with ⟨_, _, hout, hreceive⟩ | ⟨bad, _, _⟩
  · cases hreceive with
    | unknown _ _ => exact ⟨hout, rfl⟩
    | inconsistent _ _ _ hpool _ _ | accepted _ _ _ _ _ hpool _ _ _ _ _ =>
      rw [hp] at hpool
      cases hpool
  · rcases bad with busy | full
    · exact (busy rfl).elim
    · exact (full (by decide)).elim

theorem every_former_engine_relayInform_silent {σ : Type} (impl : Interface.Server σ)
    (h : FormerInformObligation impl) :
    (impl.view (impl.step exampleEntropy (impl.start 0 [] []) (.receive relayReceived)).2) = sv0 := by
  obtain ⟨_, -, ht⟩ := h.2
  rw [h.1] at ht
  exact (former_relayInform_transition_unique ht).2

theorem relayInform_requires_protocol_reply (db db' : Dhcp.ServerDb) :
    ¬ Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      db relayInform none db' := by
  intro h
  obtain ⟨m, impossible⟩ := SemanticSatisfiable.inform_reply_required rfl rfl
    ⟨_, rfl, relayInform_full_reply db⟩ h.1
  cases impossible

/-- Every implementation meeting the former INFORM contract declines this
input. Treating that old refusal as an accepted protocol event is
inconsistent even with the complete reply-feasibility guard. -/
theorem no_former_protocol_adapter {σ : Type} (impl : Interface.Server σ) :
    ¬ (FormerInformObligation impl ∧
      ((impl.view (impl.step exampleEntropy (impl.start 0 [] [])
          (.receive relayReceived)).2).outputs = [] →
        Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
          ServerRunSemantics.emptyDb relayInform none ServerRunSemantics.emptyDb)) := by
  rintro ⟨hengine, hbridge⟩
  apply relayInform_requires_protocol_reply
  apply hbridge
  rw [every_former_engine_relayInform_silent impl hengine]
  rfl

/-- Out-of-scope admission is the engine's existing configured lookup,
and every raw INFORM response in that case leaves the state unchanged. -/
theorem unknown_inform_unchanged {c : ServerConfig} {entropy : Entropy}
    {s t : ServerState} {r : Received} (hkind : r.message.msgType = .inform)
    (hscope : receivePool c r = none) (h : ServerReceive c entropy s r t) : t = s := by
  cases h <;> simp_all [selectedOther, requestKind]

theorem emitted_inform_has_reply {c : ServerConfig} {entropy : Entropy}
    {s next : ServerState} {r : Received} {pool : Nat} {observation : ServerObservation}
    (hkind : r.message.msgType = .inform) (hscope : receivePool c r = some pool)
    (step : ServerTransition c entropy s (.receive r) observation next)
    (grew : next.outputs.length = s.outputs.length + 1) :
    ∃ reply, InformReply c r pool reply := by
  cases step with
  | receive receive _ _ =>
    cases receive with
    | inform pool' _ reply _ _ scope _ _ _ allowed _ =>
      rw [hscope] at scope
      cases scope
      exact ⟨reply, allowed⟩
    | _ => all_goals first
        | (change s.outputs.length = s.outputs.length + 1 at grew; omega)
        | simp_all
  | _ => all_goals (change s.outputs.length = s.outputs.length + 1 at grew; omega)

theorem in_scope_inform_sends {r : Received} {pool : Nat} {p : Pool}
    (hkind : r.message.msgType = .inform) (hscope : receivePool exampleServer r = some pool)
    (hpool : exampleServer.pools[pool]? = some p) (haddr : r.message.ciaddr ≠ 0)
    (hsubnet : onSubnet p r.message.ciaddr = true)
    (representable : ∃ reply, InformReply exampleServer r pool reply)
    {o : ServerObservation} {next : ServerState}
    (h : ServerTransition exampleServer exampleEntropy sv0 (.receive r) o next) :
    o = .consumed ∧ next.outputs.length = 1 := by
  cases h with
  | receive hr _ _ =>
    cases hr with
    | inform _ _ _ _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
    | informUnrepresentable pool' _ _ scope _ _ _ impossible =>
      rw [hscope] at scope
      cases scope
      exact (impossible representable).elim
    | inconsistentInform pool' p' _ hscope' hpool' bad =>
      rw [hscope] at hscope'
      cases hscope'
      rw [hpool] at hpool'
      cases hpool'
      rcases bad with bad | bad
      · exact (haddr bad).elim
      · rw [hsubnet] at bad
        cases bad
    | _ => all_goals simp_all [selectedOther, requestKind]
  | busyReceive _ hbusy => exact (hbusy rfl).elim
  | fullReceive _ hfull => exact (hfull (by decide)).elim

private def relayReply : Message :=
  { replyBase exampleServer relayReceived.message .ack 0xc0000201 with diagnostic := none }

private def relayDest : Dest := serverDestination relayReceived.message relayReply

theorem fixed_relayInform_transition : ServerTransition exampleServer exampleEntropy sv0
    (.receive relayReceived) .consumed { sv0 with outputs := [.send ⟨relayReply, relayDest⟩] } := by
  apply ServerTransition.receive (s := sv0)
  · apply ServerReceive.inform (pool := 0)
    · rfl
    · rfl
    · rfl
    · decide
    · decide
    · refine ⟨0xc0000201, by decide, ?_⟩
      apply packed_nil_intro none (.inr rfl) (by decide)
      exact fits_plain (by decide)
    · exact .inl ⟨rfl, fun _ _ _ _ impossible => (impossible rfl).elim⟩
  · rfl
  · decide

theorem former_lookup_misses_known_subnet :
    FormerReceivePool exampleServer relayReceived = none ∧
    receivePool exampleServer relayReceived = some 0 := by
  decide

theorem fixed_rejects_former_silence :
    ¬ ServerTransition exampleServer exampleEntropy sv0 (.receive relayReceived) .consumed sv0 := by
  intro h
  have impossible := (in_scope_inform_sends (pool := 0) (p := exampleServer.pools[0])
    rfl (by decide) rfl (by decide) (by decide)
    (emitted_inform_has_reply rfl (by decide) fixed_relayInform_transition (by decide)) h).2
  cases impossible

theorem fixed_relayInform_actual_output :
    let result := serverStep exampleServer exampleEntropy sv0 (.receive relayReceived)
    result.1 = .consumed ∧ result.2.outputs.length = 1 := by
  apply serverStep_all (P := fun o next => o = .consumed ∧ next.outputs.length = 1)
    ⟨_, _, fixed_relayInform_transition⟩
  intro o next h
  exact in_scope_inform_sends (pool := 0) (p := exampleServer.pools[0])
    rfl (by decide) rfl (by decide) (by decide)
    (emitted_inform_has_reply rfl (by decide) fixed_relayInform_transition (by decide)) h

def localReceived : Received :=
  { relayReceived with message := { relayReceived.message with giaddr := 0 } }

private def localReply : Message :=
  { replyBase exampleServer localReceived.message .ack 0xc0000201 with
    diagnostic := none }

private def localDest : Dest := serverDestination localReceived.message localReply

theorem localInform_transition : ServerTransition exampleServer exampleEntropy sv0
    (.receive localReceived) .consumed { sv0 with outputs := [.send ⟨localReply, localDest⟩] } := by
  apply ServerTransition.receive (s := sv0)
  · apply ServerReceive.inform (pool := 0)
    · rfl
    · rfl
    · rfl
    · decide
    · decide
    · refine ⟨0xc0000201, by decide, ?_⟩
      apply packed_nil_intro none (.inr rfl) (by decide)
      exact fits_plain (by decide)
    · exact .inl ⟨rfl, fun _ _ _ _ impossible => (impossible rfl).elim⟩
  · rfl
  · decide

theorem localInform_actual_output :
    let result := serverStep exampleServer exampleEntropy sv0 (.receive localReceived)
    result.1 = .consumed ∧ result.2.outputs.length = 1 := by
  have hp : receivePool exampleServer localReceived = some 0 := by decide
  have haddr : localReceived.message.ciaddr ≠ 0 := by decide
  have hsubnet : onSubnet exampleServer.pools[0] localReceived.message.ciaddr = true := by decide
  apply serverStep_all (P := fun o next => o = .consumed ∧ next.outputs.length = 1)
    ⟨_, _, localInform_transition⟩
  intro o next h
  exact in_scope_inform_sends rfl hp rfl haddr hsubnet
    (emitted_inform_has_reply rfl hp localInform_transition (by decide)) h

#print axioms relayInform_conforms
#print axioms emitted_inform_has_reply
#print axioms inform_known_subnet
#print axioms allocation_lookup_unchanged
#print axioms relayInform_requestOk
#print axioms relayInform_projected
#print axioms relayInform_full_reply
#print axioms former_relayInform_transition
#print axioms former_relayInform_transition_unique
#print axioms every_former_engine_relayInform_silent
#print axioms relayInform_requires_protocol_reply
#print axioms no_former_protocol_adapter
#print axioms unknown_inform_unchanged
#print axioms in_scope_inform_sends
#print axioms fixed_relayInform_transition
#print axioms former_lookup_misses_known_subnet
#print axioms fixed_rejects_former_silence
#print axioms fixed_relayInform_actual_output
#print axioms localInform_transition
#print axioms localInform_actual_output

end DhcpEngineSpec.ServerAdmission
