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
  refine ⟨⟨fun _ => none, ?_, hc, ack_must, ?_, ?_, hb, ?_⟩,
    ?_, Dhcp.Interface.datagramSize_of_conforms ackDest rfl hc, ?_, ?_, ?_⟩
  · simp [Dhcp.ServerConfig.SelectOk, Dhcp.ServerConfig.choices, Dhcp.ServerConfig.hostReq,
      Dhcp.ServerConfig.later, ServerRunSemantics.config]
  · intro a b ha
    cases ha
  · exact ServerRunSemantics.no_selected_parameters (by rfl)
  · intro l h
    cases h
  · exact ⟨rfl, rfl, rfl⟩
  · change ackPayload.length + 20 + 8 ≤ 576
    decide
  · exact ⟨0xc0000201, rfl, rfl⟩
  · exact ⟨0xc0000201, rfl, rfl, rfl⟩

theorem relayInform_transition : ServerTransition exampleServer exampleEntropy sv0
    (.receive relayReceived) .consumed sv0 := by
  exact .receive (.unknownSubnet _ _ (by decide) (Or.inr (Or.inr rfl))) rfl (by decide)

theorem relayInform_transition_unique {o : ServerObservation} {next : ServerState}
    (h : ServerTransition exampleServer exampleEntropy sv0 (.receive relayReceived) o next) :
    o = .consumed ∧ next = sv0 := by
  have hp : receivePool exampleServer relayReceived = none := by decide
  cases h with
  | receive hr _ _ =>
    cases hr with
    | unknownSubnet _ _ => exact ⟨rfl, rfl⟩
    | _ =>
      all_goals (exfalso; try simp only [hp] at *)
      all_goals (subst_vars; simp_all +decide [relayReceived, ServerRefinement.remoteReceived])
  | busyReceive _ hbusy => exact (hbusy rfl).elim
  | fullReceive _ hfull => exact (hfull (by decide)).elim

theorem every_engine_relayInform_silent {σ : Type} (impl : Interface.Server σ)
    (h : Interface.ServerObligations exampleServer impl) :
    (impl.view (impl.step exampleEntropy (impl.start 0 [] []) (.receive relayReceived)).2) = sv0 := by
  have ht := h.step exampleServer_sound exampleEntropy 0 [] [] (impl.start 0 [] [])
    (.receive relayReceived) empty_database_sound .start
    ⟨.consumed, sv0, by rw [h.start]; exact relayInform_transition⟩
  rw [h.start] at ht
  exact (relayInform_transition_unique ht).2

theorem relayInform_requires_protocol_reply (db db' : Dhcp.ServerDb) :
    ¬ Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      db relayInform none db' := by
  intro h
  obtain ⟨m, impossible⟩ := SemanticSatisfiable.inform_reply_required rfl rfl
    ⟨_, rfl, relayInform_full_reply db⟩ h.1
  cases impossible

/-- Every implementation meeting the raw engine contract declines this
input. Treating that provider refusal as an accepted protocol event is
inconsistent even with the complete reply-feasibility guard. -/
theorem no_unconditional_protocol_adapter {σ : Type} (impl : Interface.Server σ) :
    ¬ (Interface.ServerObligations exampleServer impl ∧
      ((impl.view (impl.step exampleEntropy (impl.start 0 [] [])
          (.receive relayReceived)).2).outputs = [] →
        Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
          ServerRunSemantics.emptyDb relayInform none ServerRunSemantics.emptyDb)) := by
  rintro ⟨hengine, hbridge⟩
  apply relayInform_requires_protocol_reply
  apply hbridge
  rw [every_engine_relayInform_silent impl hengine]
  rfl

/-- Out-of-scope admission is the engine's existing configured lookup,
and every raw INFORM response in that case leaves the state unchanged. -/
theorem unknown_inform_unchanged {c : ServerConfig} {entropy : Entropy}
    {s t : ServerState} {r : Received} (hkind : r.message.msgType = .inform)
    (hscope : receivePool c r = none) (h : ServerReceive c entropy s r t) : t = s := by
  cases h <;> simp_all [selectedOther, requestKind]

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
  cases h with
  | receive hr _ _ =>
    cases hr with
    | inform _ _ _ _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
    | inconsistentInform pool p _ hpool hget bad =>
      rw [hp] at hpool
      cases hpool
      have : p = exampleServer.pools[0] := Option.some.inj hget.symm
      subst p
      rcases bad with bad | bad
      · exact (haddr bad).elim
      · rw [hsubnet] at bad
        cases bad
    | _ =>
      all_goals (exfalso; try simp only [hp, Option.some.injEq] at *)
      all_goals (subst_vars; simp_all +decide [localReceived, relayReceived,
        ServerRefinement.remoteReceived])
  | busyReceive _ hbusy => exact (hbusy rfl).elim
  | fullReceive _ hfull => exact (hfull (by decide)).elim

#print axioms relayInform_conforms
#print axioms relayInform_requestOk
#print axioms relayInform_projected
#print axioms relayInform_full_reply
#print axioms relayInform_transition
#print axioms relayInform_transition_unique
#print axioms every_engine_relayInform_silent
#print axioms relayInform_requires_protocol_reply
#print axioms no_unconditional_protocol_adapter
#print axioms unknown_inform_unchanged
#print axioms localInform_transition
#print axioms localInform_actual_output

end DhcpEngineSpec.ServerAdmission
