import DhcpEngineSpec.ServerAdmission

namespace DhcpEngineSpec.InformNetwork

open Dhcp (Bytes IPv4)
open Satisfiable

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The former network selection preferred the relay address even for
INFORM, whose already configured client address determines its subnet. -/
def FormerNetOf (req : Dhcp.Message) (iface : IPv4) : IPv4 :=
  if req.giaddr ≠ 0 then req.giaddr
  else if req.ciaddr ≠ 0 then req.ciaddr else iface

def request : Dhcp.Message :=
  { ServerAdmission.relayInform with giaddr := 0xc63364fe }

def received : Received :=
  { ServerAdmission.relayReceived with message :=
    { ServerAdmission.relayReceived.message with giaddr := 0xc63364fe } }

def payload : Bytes :=
  ServerAdmission.relayPayload.take 24 ++ [198, 51, 100, 254] ++
    ServerAdmission.relayPayload.drop 28

theorem request_conforms : Dhcp.Conforms payload request := by
  refine ⟨⟨request, [(53, [8]), (57, [2, 64])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

theorem request_ok : Dhcp.ServerRequestOk request := by
  refine ⟨payload, .inform 0xc000020a, request_conforms, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro c
  unfold Dhcp.clientOptionRule Dhcp.Req.mustHold
  split <;> decide +revert +kernel

theorem request_projected : Interface.ofWire request = some received.message := by
  decide +kernel

/-- This is the exact former reachability conjunct of ServerReplyOk. -/
def FormerReplyNetworkMust (m : Dhcp.Message) : Prop :=
  ∃ a, m.serverId = some a ∧
    ServerRunSemantics.config.reachable
      (ServerRunSemantics.config.subnetOf (FormerNetOf request 0xc0000201)) a

theorem former_network_rejects_every_reply (m : Dhcp.Message) : ¬ FormerReplyNetworkMust m := by
  rintro ⟨a, _, hnet, _⟩
  change (0xc63364fe : UInt32) &&& 0xffffff00 = 0xc0000200 at hnet
  exact (by decide : (0xc63364fe : UInt32) &&& 0xffffff00 ≠ 0xc0000200) hnet

theorem inform_network_is_client (req : Dhcp.Message) (iface : IPv4)
    (hkind : req.msgType = some .inform) (haddr : req.ciaddr ≠ 0) :
    Dhcp.netOf req iface = req.ciaddr := by
  simp [Dhcp.netOf, hkind, haddr]

theorem other_network_selection_unchanged (req : Dhcp.Message) (iface : IPv4)
    (hkind : req.msgType ≠ some .inform) : Dhcp.netOf req iface = FormerNetOf req iface := by
  simp [Dhcp.netOf, FormerNetOf, hkind]

theorem fixed_rejects_former_network :
    FormerNetOf request 0xc0000201 = 0xc63364fe ∧
    Dhcp.netOf request 0xc0000201 = 0xc000020a ∧
    Dhcp.netOf request 0xc0000201 ≠ FormerNetOf request 0xc0000201 := by
  decide

private def reply : Message :=
  { replyBase exampleServer received.message .ack 0xc0000201 with diagnostic := none }

private def dest : Dest := serverDestination received.message reply

theorem engine_transition : ServerTransition exampleServer exampleEntropy sv0
    (.receive received) .consumed { sv0 with outputs := [.send ⟨reply, dest⟩] } := by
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

theorem actual_engine_output :
    let result := serverStep exampleServer exampleEntropy sv0 (.receive received)
    result.1 = .consumed ∧ result.2.outputs.length = 1 := by
  apply serverStep_all (P := fun o next => o = .consumed ∧ next.outputs.length = 1)
    ⟨_, _, engine_transition⟩
  intro o next h
  exact ServerAdmission.in_scope_inform_sends (pool := 0) (p := exampleServer.pools[0])
    rfl (by decide) rfl (by decide) (by decide)
    (ServerAdmission.emitted_inform_has_reply rfl (by decide) engine_transition (by decide)) h

private def wireReply : Dhcp.Message :=
  { request with
    op := .bootReply
    ciaddr := 0
    opts := Dhcp.collect [(53, [5]), (54, [192, 0, 2, 1])] }

private def replyPayload : Bytes :=
  [2, 1, 6, 0, 18, 52, 86, 120, 0, 0, 0, 0] ++ List.replicate 12 0 ++
    [198, 51, 100, 254, 2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++ Dhcp.cookie ++
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 255]

private theorem wireReply_decodes : Dhcp.decode replyPayload =
    .ok ⟨wireReply, [(53, [5]), (54, [192, 0, 2, 1])], []⟩ := by
  with_unfolding_all rfl

theorem reply_means : Interface.Means wireReply reply :=
  Interface.Means.of_ofWire (by decide +kernel)

private theorem wireReply_must :
    Dhcp.ServerSendMust ServerRunSemantics.self (.ackInform request) wireReply := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, trivial, rfl, rfl,
    rfl, rfl, rfl, ?_, ?_, ⟨0xc0000201, rfl, rfl⟩, trivial⟩
  · intro c
    unfold Dhcp.serverOptionRule Dhcp.Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    cases h

theorem full_reply (db : Dhcp.ServerDb) :
    Dhcp.ServerReplyOk ServerRunSemantics.self ServerRunSemantics.config 0xc0000201 db request
      (.ackInform request, wireReply, replyPayload, dest.toWire) := by
  have hc : Dhcp.Conforms replyPayload wireReply :=
    ⟨⟨wireReply, [(53, [5]), (54, [192, 0, 2, 1])], []⟩, wireReply_decodes, rfl, rfl⟩
  have hb : Dhcp.ServerBytesMust (.ackInform request) replyPayload := by
    constructor
    · intro rd h
      rw [wireReply_decodes] at h
      cases h
      decide
    · change replyPayload.length + 28 ≤ 576
      decide
  refine ⟨⟨fun _ => none, ?_, hc, wireReply_must, ?_, ?_, hb, ?_, trivial⟩,
    ?_, Dhcp.Interface.datagramSize_of_conforms dest.toWire rfl hc, ?_, ?_, ?_⟩
  · simp [Dhcp.ServerConfig.SelectOk, Dhcp.ServerConfig.choices, Dhcp.ServerConfig.hostReq,
      Dhcp.ServerConfig.later, ServerRunSemantics.config]
  · intro a b ha
    cases ha
  · exact ServerRunSemantics.no_selected_parameters (by rfl)
  · intro l h
    cases h
  · exact ⟨by decide +kernel, rfl, rfl, rfl⟩
  · change replyPayload.length + 20 + 8 ≤ 576
    decide
  · exact ⟨0xc0000201, rfl, rfl⟩
  · exact ⟨0xc0000201, rfl, rfl, rfl⟩

/-- The same concrete raw ACK has a complete valid protocol step after
the network calculation follows ciaddr instead of the relay address. -/
theorem fixed_step_and_former_conflict :
    ServerTransition exampleServer exampleEntropy sv0 (.receive received) .consumed
      { sv0 with outputs := [.send ⟨reply, dest⟩] } ∧
    Interface.Means wireReply reply ∧
    Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      ServerRunSemantics.emptyDb request
      (some (.ackInform request, wireReply, replyPayload, dest.toWire)) ServerRunSemantics.emptyDb ∧
    ¬ FormerReplyNetworkMust wireReply := by
  exact ⟨engine_transition, reply_means,
    ⟨⟨⟨rfl, rfl⟩, Or.inr ⟨wireReply, rfl⟩⟩,
      fun _ h => by cases h; exact full_reply _⟩,
    former_network_rejects_every_reply _⟩

#print axioms request_conforms
#print axioms request_ok
#print axioms request_projected
#print axioms former_network_rejects_every_reply
#print axioms inform_network_is_client
#print axioms other_network_selection_unchanged
#print axioms fixed_rejects_former_network
#print axioms engine_transition
#print axioms actual_engine_output
#print axioms reply_means
#print axioms full_reply
#print axioms fixed_step_and_former_conflict

end DhcpEngineSpec.InformNetwork
