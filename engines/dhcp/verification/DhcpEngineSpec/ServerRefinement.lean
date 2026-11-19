import DhcpEngineSpec.Satisfiable
import DhcpEngineSpec.SemanticSatisfiable
import DhcpEngineSpec.ServerRunSemantics

namespace DhcpEngineSpec.ServerRefinement

open Dhcp (Bytes IPv4)
open Satisfiable

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- A routed client on another subnet sends a well-formed INFORM. -/
def remoteInform : Dhcp.Message :=
  { discoverWire with
    ciaddr := 0xc633640a
    broadcast := false
    opts := Dhcp.collect [(53, [8]), (57, [2, 64])] }

def remoteReceived : Received where
  message := {
    msgType := .inform
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    ciaddr := 0xc633640a
    maximumSize := some 576 }
  interfaceAddress := 0xc0000201
  directUnicastPossible := true

def remotePayload : Bytes :=
  [1, 1, 6, 0, 18, 52, 86, 120, 0, 0, 0, 0, 198, 51, 100, 10] ++
    List.replicate 12 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++ Dhcp.cookie ++
    [53, 1, 8, 57, 2, 2, 64, 255]

private def remoteAck : Dhcp.Message :=
  { remoteInform with
    op := .bootReply
    opts := Dhcp.collect [(53, [5]), (54, [192, 0, 2, 1])] }

private def remoteAckPayload : Bytes :=
  [2, 1, 6, 0, 18, 52, 86, 120, 0, 0, 0, 0, 198, 51, 100, 10] ++
    List.replicate 12 0 ++ [2, 0, 0, 0, 0, 1] ++ List.replicate 202 0 ++ Dhcp.cookie ++
    [53, 1, 5, 54, 4, 192, 0, 2, 1, 255]

theorem remoteInform_conforms : Dhcp.Conforms remotePayload remoteInform := by
  refine ⟨⟨remoteInform, [(53, [8]), (57, [2, 64])], []⟩, ?_, rfl, rfl⟩
  with_unfolding_all rfl

theorem remoteInform_requestOk : Dhcp.ServerRequestOk remoteInform := by
  refine ⟨remotePayload, .inform 0xc633640a, remoteInform_conforms, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro c
  unfold Dhcp.clientOptionRule Dhcp.Req.mustHold
  split <;> decide +revert +kernel

theorem remoteInform_projected : Interface.ofWire remoteInform = some remoteReceived.message := by
  decide +kernel

private theorem remoteAck_decodes : Dhcp.decode remoteAckPayload =
    .ok ⟨remoteAck, [(53, [5]), (54, [192, 0, 2, 1])], []⟩ := by
  with_unfolding_all rfl

theorem remoteInform_core_reply :
    ∃ m b, Dhcp.Conforms b m ∧
      Dhcp.ServerSendMust ServerRunSemantics.self (.ackInform remoteInform) m ∧
      Dhcp.ServerBytesMust (.ackInform remoteInform) b := by
  refine ⟨remoteAck, remoteAckPayload,
    ⟨⟨remoteAck, [(53, [5]), (54, [192, 0, 2, 1])], []⟩, remoteAck_decodes, rfl, rfl⟩,
    ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, trivial, rfl, rfl,
      rfl, rfl, rfl, ?_, ?_, ⟨0xc0000201, rfl, rfl⟩, trivial⟩
    · intro c
      unfold Dhcp.serverOptionRule Dhcp.Req.mustHold
      split <;> decide +revert +kernel
    · intro id h
      cases h
  · constructor
    · intro rd h
      rw [remoteAck_decodes] at h
      cases h
      decide
    · change remoteAckPayload.length + 28 ≤ 576
      decide

theorem remoteInform_transition : ServerTransition exampleServer exampleEntropy sv0
    (.receive remoteReceived) .consumed sv0 := by
  exact .receive (.unknownSubnet _ _ (by decide) (Or.inr (Or.inr rfl))) rfl (by decide)

theorem remoteInform_transition_unique {o : ServerObservation} {next : ServerState}
    (h : ServerTransition exampleServer exampleEntropy sv0 (.receive remoteReceived) o next) :
    o = .consumed ∧ next = sv0 := by
  have hp : receivePool exampleServer remoteReceived = none := by decide
  cases h with
  | receive hr _ _ =>
    cases hr with
    | unknownSubnet _ _ => exact ⟨rfl, rfl⟩
    | _ =>
      all_goals (exfalso; try simp only [hp] at *)
      all_goals (subst_vars; simp_all +decide [remoteReceived])
  | busyReceive _ hbusy => exact (hbusy rfl).elim
  | fullReceive _ hfull => exact (hfull (by decide)).elim

/-- The example configuration and the empty restart are in every
implementation's domain, and so is this INFORM (its payload conforms), by
the obligations' own `supportsRealistic`, `restoresRealistic` and
`admitsRealistic`. -/
theorem remoteInform_admitted {σ : Type} (impl : Interface.Server σ)
    (h : Interface.ServerObligations exampleServer impl) :
    impl.supports exampleServer ∧ impl.restores 0 [] [] ∧
      impl.admits (impl.view (impl.start 0 [] [])) (.receive remoteReceived) := by
  have restored := h.restoresRealistic 0 [] [] empty_database_sound empty_database_fits
  refine ⟨h.supportsRealistic exampleServer_sound exampleServer_fits, restored, ?_⟩
  rw [h.start 0 [] [] restored]
  exact h.admitsRealistic exampleEntropy 0 [] [] [] [] _ _
    (.nil exampleServer_sound empty_database_sound)
    (by simp [Interface.ServerRealistic, Interface.serverTicks, Interface.serverTickOf])
    ⟨remotePayload, remoteInform, Interface.Deliverable.of_conforms remoteInform_conforms,
      remoteInform_projected⟩

theorem every_engine_remoteInform_silent {σ : Type} (impl : Interface.Server σ)
    (h : Interface.ServerObligations exampleServer impl) :
    (impl.view (impl.step exampleEntropy (impl.start 0 [] []) (.receive remoteReceived)).2) = sv0 := by
  obtain ⟨supported, restored, admitted⟩ := remoteInform_admitted impl h
  have hstart := h.start 0 [] [] restored
  obtain ⟨o, -, ht⟩ := h.step exampleServer_sound supported exampleEntropy 0 [] []
    (impl.start 0 [] []) (.receive remoteReceived) empty_database_sound restored .start admitted
    ⟨.consumed, sv0, by rw [hstart]; exact remoteInform_transition⟩
  rw [hstart] at ht
  exact (remoteInform_transition_unique ht).2

theorem remoteInform_silence_conflict (db db' : Dhcp.ServerDb) :
    ¬ SemanticSatisfiable.CoreOnlyInformStep ServerRunSemantics.self db remoteInform none db' := by
  intro h
  rcases h.2 with ⟨_, impossible⟩ | ⟨reply, impossible⟩
  · exact impossible remoteInform_core_reply
  · cases impossible

theorem no_core_only_refinement {σ : Type} (impl : Interface.Server σ) :
    ¬ (Interface.ServerObligations exampleServer impl ∧
      ((impl.view (impl.step exampleEntropy (impl.start 0 [] [])
          (.receive remoteReceived)).2).outputs = [] →
        SemanticSatisfiable.CoreOnlyInformStep ServerRunSemantics.self
          ServerRunSemantics.emptyDb remoteInform none ServerRunSemantics.emptyDb)) := by
  rintro ⟨hengine, hbridge⟩
  apply remoteInform_silence_conflict
  apply hbridge
  rw [every_engine_remoteInform_silent impl hengine]
  rfl

theorem remoteInform_no_full_reply (db : Dhcp.ServerDb) :
    ¬ ∃ x, x.1 = .ackInform remoteInform ∧
      Dhcp.ServerReplyOk ServerRunSemantics.self ServerRunSemantics.config
        0xc0000201 db remoteInform x := by
  rintro ⟨x, _, h⟩
  obtain ⟨a, _, hnet, _⟩ := h.2.2.2.2.2
  change (0xc633640a : UInt32) &&& 0xffffff00 = 0xc0000200 at hnet
  exact (by decide : (0xc633640a : UInt32) &&& 0xffffff00 ≠ 0xc0000200) hnet

theorem remoteInform_refused_correct (db : Dhcp.ServerDb) :
    Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      db remoteInform none db := by
  constructor
  · exact ⟨⟨rfl, rfl⟩, Or.inl ⟨rfl, remoteInform_no_full_reply db⟩⟩
  · intro x h
    cases h

theorem every_engine_remoteInform_refined {σ : Type} (impl : Interface.Server σ)
    (h : Interface.ServerObligations exampleServer impl) :
    (impl.view (impl.step exampleEntropy (impl.start 0 [] [])
      (.receive remoteReceived)).2).outputs = [] ∧
    Dhcp.ServerStepOk ServerRunSemantics.self ServerRunSemantics.config 0 0xc0000201
      ServerRunSemantics.emptyDb remoteInform none ServerRunSemantics.emptyDb := by
  exact ⟨by rw [every_engine_remoteInform_silent impl h]; rfl,
    remoteInform_refused_correct _⟩

#print axioms remoteInform_conforms
#print axioms remoteInform_requestOk
#print axioms remoteInform_projected
#print axioms remoteInform_core_reply
#print axioms remoteInform_transition
#print axioms remoteInform_transition_unique
#print axioms remoteInform_admitted
#print axioms every_engine_remoteInform_silent
#print axioms remoteInform_silence_conflict
#print axioms no_core_only_refinement
#print axioms remoteInform_no_full_reply
#print axioms remoteInform_refused_correct
#print axioms every_engine_remoteInform_refined

end DhcpEngineSpec.ServerRefinement
