import Http3EngineSpec.ControlDispatchRefinement
import Http3EngineSpec.DecodedHeadersRefinement

namespace Http3Engine.Refinement

theorem receive_data_dispatch (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (bytes : Bytes) (duplicates excess recover : Bool)
    (found : state.streams id = some row) (reading : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (ready : DataReady state id) :
    receiveFrame c state id (.data bytes) duplicates excess recover = messageData c state id row bytes := by
  obtain ⟨empty, pushReady⟩ := ready row found
  rcases message with request | ⟨push, pushed⟩ <;>
    simp [receiveFrame, *, placementError, Frame.sec,
      Frame.unknownType, processFrame]

def DataDispatchRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (bytes : Bytes) (next : Connection) : Prop :=
  match row.kind with
  | .control => ControlDispatchRefines c state next row ⟨Http3Spec.FrameType.data, bytes⟩
  | .request | .push _ => DataRefines c state id row interim (receivingMessageKind c row) bytes next
  | _ => False

theorem run_data_frame_refines {c : Config} {negotiated : Negotiated}
    (negotiation : NegotiatedValid c negotiated) {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (bytes : Bytes) (duplicates excess recover interim : Bool)
    (found : state.streams id = some row) (source : FramedSource row) (ready : DataReady state id) :
    DataDispatchRefines c state id row interim bytes
      (receiveFrame c state id (.data bytes) duplicates excess recover) := by
  obtain ⟨reading, control | request | ⟨push, pushed⟩⟩ := source
  · simp only [DataDispatchRefines, control]
    apply run_control_frame_refines negotiation execution id row
      ⟨Http3Spec.FrameType.data, bytes⟩ Qpack.floorLimits (.data bytes)
      duplicates excess recover found reading control
    · unfold VarInt Http3Spec.FrameType.data
      exact Nat.zero_le _
    · simp [decodePeerFrame, Http3Spec.checkPayload, Http3Spec.FrameType.data,
        Http3Spec.isReservedH2FrameType]
  · simp only [DataDispatchRefines, request]
    rw [receive_data_dispatch c state id row bytes duplicates excess recover found reading (Or.inl request) ready]
    exact run_messageData_protocol execution found interim (receivingMessageKind c row) bytes
  · simp only [DataDispatchRefines, pushed]
    rw [receive_data_dispatch c state id row bytes duplicates excess recover found reading (Or.inr ⟨push, pushed⟩) ready]
    exact run_messageData_protocol execution found interim (receivingMessageKind c row) bytes

theorem step_data_chunk_admission {c : Config} {before after : Connection} {id : Nat} {bytes : Bytes}
    (step : Step c before (.dataChunk id bytes) after) :
    VarInt bytes.length ∧ (∃ row, before.streams id = some row ∧ FramedSource row) ∧ DataReady before id := by
  have admitted {next : Connection} (core : CoreStep c before (.dataChunk id bytes) next) :
      VarInt bytes.length ∧ (∃ row, before.streams id = some row ∧ FramedSource row) ∧ DataReady before id := by
    cases core
    exact ⟨by assumption, by assumption, by assumption⟩
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result <;> first
      | exact admitted (by assumption)
      | contradiction
  · cases drain

/-- The actual DATA-chunk admission supplies the live parser source and
ordered readiness. No caller-supplied message-cache or readiness premise is
needed to refine the selected core receive operation. -/
theorem run_data_chunk_refines {c : Config} {negotiated : Negotiated}
    (negotiation : NegotiatedValid c negotiated) {events : List Event} {state after : Connection}
    (execution : Run c (initial c negotiated) events state) {id : Nat} {bytes : Bytes}
    (step : Step c state (.dataChunk id bytes) after) (interim : Bool) :
    ∃ row, state.streams id = some row ∧ DataDispatchRefines c state id row interim bytes
      (receiveFrame c state id (.data bytes) false false false) := by
  obtain ⟨_, ⟨row, found, source⟩, ready⟩ := step_data_chunk_admission step
  exact ⟨row, found, run_data_frame_refines negotiation execution id row bytes false false false interim
    found source ready⟩

#print axioms receive_data_dispatch
#print axioms run_data_frame_refines
#print axioms step_data_chunk_admission
#print axioms run_data_chunk_refines

end Http3Engine.Refinement
