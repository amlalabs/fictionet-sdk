import Http3EngineSpec.DataProtocolRefinement
import Http3EngineSpec.MessageDispatchRefinement

namespace Http3Engine.Refinement

inductive DataInputProtocolRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (bytes : Bytes) (next : Connection) : Prop where
  | control (kind : row.kind = .control)
      (meaning : ControlDispatchRefines c state next row ⟨Http3Spec.FrameType.data, bytes⟩) :
      DataInputProtocolRefines c state id row interim bytes next
  | message (kind : row.kind = .request ∨ ∃ push, row.kind = .push push)
      (meaning : DataProtocolRefines c state id row interim bytes next) :
      DataInputProtocolRefines c state id row interim bytes next

theorem run_data_input_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (bytes : Bytes) (duplicates excess recover interim : Bool)
    (found : state.streams id = some row) (source : FramedSource row) (ready : DataReady state id) :
    DataInputProtocolRefines c state id row interim bytes
      (receiveFrame c state id (.data bytes) duplicates excess recover) := by
  obtain ⟨reading, control | message⟩ := source
  · apply DataInputProtocolRefines.control control
    apply run_control_frame_refines negotiation execution id row
      ⟨Http3Spec.FrameType.data, bytes⟩ Qpack.floorLimits (.data bytes)
      duplicates excess recover found reading control
    · unfold VarInt Http3Spec.FrameType.data
      exact Nat.zero_le _
    · simp [decodePeerFrame, Http3Spec.checkPayload, Http3Spec.FrameType.data,
        Http3Spec.isReservedH2FrameType]
  · apply DataInputProtocolRefines.message message
    rw [receive_data_dispatch c state id row bytes duplicates excess recover found reading message ready]
    exact run_data_protocol_refines configuration execution found reading message interim bytes

/-- A consumed DATA chunk supplies its source, byte bound, and sequencing
conditions through Step. The selected concrete receive operation is checked
against the complete HTTP/3 step on that actual content. -/
theorem step_data_input_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state after : Connection}
    (execution : Run c (initial c negotiated) events state) {id : Nat} {bytes : Bytes}
    (step : Step c state (.dataChunk id bytes) after) (interim : Bool) :
    VarInt bytes.length ∧ ∃ row, state.streams id = some row ∧
      DataInputProtocolRefines c state id row interim bytes
        (receiveFrame c state id (.data bytes) false false false) := by
  obtain ⟨bounded, ⟨row, found, source⟩, ready⟩ := step_data_chunk_admission step
  exact ⟨bounded, row, found,
    run_data_input_protocol_refines configuration negotiation execution id row bytes
      false false false interim found source ready⟩

#print axioms run_data_input_protocol_refines
#print axioms step_data_input_protocol_refines

end Http3Engine.Refinement
