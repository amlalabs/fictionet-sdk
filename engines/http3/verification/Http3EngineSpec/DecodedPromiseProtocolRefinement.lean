import Http3EngineSpec.PromiseProtocolRefinement
import Http3EngineSpec.DecodedPromiseRefinement

namespace Http3Engine.Refinement

theorem acknowledged_encoding {state : Connection} (valid : EncodingState state)
    (id : Nat) (sec : Section) (stream : VarInt id) :
    EncodingState (acknowledgedSection state id sec) := by
  unfold acknowledgedSection
  split
  · exact valid
  · refine { valid with feedback := ?_ }
    intro item member
    rcases List.mem_append.mp member with old | fresh
    · exact valid.feedback item old
    · simp only [List.mem_singleton] at fresh
      subst item
      exact stream

inductive DecodedPromiseProtocolRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id push : Nat) (row : Stream) (sec : Section) (body : Bytes)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (excess recover : Bool) : Connection → Prop where
  | decompression
      (error : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.error Qpack.dfConnection)) :
      DecodedPromiseProtocolRefines limits c state id push row sec body connection message wire excess recover
        (connectionError state .decompression)
  | oversized
      (certificate : BodyRefines limits state.qpack.decoding sec body
        (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id) .oversized) :
      DecodedPromiseProtocolRefines limits c state id push row sec body connection message wire excess recover
        (oversizedHeaders c state id row)
  | promise (fields : List FieldLine) (references : List Nat)
      (decoded : Qpack.decodeLines limits (tableView state.qpack.decoding) sec.required sec.base
        body (Qpack.isRequestStream id) = .ok (fields, requiredCount references))
      (allowed : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.decoded sec.required fields))
      (acknowledged : pendingAcknowledgments (acknowledgedSection state id sec) =
        (({ sectionContext c state with toAck := pendingAcknowledgments state }).afterSection id
          (.decoded sec.required fields)).toAck)
      (meaning : PromiseProtocolRefines c (acknowledgedSection state id sec) id push
        connection message wire fields recover next) :
      DecodedPromiseProtocolRefines limits c state id push row sec body connection message wire excess recover next

/-- The original PUSH_PROMISE payload determines the push ID and field block;
the actual block's representation octets determine the QPACK result. ACKs only
append feedback, so all retained HTTP certificates remain available. -/
theorem decoded_promise_protocol_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id push : Nat) (row : Stream) (sec : Section)
    (limits : Qpack.Limits) (body block : Bytes) (excess recover : Bool)
    (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState) (wire : Http3Spec.RawFrame)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
    (payload : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (encoding : EncodingState state) (responses : ResponseState state) (received : ReceivingState state)
    (context : PushContext c state) (declarations : PushDeclarations c state) (stream : VarInt id)
    (view : PromiseView c state push connection) (client : c.role = .client) (bounded : VarInt push)
    (granted : ∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum)
    (notTunnel : message.tunnel = false) (history : connection.receivedPushes = []) :
    DecodedPromiseProtocolRefines limits c state id push row sec body connection message wire excess recover
      (decodeFrameSection c state id row (.pushPromise push sec) sec excess recover) := by
  have static : c.staticTable = normativeStaticTable := configuration.2.1
  have correct := decode_body_refines (table := state.qpack.decoding) parsed
    (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id)
  rw [← static] at correct
  unfold decodeFrameSection
  cases decoded : decodeWithMaximum c.staticTable state.qpack.decoding sec
      (settingsValues c.localSettings).fields with
  | invalid =>
    rw [decoded] at correct
    exact .decompression correct
  | oversized =>
    rw [decoded] at correct
    exact .oversized correct
  | complete fields references =>
    rw [decoded] at correct
    by_cases reject : excess = true ∧ requiredCount references < sec.required
    · simp only [reject]
      apply DecodedPromiseProtocolRefines.decompression
      simpa only [reject, and_self, ite_true] using correct.2
    · simp only [reject, ite_false]
      apply DecodedPromiseProtocolRefines.promise fields references correct.1
      · simpa only [BodyRefines, reject, ite_false] using correct.2
      · exact section_acknowledgments_protocol c state id sec fields
      · apply promise_protocol_refines (acknowledged_encoding encoding id sec stream)
          (show ResponseState (acknowledgedSection state id sec) by
            unfold acknowledgedSection; split <;> exact responses)
          (show ReceivingState (acknowledgedSection state id sec) by
            unfold acknowledgedSection; split <;> exact received)
          (show PushContext c (acknowledgedSection state id sec) by
            unfold acknowledgedSection; split <;> exact context)
          (show PushDeclarations c (acknowledgedSection state id sec) by
            unfold acknowledgedSection; split <;> exact declarations)
          id push connection message wire block fields recover payload
          (promise_view_acknowledged view id sec) client bounded _ notTunnel history
        unfold acknowledgedSection
        split <;> exact granted

#print axioms acknowledged_encoding
#print axioms decoded_promise_protocol_refines

end Http3Engine.Refinement
