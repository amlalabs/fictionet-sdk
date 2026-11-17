import Http3EngineSpec.DecodedHeadersRefinement
import Http3EngineSpec.HeadersProtocolRefinement

namespace Http3Engine.Refinement

theorem acknowledged_streams (state : Connection) (id : Nat) (sec : Section) :
    (acknowledgedSection state id sec).streams = state.streams := by
  unfold acknowledgedSection
  split <;> rfl

theorem acknowledged_snapshot (c : Config) (state : Connection) (id : Nat) (sec : Section) :
    promiseSnapshot c (acknowledgedSection state id sec) = promiseSnapshot c state := by
  unfold acknowledgedSection
  split
  · rfl
  · simp only [promiseSnapshot, livePromises, livePromiseFields, livePushChoices, livePushUsability,
      discardedPromises, DiscardedPush, grantedPushes]
    congr 1

theorem acknowledged_headers_verdict (c : Config) (state : Connection) (id : Nat) (sec : Section)
    (row : Stream) (interim : Bool) (payload : Bytes) (fields : List FieldLine) (recover : Bool) :
    headersVerdict c (acknowledgedSection state id sec) id row interim payload fields recover =
      headersVerdict c state id row interim payload fields recover := by
  unfold headersVerdict
  rw [acknowledged_snapshot]

inductive DecodedHeadersProtocolRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (sec : Section) (body payload : Bytes)
    (excess recover interim : Bool) : Connection → Prop where
  | decompression
      (error : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.error Qpack.dfConnection)) :
      DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim
        (connectionError state .decompression)
  | oversized
      (certificate : BodyRefines limits state.qpack.decoding sec body
        (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id) .oversized) :
      DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim
        (oversizedHeaders c state id row)
  | message (fields : List FieldLine) (references : List Nat)
      (decoded : Qpack.decodeLines limits (tableView state.qpack.decoding) sec.required sec.base
        body (Qpack.isRequestStream id) = .ok (fields, requiredCount references))
      (allowed : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.decoded sec.required fields))
      (acknowledged : pendingAcknowledgments (acknowledgedSection state id sec) =
        (({ sectionContext c state with toAck := pendingAcknowledgments state }).afterSection id
          (.decoded sec.required fields)).toAck)
      (meaning : HeadersProtocolRefines c (acknowledgedSection state id sec) id row interim
        payload fields recover next) :
      DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim next

/-- The decoder uses the actual representation octets. Its successful
branch records the QPACK ACK and then selects an outcome allowed by the
complete HTTP step on those decoded fields and the original frame payload. -/
theorem decoded_headers_protocol_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id : Nat) (row : Stream) (sec : Section)
    (limits : Qpack.Limits) (body payload : Bytes) (excess recover interim : Bool)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
    (responses : ResponseState state) (found : state.streams id = some row)
    (declaration : ReceivedDeclaration row) (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (method : ∀ push, row.kind = .push push →
      Http3Spec.promisedMethod (promiseSnapshot c state).promised push = (receivingMeaning row interim).method)
    (rejection : (match receivingStream c id row (receivingMeaning row interim) with
      | .request sid _ _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway sid
      | .push push _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
          Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability
      | _ => false) = false) :
    DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim
      (decodeFrameSection c state id row (.headers sec) sec excess recover) := by
  have static : c.staticTable = normativeStaticTable := configuration.2.1
  have correct := decode_body_refines (table := state.qpack.decoding) parsed
    (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id)
  rw [← static] at correct
  unfold decodeFrameSection
  cases decoded : decodeWithMaximum c.staticTable state.qpack.decoding sec
      (settingsValues c.localSettings).fields with
  | invalid =>
    rw [decoded] at correct
    exact DecodedHeadersProtocolRefines.decompression correct
  | oversized =>
    rw [decoded] at correct
    exact DecodedHeadersProtocolRefines.oversized correct
  | complete fields references =>
    rw [decoded] at correct
    by_cases reject : excess = true ∧ requiredCount references < sec.required
    · simp only [reject]
      apply DecodedHeadersProtocolRefines.decompression
      simpa only [reject, and_self, ite_true] using correct.2
    · simp only [reject, ite_false]
      apply DecodedHeadersProtocolRefines.message fields references correct.1
      · simpa only [BodyRefines, reject, ite_false] using correct.2
      · exact section_acknowledgments_protocol c state id sec fields
      · apply headers_protocol_refines c (acknowledgedSection state id sec) id row interim payload fields recover
        · intro other retained present
          exact responses other retained (by simpa only [acknowledged_streams] using present)
        · simpa only [acknowledged_streams] using found
        · exact declaration
        · exact live
        · exact message
        · simpa only [acknowledged_snapshot] using method
        · rw [acknowledged_snapshot]
          exact rejection
        · rintro ⟨maximum, advertised, large⟩
          have bounded := (FieldDecode.engine_decode_bounded advertised decoded).2
          omega

theorem run_decoded_headers_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (id : Nat) (row : Stream)
    (found : state.streams id = some row) (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (sec : Section) (limits : Qpack.Limits) (body payload : Bytes)
    (excess recover interim : Bool) (parsed : Qpack.Interface.readReps limits body = .ok sec.lines) :
    DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim
      (decodeFrameSection c state id row (.headers sec) sec excess recover) := by
  apply decoded_headers_protocol_refines configuration state id row sec limits body payload excess recover interim
    parsed (run_checked_receiving execution) found (run_received_declaration execution id row found) live message
  · intro push pushed
    exact (run_push_method configuration execution
      (run_receiving_push_client execution found pushed live) found pushed interim).symm
  · exact run_receiving_rejection_clear configuration execution found live message interim

#print axioms acknowledged_snapshot
#print axioms acknowledged_headers_verdict
#print axioms decoded_headers_protocol_refines
#print axioms run_decoded_headers_protocol_refines

end Http3Engine.Refinement
