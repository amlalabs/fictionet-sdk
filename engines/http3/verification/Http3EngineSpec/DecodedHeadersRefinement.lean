import Http3EngineSpec.SectionOutcomeRefinement
import Http3EngineSpec.ReceivingHeadersRefinement

namespace Http3Engine.Refinement

/-- A successfully decoded nonzero-RIC section owes one acknowledgment,
before HTTP message validation chooses delivery or cancellation. -/
def acknowledgedSection (state : Connection) (id : Nat) (sec : Section) : Connection :=
  if sec.required = 0 then state else
    { state with qpack := { state.qpack with feedback :=
        state.qpack.feedback ++ [(.sectionAck id, sec.required)] } }

def pendingAcknowledgments (state : Connection) : List (Nat × Nat) :=
  state.qpack.feedback.filterMap fun item => match item.1 with
    | .sectionAck id => some (id, item.2)
    | _ => none

theorem section_acknowledgments_protocol (c : Config) (state : Connection) (id : Nat)
    (sec : Section) (fields : List FieldLine) :
    pendingAcknowledgments (acknowledgedSection state id sec) =
      (({ sectionContext c state with toAck := pendingAcknowledgments state }).afterSection id
        (.decoded sec.required fields)).toAck := by
  by_cases zero : sec.required = 0 <;>
    simp [acknowledgedSection, pendingAcknowledgments, Qpack.DecoderState.afterSection,
      zero, List.filterMap_append]

inductive DecodedHeadersRefine (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (sec : Section) (body : Bytes) (excess recover interim : Bool)
    (size : Nat) : Connection → Prop where
  | decompression
      (error : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.error Qpack.dfConnection)) :
      DecodedHeadersRefine limits c state id row sec body excess recover interim size
        (connectionError state .decompression)
  | oversized
      (certificate : BodyRefines limits state.qpack.decoding sec body
        (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id) .oversized) :
      DecodedHeadersRefine limits c state id row sec body excess recover interim size
        (oversizedHeaders c state id row)
  | message (fields : List FieldLine) (references : List Nat)
      (decoded : Qpack.decodeLines limits (tableView state.qpack.decoding) sec.required sec.base
        body (Qpack.isRequestStream id) = .ok (fields, requiredCount references))
      (allowed : Qpack.BodyOutcomeAllowed limits ⟨excess⟩ (tableView state.qpack.decoding)
        sec.required sec.base body (Qpack.isRequestStream id) (.decoded sec.required fields))
      (meaning : HeadersRefine c (acknowledgedSection state id sec) id row interim
        (if recover then repairFields (normalize fields) else normalize fields) size next) :
      DecodedHeadersRefine limits c state id row sec body excess recover interim size next

/-- The complete HEADERS dispatch uses the actual parsed representation
body. Its error branches carry protocol faults or a concrete excessive
prefix; success carries the exact protocol fields and shared message step. -/
theorem decoded_headers_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id : Nat) (row : Stream) (sec : Section)
    (limits : Qpack.Limits) (body : Bytes) (excess recover interim : Bool) (size : Nat)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
    (declaration : ReceivedDeclaration row) :
    DecodedHeadersRefine limits c state id row sec body excess recover interim size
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
    exact DecodedHeadersRefine.decompression correct
  | oversized =>
    rw [decoded] at correct
    exact DecodedHeadersRefine.oversized correct
  | complete fields references =>
    rw [decoded] at correct
    by_cases reject : excess = true ∧ requiredCount references < sec.required
    · simp only [reject]
      apply DecodedHeadersRefine.decompression
      simpa only [reject, and_self, ite_true] using correct.2
    · simp only [reject, ite_false]
      apply DecodedHeadersRefine.message fields references correct.1
      · simpa only [BodyRefines, reject, ite_false] using correct.2
      · apply messageHeaders_refines c (acknowledgedSection state id sec) id row fields recover interim size declaration
        rintro ⟨maximum, advertised, large⟩
        have bounded := (FieldDecode.engine_decode_bounded advertised decoded).2
        omega

theorem run_decoded_headers_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state) (id : Nat) (row : Stream)
    (found : state.streams id = some row) (sec : Section) (limits : Qpack.Limits) (body : Bytes)
    (excess recover interim : Bool) (size : Nat)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines) :
    DecodedHeadersRefine limits c state id row sec body excess recover interim size
      (decodeFrameSection c state id row (.headers sec) sec excess recover) :=
  decoded_headers_refines configuration state id row sec limits body excess recover interim size
    parsed (run_received_declaration execution id row found)

#print axioms decoded_headers_refines
#print axioms run_decoded_headers_refines
#print axioms section_acknowledgments_protocol

end Http3Engine.Refinement
