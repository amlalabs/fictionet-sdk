import Http3EngineSpec.MessageErrorRefinement
import Http3EngineSpec.HeadersArrivalProtocolRefinement

namespace Http3Engine.Refinement

open Classical

theorem oversized_headers_error_origin (c : Config) (state : Connection) (id target : Nat)
    (row : Stream) (error : Error)
    (detected : DetectedStreamError state (oversizedHeaders c state id row) target error) :
    target = id ∧ (error = .message ∨ error = .noError) := by
  unfold oversizedHeaders at detected
  split at detected
  · rw [detected_stream_append (fresh :=
        [.frame id (.headers (literalSection (statusFields 431))), .finish id] ++
          if row.receivingOpen then [.stop id .noError] else [])
      (by simp only [emit, abandon_lower, putStream])] at detected
    have codes : target = id ∧ error = .noError := by
      cases row.receivingOpen <;> simp_all
    exact ⟨codes.1, Or.inr codes.2⟩
  · have codes := cancel_stream_error_exact c state id target .message error false (by decide) detected
    exact ⟨codes.1, Or.inl codes.2⟩

theorem acknowledged_lower (state : Connection) (id : Nat) (sec : Section) :
    (acknowledgedSection state id sec).lower = state.lower := by
  unfold acknowledgedSection
  split <;> rfl

/-- A field-section abort is justified either by its actual decoded HTTP
verdict or by the decoder's size refusal. The ACK does not create an error. -/
inductive DecodedHeadersAbort (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (sec : Section) (body payload : Bytes)
    (excess recover interim : Bool) (error : Error) : Prop where
  | message (fields : List FieldLine) (references : List Nat)
      (decoded : Qpack.decodeLines limits (tableView state.qpack.decoding) sec.required sec.base
        body (Qpack.isRequestStream id) = .ok (fields, requiredCount references))
      (allowed : Http3Spec.Allowed (headersVerdict c state id row interim payload fields recover)
        (.streamError .messageError)) (code : error = .message) :
      DecodedHeadersAbort limits c state id row sec body payload excess recover interim error
  | size
      (certificate : BodyRefines limits state.qpack.decoding sec body
        (settingsValues c.localSettings).fields excess (Qpack.isRequestStream id) .oversized)
      (code : error = .message ∨ error = .noError) :
      DecodedHeadersAbort limits c state id row sec body payload excess recover interim error

theorem DecodedHeadersProtocolRefines.detected {limits : Qpack.Limits} {c : Config}
    {state next : Connection} {id target : Nat} {row : Stream} {sec : Section} {body payload : Bytes}
    {excess recover interim : Bool} {error : Error}
    (joined : DecodedHeadersProtocolRefines limits c state id row sec body payload excess recover interim next)
    (detected : DetectedStreamError state next target error) :
    target = id ∧ DecodedHeadersAbort limits c state id row sec body payload excess recover interim error := by
  cases joined with
  | decompression => exact False.elim (detected_connection_error _ _ _ _ detected)
  | oversized certificate =>
    have codes := oversized_headers_error_origin c state id target row error detected
    exact ⟨codes.1, .size certificate codes.2⟩
  | message fields references decoded _ _ meaning =>
    have input := (detected_stream_base (acknowledged_lower state id sec)).mpr detected
    obtain ⟨same, code, allowed⟩ := meaning.detected input
    rw [acknowledged_headers_verdict] at allowed
    exact ⟨same, .message fields references decoded allowed code⟩

/-- These are the protocol reasons for stream aborts produced while
accepting a HEADERS frame, retaining both the original payload and parser. -/
inductive HeadersArrivalAbort (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (sec : Section)
    (excess recover interim : Bool) (error : Error) : Prop where
  | prefixSize (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (permission : Http3Spec.msgErr ∈
        Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits rest)
      (code : error = .message ∨ error = .noError) :
      HeadersArrivalAbort limits c state id row raw sec excess recover interim error
  | decoded (bytes rest : Bytes) (pfx : Qpack.Interface.Prefix)
      (payload : FieldPayload raw (.headers sec) bytes)
      (read : Qpack.Interface.readPrefix limits bytes = .ok (pfx, rest))
      (fault : DecodedHeadersAbort limits c state id row sec rest raw.payload excess recover interim error) :
      HeadersArrivalAbort limits c state id row raw sec excess recover interim error

theorem HeadersArrivalProtocolRefines.detected {limits : Qpack.Limits} {c : Config}
    {state next : Connection} {id target : Nat} {row : Stream} {raw : Http3Spec.RawFrame} {sec : Section}
    {excess recover interim : Bool} {error : Error}
    (joined : HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim next)
    (detected : DetectedStreamError state next target error) :
    target = id ∧ HeadersArrivalAbort limits c state id row raw sec excess recover interim error := by
  cases joined with
  | placement | «prefix» => exact False.elim (detected_connection_error _ _ _ _ detected)
  | oversized bytes rest pfx payload read permission =>
    have codes := oversized_headers_error_origin c state id target row error detected
    exact ⟨codes.1, .prefixSize bytes rest pfx payload read permission codes.2⟩
  | waiting =>
    split at detected
    · have normalized := (detected_stream_base (alternate := putStream state id
        { row with pending := [.frame (.headers sec)] }) rfl).mpr detected
      exact False.elim (detected_connection_error _ _ _ _ normalized)
    · exact False.elim (detected_stream_same_lower rfl detected)
  | interpreted bytes rest pfx payload read _ message =>
    obtain ⟨same, fault⟩ := message.detected detected
    exact ⟨same, .decoded bytes rest pfx payload read fault⟩

#print axioms oversized_headers_error_origin
#print axioms DecodedHeadersProtocolRefines.detected
#print axioms HeadersArrivalProtocolRefines.detected

end Http3Engine.Refinement
