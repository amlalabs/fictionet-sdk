import Http3EngineSpec.PushPreparation

namespace Http3Engine.Refinement

/-- Actual decoded HEADERS use the chosen shared field preparation for
message meaning while retaining the raw decoded size for resource refusal. -/
theorem decoded_headers_view (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (reject : Bool)
    (make : Http3Spec.MsgState → Http3Spec.StreamState) (payload : Bytes)
    (raw : List FieldLine) (recover : Bool) :
    let prepared := if recover then repairFields (normalize raw) else normalize raw
    let meaning := Http3Spec.msgFrame kind message Http3Spec.FrameType.headers payload.length
      (protocolFields prepared) connection.schemes.mandatoryAuthority
    let decision := Http3Spec.decodedMessageFrame connection kind message reject make
      ⟨Http3Spec.FrameType.headers, payload⟩ raw recover
    decision.must = meaning.1 ∧
    decision.may = meaning.2.1 ++ Http3Spec.errIf
      (match connection.receiveFieldLimit with
       | none => false
       | some maximum => maximum < Http3Spec.fieldListSize (protocolFields raw)) Http3Spec.msgErr ∧
    decision.next = (connection, make meaning.2.2) := by
  have pairs (fields : List FieldLine) : Http3Spec.Fields.pairs fields = protocolFields fields := rfl
  cases kind <;>
    simp [Http3Spec.decodedMessageFrame, Http3Spec.checkPayload,
      Http3Spec.FrameType.headers, Http3Spec.FrameType.data, Http3Spec.FrameType.cancelPush,
      Http3Spec.FrameType.settings, Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId,
      Http3Spec.FrameType.pushPromise, Http3Spec.isReservedH2FrameType,
      Http3Spec.errIf, ← prepare_fields_shared, pairs]
  all_goals repeat' split
  all_goals simp_all
  all_goals omega

#print axioms decoded_headers_view

end Http3Engine.Refinement
