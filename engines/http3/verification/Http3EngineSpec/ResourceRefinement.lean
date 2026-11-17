import Http3EngineSpec.MessageReceiving

/-! Receiver resource refusal is conditional on the configured bound and
actual field size. RFC 9114 sections 4.2.2 and 10.5.1 explicitly permit
oversized field sections to be treated as malformed. -/

namespace Http3Engine.Refinement

theorem protocol_field_size (fields : List FieldLine) :
    Http3Spec.fieldListSize (protocolFields fields) = fieldSize fields := by
  have accumulated (lines : List FieldLine) (start : Nat) :
      (protocolFields lines).foldl (fun acc f => acc + f.1.length + f.2.length + 32) start =
        start + fieldSize lines := by
    induction lines generalizing start with
    | nil => simp [protocolFields, fieldSize]
    | cons field rest ih =>
      simpa only [protocolFields, List.map_cons, List.foldl_cons, fieldSize,
        List.sum_cons, Nat.add_assoc] using ih (start + field.name.length + field.value.length + 32)
  simpa only [Http3Spec.fieldListSize, Nat.zero_add] using accumulated fields 0

theorem oversized_fields_protocol (connection : Http3Spec.ConnState)
    (kind : Http3Spec.MsgKind) (message : Http3Spec.MsgState) (reject : Bool)
    (stream : Http3Spec.MsgState → Http3Spec.StreamState) (raw : Http3Spec.RawFrame)
    (fields : List FieldLine) (maximum : Nat)
    (limit : connection.receiveFieldLimit = some maximum)
    (type : raw.type = Http3Spec.FrameType.headers ∨ raw.type = Http3Spec.FrameType.pushPromise)
    (large : maximum < fieldSize fields) :
    Http3Spec.msgErr ∈
      (Http3Spec.messageFrame connection kind message reject stream raw (protocolFields fields)).may := by
  unfold Http3Spec.messageFrame
  rcases type with type | type
  all_goals
    repeat' split
    all_goals simp_all [Http3Spec.errIf, protocol_field_size, List.mem_append]

#print axioms protocol_field_size
#print axioms oversized_fields_protocol

end Http3Engine.Refinement
