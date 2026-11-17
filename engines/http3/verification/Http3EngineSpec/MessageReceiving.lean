import Http3EngineSpec

/-! Receive-side message framing joins to RFC 9114 sections 4.1 and 4.1.2.
The end-of-content check is shared by trailers and FIN; CONNECT request
DATA is exempt under RFC 9110 section 9.3.6. -/

namespace Http3Engine.Refinement

/-- HTTP meaning forgets only the QPACK never-index bit. -/
def protocolFields (fields : List FieldLine) : Http3Spec.FieldList :=
  fields.map fun field => (field.name, field.value)

theorem protocolFields_semantics (fields : List FieldLine) :
    Http3Spec.semanticsFields (protocolFields fields) = Http3Spec.Fields.projectFields fields := by
  simp [protocolFields, Http3Spec.semanticsFields, Http3Spec.Fields.projectFields,
    List.map_map, Function.comp_def, Http3Spec.semanticsField, Http3Spec.Fields.project]

/-- The engine retains the very Content-Length classification consumed
by the protocol, rather than parsing a separate first field value. -/
theorem content_length_protocol (fields : List FieldLine) :
    contentLength fields =
      match Http3Spec.contentLengthOf (protocolFields fields) with
      | .value amount | .repeated amount => some amount
      | .absent | .invalid => none := by
  unfold contentLength Http3Spec.contentLengthOf
  rw [protocolFields_semantics]
  cases HttpSemantics.contentLength .http3 (Http3Spec.Fields.projectFields fields) <;> rfl

/-- For an admitted content-bearing header, the protocol retains exactly
the engine's declaration and does not require a header-time length error. -/
theorem content_header_protocol {fields : List FieldLine} {response : Bool}
    (valid : Fields fields response false) :
    (Http3Spec.contentLengthRule (some true)
      (Http3Spec.contentLengthOf (protocolFields fields))).1.must = false ∧
    (Http3Spec.contentLengthRule (some true)
      (Http3Spec.contentLengthOf (protocolFields fields))).2.1 = contentLength fields := by
  have admitted := valid.2.2 rfl
  rcases admitted with absent | ⟨amount, value⟩
  · simp [Http3Spec.contentLengthOf, protocolFields_semantics, absent,
      Http3Spec.contentLengthRule, contentLength]
  · simp [Http3Spec.contentLengthOf, protocolFields_semantics, value,
      Http3Spec.contentLengthRule, contentLength]

/-- Request applicability follows the protocol's method semantics. The
method is the one retained from the accepted request fields. -/
theorem request_length_meaning (row : Stream) (method : Bytes)
    (request : row.receiving.status = none)
    (retained : values row.requestFields ":method" = [method]) :
    LengthApplies row row.receiving ↔ row.tunnel = false ∧
      Http3Spec.definedWithContent .request (some method) none = some true := by
  have connect : ascii "CONNECT" = Http3Spec.lit "CONNECT" := by decide +kernel
  simp [LengthApplies, request, retained, Http3Spec.definedWithContent, connect]

theorem response_fields_protocol {fields : List FieldLine} {status : Nat}
    (valid : ResponseFields fields status) :
    (Http3Spec.responseHeaderCheck (protocolFields fields)).must = false := by
  simp [Http3Spec.responseHeaderCheck, Http3Spec.responseHeaderCheckWith,
    HttpSemantics.sectionValid, protocolFields_semantics, valid.2.1]
  exact valid.1.1

theorem trailer_fields_protocol {fields : List FieldLine} {response : Bool}
    (valid : Fields fields response true) :
    (Http3Spec.trailersCheck (protocolFields fields)).must = false := by
  simp [Http3Spec.trailersCheck, Http3Spec.trailersCheckWith,
    HttpSemantics.sectionValid, protocolFields_semantics]
  exact valid.1

theorem request_fields_protocol {fields : List FieldLine} {requiresAuthority : Bytes → Prop}
    (valid : RequestFields fields requiresAuthority) :
    (Http3Spec.requestHeaderCheckWith (fun _ => false)
      (fun scheme => @decide (requiresAuthority scheme) (Classical.propDecidable _))
      (protocolFields fields)).must = false := by
  classical
  simp [Http3Spec.requestHeaderCheckWith, HttpSemantics.sectionValid,
    protocolFields_semantics, valid.2]
  exact valid.1.1

/-- CONNECT DATA is delivered without advancing HTTP content counters or
rechecking the message phase. -/
theorem tunnel_data (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (bytes : Bytes) (tunnel : row.tunnel = true) :
    messageData c state id row bytes = emit state [] [.data id bytes] := by
  simp [messageData, tunnel]

theorem tunnel_data_protocol (kind : Http3Spec.MsgKind) (message : Http3Spec.MsgState)
    (size : Nat) (tunnel : message.tunnel = true) :
    Http3Spec.msgFrame kind message Http3Spec.FrameType.data size [] = ([], [], message) := by
  simp [Http3Spec.msgFrame, tunnel]

/-- Project the fields used by the protocol's end-of-content decision.
This is the framing projection, not a complete stream-state relation. -/
noncomputable def receivedLengthState (row : Stream) : Http3Spec.MsgState := by
  classical
  exact { contentLength := if LengthApplies row row.receiving then row.receiving.length else none
          clStrict := true, dataLen := row.receiving.content }

theorem length_complete_protocol (row : Stream) :
    LengthComplete row row.receiving ↔
      Http3Spec.endOfMessage (receivedLengthState row) = ([], []) := by
  classical
  unfold LengthComplete receivedLengthState
  by_cases applies : LengthApplies row row.receiving
  · simp only [applies, ite_true, true_implies]
    cases length : row.receiving.length with
    | none => simp [Http3Spec.endOfMessage]
    | some amount =>
      simp only [Option.some.injEq, reduceCtorEq, false_or]
      by_cases equal : row.receiving.content = amount
      · simp [Http3Spec.endOfMessage, equal]
      · simp [Http3Spec.endOfMessage, equal, Ne.symm equal]
  · simp [applies, Http3Spec.endOfMessage]

theorem length_incomplete_protocol (row : Stream)
    (incomplete : ¬ LengthComplete row row.receiving) :
    Http3Spec.endOfMessage (receivedLengthState row) = ([Http3Spec.msgErr], []) := by
  classical
  by_cases applies : LengthApplies row row.receiving
  · cases length : row.receiving.length with
    | none => simp [LengthComplete, length] at incomplete
    | some amount =>
      have different : row.receiving.content ≠ amount := by
        intro equal
        apply incomplete
        simp [LengthComplete, length, equal]
      simp [receivedLengthState, applies, length, Http3Spec.endOfMessage, different]
  · simp [LengthComplete, applies] at incomplete

theorem connect_request_length_complete (row : Stream)
    (request : row.receiving.status = none)
    (connect : values row.requestFields ":method" = [ascii "CONNECT"]) :
    LengthComplete row row.receiving := by
  simp [LengthComplete, LengthApplies, request, connect]

/-- A detected short content body is rejected before delivering trailers,
even when their field grammar is valid. -/
theorem incomplete_trailers_rejected (c : Config) (state : Connection) (id : Nat)
    (row : Stream) (raw : List FieldLine) (repair : Bool)
    (within : ¬ ∃ maximum, (settingsValues c.localSettings).fields = some maximum ∧
      maximum < fieldSize raw)
    (notTunnel : row.tunnel = false) (body : row.receiving.phase = .body)
    (incomplete : ¬ LengthComplete row row.receiving) :
    messageHeaders c state id row raw repair = cancelStream c state id .message := by
  simp [messageHeaders, within, notTunnel, body, incomplete]

/-- The engine's trailer mismatch has the exact stream error required by
the protocol's HEADERS transition at the end of content. -/
theorem incomplete_trailers_protocol (row : Stream) (kind : Http3Spec.MsgKind)
    (fields : Http3Spec.FieldList) (size : Nat)
    (incomplete : ¬ LengthComplete row row.receiving) :
    Http3Spec.msgErr ∈
      (Http3Spec.msgFrame kind { receivedLengthState row with phase := .body }
        Http3Spec.FrameType.headers size fields).1 := by
  have mismatch := length_incomplete_protocol row incomplete
  simpa [Http3Spec.msgFrame, receivedLengthState, Http3Spec.FrameType.headers,
    Http3Spec.FrameType.data, Http3Spec.endOfMessage] using
    List.mem_append_right (Http3Spec.errIf (Http3Spec.trailersCheck fields).must Http3Spec.msgErr)
      (show Http3Spec.msgErr ∈ (Http3Spec.endOfMessage (receivedLengthState row)).1 by
        rw [mismatch]; simp)

#print axioms length_complete_protocol
#print axioms content_length_protocol
#print axioms content_header_protocol
#print axioms request_length_meaning
#print axioms request_fields_protocol
#print axioms response_fields_protocol
#print axioms trailer_fields_protocol
#print axioms tunnel_data
#print axioms tunnel_data_protocol
#print axioms connect_request_length_complete
#print axioms incomplete_trailers_rejected
#print axioms incomplete_trailers_protocol

end Http3Engine.Refinement
