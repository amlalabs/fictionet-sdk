import Http3EngineSpec.MalformedAdmission
import Http3EngineSpec.MalformedRefinement
import Http3EngineSpec.PendingProtocolContext
import Http3EngineSpec.FrameProtocolRules

namespace Http3Engine.Refinement

def malformedFrame : Http3Spec.RawFrame := ⟨Http3Spec.FrameType.settings, [0]⟩

theorem malformed_frame_payload :
    Http3Spec.checkPayload malformedFrame = { frame := none, must := [.conn .frameError] } := by decide +kernel

theorem malformed_frame_octets :
    Http3Spec.splitFrame [4, 1, 0] = some (malformedFrame, []) := by decide +kernel

noncomputable def codecFrameVerdict (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (raw : Http3Spec.RawFrame) : Http3Spec.Verdict :=
  if row.kind = .control then
    Http3Spec.step (settingsMeaning c state) (.control row.settingsSeen) (.frame raw [])
  else Http3Spec.step (promiseSnapshot c state)
    (receivingStream c id row (receivingMeaning row false)) (.frame raw [])

theorem malformed_message_required (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (rejected : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState) :
    Http3Spec.Err.conn .frameError ∈
      (Http3Spec.messageFrame connection kind message rejected make malformedFrame []).must := by
  simp only [Http3Spec.messageFrame, malformed_frame_payload]
  simp only [List.mem_append, List.mem_cons, true_or]

theorem run_malformed_frame_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (live : row.receivingOpen = true)
    (kind : row.kind = .control ∨ row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.Allowed (codecFrameVerdict c state id row malformedFrame) (.connError .frameError) := by
  rcases kind with control | message
  · simp only [codecFrameVerdict, control, ite_true]
    apply control_full_error
    apply Or.inl
    apply List.mem_append_left
    simp only [Http3Spec.controlFrame, malformed_frame_payload]
    simp only [List.mem_append, List.mem_cons, true_or]
  · have notControl : row.kind ≠ .control := by
      rcases message with request | ⟨push, pushed⟩ <;> simp [*]
    simp only [codecFrameVerdict, notControl, ite_false]
    rw [run_stream_protocol_expansion configuration execution found live message false (.frame malformedFrame []) trivial]
    apply Http3Spec.checked_stream_connection
    apply Or.inl
    apply List.mem_append_left
    rcases message with request | ⟨push, pushed⟩
    · cases role : c.role <;> simp only [receivingStream, request, role, Http3Spec.streamStep]
      all_goals exact malformed_message_required _ _ _ _ _
    · simpa only [receivingStream, pushed, Http3Spec.streamStep] using
        malformed_message_required (promiseSnapshot c state) .push (receivingMeaning row false)
          (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
            Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability) (.push push)

theorem malformed_encoder_state (maximum : Nat) (table : Qpack.DynTable) :
    Qpack.processEncoderStream (Qpack.Satisfiable.wide 0) maximum table overlongInstruction =
      .error Qpack.encoderStreamError := by
  rw [Qpack.processEncoderStream, Qpack.processEncoderStream.go]
  simp only [show overlongInstruction.isEmpty = false by decide +kernel, Bool.false_eq_true,
    ite_false, malformed_encoder_octets]

theorem malformed_decoder_state (state : Qpack.EncoderState) :
    Qpack.processDecoderStream (Qpack.Satisfiable.wide 0) state overlongInstruction =
      .error Qpack.decoderStreamError := by
  rw [Qpack.processDecoderStream, Qpack.processDecoderStream.go]
  simp only [show overlongInstruction.isEmpty = false by decide +kernel, Bool.false_eq_true,
    ite_false, malformed_decoder_octets]

/-- Reader errors retain the full stateful protocol error and concrete
effect. Field syntax belongs to an admitted section cursor, so this relation
does not reclassify it as a fresh frame after a local CONNECT response. -/
inductive MalformedProtocolRefines (c : Config) (state : Connection) (id : Nat) : Fault → Connection → Prop where
  | frame (row : Stream) (found : state.streams id = some row)
      (wire : Http3Spec.splitFrame [4, 1, 0] = some (malformedFrame, []))
      (allowed : Http3Spec.Allowed (codecFrameVerdict c state id row malformedFrame) (.connError .frameError)) :
      MalformedProtocolRefines c state id ⟨.frame, .connection⟩ (connectionError state .frame)
  | encoder (row : Stream) (found : state.streams id = some row) (kind : row.kind = .encoder)
      (required : Qpack.processEncoderStream (Qpack.Satisfiable.wide 0) (settingsValues c.localSettings).table
        (tableView state.qpack.decoding) overlongInstruction = .error Qpack.encoderStreamError) :
      MalformedProtocolRefines c state id ⟨.encoderStream, .connection⟩ (connectionError state .encoderStream)
  | decoder (row : Stream) (found : state.streams id = some row) (kind : row.kind = .decoder)
      (required : Qpack.processDecoderStream (Qpack.Satisfiable.wide 0)
        (encoderView state.peerSettings state.qpack) overlongInstruction = .error Qpack.decoderStreamError) :
      MalformedProtocolRefines c state id ⟨.decoderStream, .connection⟩ (connectionError state .decoderStream)
  | sectionConnection (scope : Scope)
      (allowed : Qpack.SectionOutcomeAllowed (Qpack.Satisfiable.wide 0) ⟨false⟩
        (sectionContext c state) id [] (.error Qpack.dfConnection)) :
      MalformedProtocolRefines c state id ⟨.decompression, scope⟩ (connectionError state .decompression)
  | sectionStream
      (allowed : Qpack.SectionOutcomeAllowed (Qpack.Satisfiable.wide 0) ⟨false⟩
        (sectionContext c state) id [] (.error ⟨.decompressionFailed, .stream⟩)) :
      MalformedProtocolRefines c state id ⟨.decompression, .stream⟩ (cancelStream c state id .decompression)

theorem run_malformed_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (fault : Fault) (escalate : Bool)
    (valid : CodecFault state id fault) (source : ReceivingSource state id) :
    MalformedProtocolRefines c state id fault (faultResult c state id fault escalate) := by
  obtain ⟨row, found, classified⟩ := valid
  obtain ⟨actual, same, live⟩ := source
  rw [found] at same
  cases same
  rcases classified with ⟨error, scope, kind⟩ | ⟨error, scope, kind⟩ |
    ⟨error, scope, kind⟩ | ⟨error, kind⟩
  · cases fault; simp only at error scope; subst_vars
    exact .frame row found malformed_frame_octets (run_malformed_frame_allowed configuration execution found live kind)
  · cases fault; simp only at error scope; subst_vars
    exact .encoder row found kind (malformed_encoder_state _ _)
  · cases fault; simp only at error scope; subst_vars
    exact .decoder row found kind (malformed_decoder_state _)
  · cases fault with
    | mk code scope =>
      simp only at error
      subst code
      cases scope <;> cases escalate
      all_goals first
        | apply MalformedProtocolRefines.sectionConnection
        | apply MalformedProtocolRefines.sectionStream
      all_goals exact Or.inl ⟨Qpack.dfEither, rfl, by simp [Qpack.QpackError.allows, Qpack.dfEither, Qpack.dfConnection]⟩

#print axioms run_malformed_frame_allowed
#print axioms malformed_encoder_state
#print axioms malformed_decoder_state
#print axioms run_malformed_protocol_refines

end Http3Engine.Refinement
