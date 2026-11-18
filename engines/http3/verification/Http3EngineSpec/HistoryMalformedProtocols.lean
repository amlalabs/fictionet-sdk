import Http3EngineSpec.HistoryContext
import Http3EngineSpec.MalformedProtocolRefinement

namespace Http3Engine.Refinement

noncomputable def codecFrameVerdictAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) (row : Stream)
    (raw : Http3Spec.RawFrame) : Http3Spec.Verdict :=
  if row.kind = .control then
    Http3Spec.step (settingsMeaning c state) (.control row.settingsSeen) (.frame raw [])
  else Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
    (receivingStream c id row (receivingMeaning row false)) (.frame raw [])

theorem run_malformed_frame_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    {id : Nat} {row : Stream} (found : state.streams id = some row) (live : row.receivingOpen = true)
    (kind : row.kind = .control ∨ row.kind = .request ∨ ∃ push, row.kind = .push push) :
    Http3Spec.Allowed (codecFrameVerdictAt c state history id row malformedFrame) (.connError .frameError) := by
  have old := run_malformed_frame_allowed configuration execution found live kind
  rcases kind with control | message
  · simpa only [codecFrameVerdictAt, codecFrameVerdict, control, ite_true] using old
  · have notControl : row.kind ≠ .control := by
      rcases message with request | ⟨push, pushed⟩ <;> simp [*]
    simp only [codecFrameVerdict, codecFrameVerdictAt, notControl, ite_false] at old ⊢
    exact ReceivingHistory.message_allowed historyValid
      (run_message_certificates configuration execution found live message)
      false (.frame malformedFrame []) (by trivial)
      (by intro push block; simp [malformed_frame_payload])
      _ (Or.inr (Or.inl ⟨_, rfl⟩)) old
inductive MalformedProtocolAt (c : Config) (state : Connection) (history : List Http3Spec.PushReception) (id : Nat) : Fault → Connection → Prop where
  | frame (row : Stream) (found : state.streams id = some row)
      (wire : Http3Spec.splitFrame [4, 1, 0] = some (malformedFrame, []))
      (allowed : Http3Spec.Allowed (codecFrameVerdictAt c state history id row malformedFrame) (.connError .frameError)) :
      MalformedProtocolAt c state history id ⟨.frame, .connection⟩ (connectionError state .frame)
  | encoder (row : Stream) (found : state.streams id = some row) (kind : row.kind = .encoder)
      (required : Qpack.processEncoderStream (Qpack.Satisfiable.wide 0) (settingsValues c.localSettings).table
        (tableView state.qpack.decoding) overlongInstruction = .error Qpack.encoderStreamError) :
      MalformedProtocolAt c state history id ⟨.encoderStream, .connection⟩ (connectionError state .encoderStream)
  | decoder (row : Stream) (found : state.streams id = some row) (kind : row.kind = .decoder)
      (required : Qpack.processDecoderStream (Qpack.Satisfiable.wide 0)
        (encoderView state.peerSettings state.qpack) overlongInstruction = .error Qpack.decoderStreamError) :
      MalformedProtocolAt c state history id ⟨.decoderStream, .connection⟩ (connectionError state .decoderStream)
  | sectionConnection (scope : Scope)
      (allowed : Qpack.SectionOutcomeAllowed (Qpack.Satisfiable.wide 0) ⟨false⟩
        (sectionContext c state) id [] (.error Qpack.dfConnection)) :
      MalformedProtocolAt c state history id ⟨.decompression, scope⟩ (connectionError state .decompression)
  | sectionStream
      (allowed : Qpack.SectionOutcomeAllowed (Qpack.Satisfiable.wide 0) ⟨false⟩
        (sectionContext c state) id [] (.error ⟨.decompressionFailed, .stream⟩)) :
      MalformedProtocolAt c state history id ⟨.decompression, .stream⟩ (cancelStream c state id .decompression)

theorem run_malformed_protocol_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    (id : Nat) (fault : Fault) (escalate : Bool)
    (valid : CodecFault state id fault) (source : ReceivingSource state id) :
    MalformedProtocolAt c state history id fault (faultResult c state id fault escalate) := by
  obtain ⟨row, found, classified⟩ := valid
  obtain ⟨actual, same, live⟩ := source
  rw [found] at same
  cases same
  rcases classified with ⟨error, scope, kind⟩ | ⟨error, scope, kind⟩ |
    ⟨error, scope, kind⟩ | ⟨error, kind⟩
  · cases fault; simp only at error scope; subst_vars
    exact .frame row found malformed_frame_octets (run_malformed_frame_with_history configuration execution historyValid found live kind)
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
        | apply MalformedProtocolAt.sectionConnection
        | apply MalformedProtocolAt.sectionStream
      all_goals exact Or.inl ⟨Qpack.dfEither, rfl, by simp [Qpack.QpackError.allows, Qpack.dfEither, Qpack.dfConnection]⟩

#print axioms run_malformed_frame_with_history
#print axioms run_malformed_protocol_with_history

end Http3Engine.Refinement
