import Http3EngineSpec.ControlDispatchRefinement
import Http3EngineSpec.MessagePlacementRefinement
import Http3EngineSpec.ProtocolStepLifting

namespace Http3Engine.Refinement

theorem control_full_ok (connection : Http3Spec.ConnState) (seen : Bool) (raw : Http3Spec.RawFrame)
    (allowed : Http3Spec.Allowed (Http3Spec.controlFrame connection seen raw) .ok) :
    Http3Spec.Allowed (Http3Spec.step connection (.control seen) (.frame raw [])) .ok := by
  rw [Http3Spec.step_checked_stream _ _ (.frame raw []) trivial]
  apply Http3Spec.checked_stream_ok connection (.control seen) (.frame raw []) allowed
  intro push message next
  change (Http3Spec.controlFrame connection seen raw).next.2 = .push push message at next
  simp only [Http3Spec.controlFrame] at next
  cases next

theorem control_full_error (connection : Http3Spec.ConnState) (seen : Bool)
    (raw : Http3Spec.RawFrame) (code : Http3Spec.H3Error)
    (allowed : Http3Spec.Allowed (Http3Spec.controlFrame connection seen raw) (.connError code)) :
    Http3Spec.Allowed (Http3Spec.step connection (.control seen) (.frame raw [])) (.connError code) := by
  rw [Http3Spec.step_checked_stream _ _ (.frame raw []) trivial]
  exact Http3Spec.checked_stream_connection _ _ _ _ allowed

def ControlProtocolRefines (c : Config) (state next : Connection) (row : Stream)
    (raw : Http3Spec.RawFrame) : Prop :=
  (Http3Spec.Allowed (Http3Spec.step (settingsMeaning c state) (.control row.settingsSeen) (.frame raw [])) .ok ∧
    next.closed = state.closed) ∨
  (∃ error code,
    Http3Spec.Allowed (Http3Spec.step (settingsMeaning c state) (.control row.settingsSeen) (.frame raw [])) (.connError code) ∧
    error.code = code.code ∧ next = connectionError state error) ∨
  (∃ settings, (Http3Spec.checkPayload raw).frame = some (.settings settings) ∧
    ¬ Qpack.zeroRttSettingOk state.peerSettings.table (Http3Spec.lookupSetting settings 1) ∧
    Error.decoderStream.code = Qpack.zeroRttSettingError.code.value ∧
    next = connectionError state .decoderStream) ∨
  (Http3Spec.ResourceLimitClose
      (Http3Spec.step (settingsMeaning c state) (.control row.settingsSeen) (.frame raw [])) .excessiveLoad ∧
    next = connectionError state .excessiveLoad)

theorem control_protocol_refines {c : Config} {state next : Connection} {row : Stream}
    {raw : Http3Spec.RawFrame} (joined : ControlDispatchRefines c state next row raw) :
    ControlProtocolRefines c state next row raw := by
  rcases joined with (⟨allowed, closed⟩ | ⟨error, code, allowed, same, effect⟩ |
    ⟨⟨allowed, _⟩, effect⟩) | qpack
  · exact Or.inl ⟨control_full_ok _ _ _ allowed, closed⟩
  · exact Or.inr (Or.inl ⟨error, code, control_full_error _ _ _ _ allowed, same, effect⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨⟨control_full_ok _ _ _ allowed, rfl⟩, effect⟩))
  · exact Or.inr (Or.inr (Or.inl qpack))

theorem run_message_placement_allowed {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    {raw : Http3Spec.RawFrame} {error : Error}
    (joined : MessagePlacementRefines c state row raw error) (interim recover : Bool) :
    ∃ code, error = Error.ofHttpError code ∧
      Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] recover)) (.connError code) := by
  obtain ⟨code, same, required⟩ := joined
  have rejection := run_receiving_rejection_clear configuration execution found live message interim
  refine ⟨code, same, ?_⟩
  rw [run_stream_protocol_expansion configuration execution found live message interim (.decodedFrame raw [] recover) trivial]
  apply Http3Spec.checked_stream_connection
  apply Or.inl
  apply List.mem_append_left
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client =>
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep] using required [] interim recover .response
    | server =>
      have selected := required [] interim recover (fun value => .request id value row.peerAskedRejected)
      have clear : Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway id = false := by
        simpa [receivingStream, request, role] using rejection
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep, clear] using selected
  · have clear : (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
        Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability) = false := by
      simpa only [receivingStream, pushed] using rejection
    simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
      pushed, Http3Spec.streamStep, clear] using required [] interim recover (.push push)

theorem data_payload_identity {raw : Http3Spec.RawFrame} {bytes : Bytes}
    (parsed : (Http3Spec.checkPayload raw).frame = some (.data bytes)) :
    raw = ⟨Http3Spec.FrameType.data, bytes⟩ := by
  have type := payload_frame_type raw (.data bytes) parsed
  simp only [Http3Spec.Frame.type] at type
  have payload : raw.payload = bytes := by
    simpa [Http3Spec.checkPayload, ← type, Http3Spec.isReservedH2FrameType, Http3Spec.FrameType.data] using parsed
  cases raw
  simp_all

#print axioms control_protocol_refines
#print axioms run_message_placement_allowed
#print axioms data_payload_identity

end Http3Engine.Refinement
