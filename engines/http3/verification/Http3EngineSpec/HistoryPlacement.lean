import Http3EngineSpec.HistoryContext

namespace Http3Engine.Refinement

theorem decoded_frame_history_must (connection : Http3Spec.ConnState)
    (history : List Http3Spec.PushReception) (kind : Http3Spec.MsgKind) (message : Http3Spec.MsgState)
    (rejected : Bool) (make : Http3Spec.MsgState → Http3Spec.StreamState)
    (raw : Http3Spec.RawFrame) (fields : List FieldLine) (recover : Bool) :
    (Http3Spec.decodedMessageFrame { connection with receivedPushes := history }
      kind message rejected make raw fields recover).must =
      (Http3Spec.decodedMessageFrame connection kind message rejected make raw fields recover).must := by
  cases parsed : (Http3Spec.checkPayload raw).frame with
  | none => cases kind <;> simp only [Http3Spec.decodedMessageFrame, parsed]
  | some frame =>
    cases frame <;> cases kind <;> simp only [Http3Spec.decodedMessageFrame, parsed]
    split_ifs <;> rfl

theorem MessageCertificates.placement_with_history {c : Config} {state : Connection} {id : Nat} {row : Stream}
    (facts : MessageCertificates c state id row) (history : List Http3Spec.PushReception) {raw : Http3Spec.RawFrame} {error : Error}
    (joined : MessagePlacementRefines c state row raw error) (interim recover : Bool) :
    ∃ code, error = Error.ofHttpError code ∧
      Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] recover)) (.connError code) := by
  obtain ⟨code, same, required⟩ := joined
  have rejection := facts.rejection interim
  refine ⟨code, same, ?_⟩
  rw [Http3Spec.step_checked_stream _ _ (.decodedFrame raw [] recover) trivial, Http3Spec.refresh_stream_history_independent, facts.refreshed interim]
  apply Http3Spec.checked_stream_connection
  apply Or.inl
  apply List.mem_append_left
  rcases facts.message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client =>
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep, decoded_frame_history_must] using required [] interim recover .response
    | server =>
      have selected := required [] interim recover (fun value => .request id value row.peerAskedRejected)
      have clear : Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway id = false := by
        simpa [receivingRejection, receivingStream, request, role] using rejection
      simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
        request, role, Http3Spec.streamStep, clear, decoded_frame_history_must] using selected
  · have clear : (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
        Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability) = false := by
      simpa only [receivingRejection, receivingStream, pushed] using rejection
    simpa [receivingStream, receivingMessageKind, ReceivingResponse, responseMessageKind,
      pushed, Http3Spec.streamStep, clear, decoded_frame_history_must] using required [] interim recover (.push push)

theorem unknown_not_promise (kind : Nat) (bytes : Bytes) (unknown : UnknownFrame kind) :
    Http3Spec.NotPromiseInput (.decodedFrame ⟨kind, bytes⟩ [] false) := by
  intro push block parsed
  have type := payload_frame_type ⟨kind, bytes⟩ (.pushPromise push block) parsed
  have unassigned := unknown.2.1
  simp only [Http3Spec.Frame.type] at type
  rw [← type] at unassigned
  contradiction

#print axioms MessageCertificates.placement_with_history
#print axioms decoded_frame_history_must
#print axioms unknown_not_promise

end Http3Engine.Refinement
