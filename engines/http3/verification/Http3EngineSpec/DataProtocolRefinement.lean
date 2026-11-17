import Http3EngineSpec.ProtocolStepLifting

namespace Http3Engine.Refinement

open Classical

theorem data_rules_independent (kind : Http3Spec.MsgKind) (message : Http3Spec.MsgState)
    (size : Nat) (schemes : Bytes → Bool) :
    Http3Spec.msgFrame kind message Http3Spec.FrameType.data size [] schemes =
      Http3Spec.msgFrame .request message Http3Spec.FrameType.data size [] := by
  simp [Http3Spec.msgFrame]

theorem data_message_summary (connection : Http3Spec.ConnState) (kind : Http3Spec.MsgKind)
    (message : Http3Spec.MsgState) (rejected : Bool)
    (make : Http3Spec.MsgState → Http3Spec.StreamState) (bytes : Bytes) :
    let verdict := Http3Spec.messageFrame connection kind message rejected make
      ⟨Http3Spec.FrameType.data, bytes⟩ []
    let parsed := Http3Spec.msgFrame .request message Http3Spec.FrameType.data bytes.length []
    verdict.must = parsed.1 ∧ verdict.may = parsed.2.1 ∧ verdict.pushMust = [] ∧
      verdict.mustReject = rejected ∧ verdict.next = (connection, make parsed.2.2) := by
  cases kind <;> simp [Http3Spec.messageFrame, Http3Spec.checkPayload, Http3Spec.errIf,
    Http3Spec.isReservedH2FrameType, Http3Spec.msgFrame,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.settings,
    Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId,
    Http3Spec.FrameType.pushPromise]

theorem data_stream_summary (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (bytes : Bytes)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push) :
    let stream := receivingStream c id row (receivingMeaning row interim)
    let verdict := Http3Spec.streamStep (promiseSnapshot c state) stream
      (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])
    let parsed := Http3Spec.msgFrame .request (receivingMeaning row interim)
      Http3Spec.FrameType.data bytes.length []
    verdict.must = parsed.1 ∧ verdict.may = parsed.2.1 ∧ verdict.pushMust = [] ∧
      verdict.mustReject = (match stream with
        | .request sid _ _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway sid
        | .push push _ => Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
            Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability
        | _ => false) ∧
      verdict.next = (promiseSnapshot c state, receivingStream c id row parsed.2.2) := by
  rcases message with request | ⟨push, pushed⟩
  · cases role : c.role with
    | client =>
      simpa only [receivingStream, request, role, ite_false, reduceCtorEq, Http3Spec.streamStep]
        using data_message_summary (promiseSnapshot c state) .response
          (receivingMeaning row interim) false .response bytes
    | server =>
      simpa only [receivingStream, request, role, ite_true, Http3Spec.streamStep]
        using data_message_summary (promiseSnapshot c state) .request
          (receivingMeaning row interim) (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway id)
          (fun value => .request id value row.peerAskedRejected) bytes
  · simpa only [receivingStream, pushed, Http3Spec.streamStep] using
      data_message_summary (promiseSnapshot c state) .push (receivingMeaning row interim)
        (Http3Spec.goawayCovers (promiseSnapshot c state).sentGoaway push ||
          Http3Spec.pushUnusable (promiseSnapshot c state).promised push (promiseSnapshot c state).pushUsability)
        (.push push) bytes

theorem data_optional_no_required (message : Http3Spec.MsgState) (size : Nat)
    (error : Http3Spec.msgErr ∈
      (Http3Spec.msgFrame .request message Http3Spec.FrameType.data size []).2.1) :
    (Http3Spec.msgFrame .request message Http3Spec.FrameType.data size []).1 = [] := by
  cases tunnel : message.tunnel <;> cases phase : message.phase <;>
    simp_all [Http3Spec.msgFrame]
  rename_i interim
  cases interim <;> simp_all

theorem run_data_push_deferred {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id push : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (kind : row.kind = .push push) (interim : Bool) (bytes : Bytes)
    (allowed : (Http3Spec.msgFrame .request (receivingMeaning row interim)
      Http3Spec.FrameType.data bytes.length []).1 = []) :
    (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
      ⟨push, (Http3Spec.msgFrame .request (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length []).2.2, false⟩).1 = [] := by
  have checked := run_checked_receiving execution id row found
  have declaration := run_received_declaration execution id row found
  have notTunnel := checked_push_not_tunnel checked kind
  have body : row.receiving.phase = .body := by
    cases phase : row.receiving.phase <;> cases interim <;>
      simp_all [Http3Spec.msgFrame, receivingMeaning]
  let changed := { row with receiving := { row.receiving with content := row.receiving.content + bytes.length } }
  have nextMeaning :
      (Http3Spec.msgFrame .request (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length []).2.2 = receivingMeaning changed interim := by
    simp [Http3Spec.msgFrame, receivingMeaning, notTunnel, body, changed]
  rw [nextMeaning]
  apply checked_push_deferred changed interim _ push false
    (checked.data body _) declaration live kind
  · exact (run_push_method configuration execution
      (run_receiving_push_client execution found kind live) found kind interim).symm
  · simp

/-- The four concrete DATA effects retain the outcome accepted by the
complete HTTP/3 step, including GOAWAY, promise usability, and late checks. -/
inductive DataProtocolRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (interim : Bool) (bytes : Bytes) : Connection → Prop where
  | sequence (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) (.connError .frameUnexpected)) :
      DataProtocolRefines c state id row interim bytes (connectionError state .frameUnexpected)
  | length (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) (.streamError .messageError)) :
      DataProtocolRefines c state id row interim bytes (cancelStream c state id .message)
  | tunnel (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) .ok) :
      DataProtocolRefines c state id row interim bytes (emit state [] [.data id bytes])
  | content (allowed : Http3Spec.Allowed
      (Http3Spec.step (promiseSnapshot c state) (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) .ok)
      (nextMeaning : (Http3Spec.msgFrame .request (receivingMeaning row interim)
        Http3Spec.FrameType.data bytes.length []).2.2 =
          receivingMeaning { row with receiving :=
            { row.receiving with content := row.receiving.content + bytes.length } } interim) :
      DataProtocolRefines c state id row interim bytes
        (emit (putStream state id { row with receiving :=
          { row.receiving with content := row.receiving.content + bytes.length } }) [] [.data id bytes])

theorem run_data_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {row : Stream} (found : state.streams id = some row)
    (live : row.receivingOpen = true) (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (interim : Bool) (bytes : Bytes) :
    DataProtocolRefines c state id row interim bytes (messageData c state id row bytes) := by
  have expansion := run_stream_protocol_expansion configuration execution found live message interim
    (.frame ⟨Http3Spec.FrameType.data, bytes⟩ []) trivial
  obtain ⟨required, permitted, noPush, rejected, next⟩ :=
    data_stream_summary c state id row interim bytes message
  have rejection := run_receiving_rejection_clear configuration execution found live message interim
  have good (clean : (Http3Spec.msgFrame .request (receivingMeaning row interim)
      Http3Spec.FrameType.data bytes.length []).1 = []) :
      Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim))
        (.frame ⟨Http3Spec.FrameType.data, bytes⟩ [])) .ok := by
    rw [expansion]
    apply Http3Spec.checked_stream_ok
    · exact ⟨required.trans clean, noPush, rejected.trans rejection⟩
    · intro push nextMessage changed
      rw [next] at changed ⊢
      change (Http3Spec.deferredPushCheck (promiseSnapshot c state).promised
        ⟨push, nextMessage, false⟩).1 = []
      rcases message with request | ⟨actualPush, pushed⟩
      · cases role : c.role <;> simp [receivingStream, request, role] at changed
      · simp only [receivingStream, pushed, Http3Spec.StreamState.push.injEq] at changed
        obtain ⟨rfl, rfl⟩ := changed
        exact run_data_push_deferred configuration execution found live pushed interim bytes clean
  have selected := run_messageData_protocol execution found interim .request bytes
  generalize effect : messageData c state id row bytes = result at selected ⊢
  cases selected with
  | sequence error =>
    apply DataProtocolRefines.sequence
    rw [expansion]
    apply Http3Spec.checked_stream_connection
    apply Or.inl
    rw [required, permitted]
    exact List.mem_append_left _ error
  | length error =>
    apply DataProtocolRefines.length
    rw [expansion]
    apply Http3Spec.checked_stream_stream_error
    refine ⟨Or.inl ?_, ?_, noPush⟩
    · rw [required, permitted]
      exact List.mem_append_right _ error
    · rw [required, data_optional_no_required _ _ error]
      rfl
  | tunnel meaning =>
    apply DataProtocolRefines.tunnel
    exact good (congrArg Prod.fst meaning)
  | content clean changed => exact .content (good clean) changed

#print axioms data_message_summary
#print axioms data_stream_summary
#print axioms run_data_push_deferred
#print axioms run_data_protocol_refines

end Http3Engine.Refinement
