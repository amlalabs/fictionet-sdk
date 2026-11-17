import Http3EngineSpec.PromiseLiveRefinement
import Http3EngineSpec.PushCancellationRules
import Http3EngineSpec.FramePayload

namespace Http3Engine.Refinement

open Classical

/-- PUSH_PROMISE message meaning is independent of the width chosen for
its push-ID varint. Both sides use the same parsed push ID and QPACK block;
the original frame is retained on the left. -/
theorem actual_promise_verdict (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool)
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) }) :
    Http3Spec.decodedMessageFrame connection .response message false .response wire fields recover =
      promiseVerdict connection message push block fields recover := by
  have type := payload_frame_type wire (.pushPromise push block) (congrArg Http3Spec.PayloadCheck.frame parsed)
  have canonical : Http3Spec.checkPayload
      ⟨5, Http3Spec.Writing.integer push ++ block⟩ = { frame := some (.pushPromise push block) } :=
    promise_wire_parse push block bounded
  simp only [Http3Spec.Frame.type] at type
  simp only [promiseVerdict, Http3Spec.decodedMessageFrame]
  simp [parsed, canonical, promiseWire, ← type, Http3Spec.msgFrame, Http3Spec.FrameType.pushPromise,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId]

theorem promise_no_push_errors (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool) (bounded : VarInt push)
    (history : connection.receivedPushes = []) :
    (promiseVerdict connection message push block fields recover).pushMust = [] ∧
      (promiseVerdict connection message push block fields recover).mustReject = false := by
  simp [promiseVerdict, Http3Spec.decodedMessageFrame, promise_wire_parse push block bounded, history]

theorem promise_no_required_connection (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool) (bounded : VarInt push)
    (granted : Http3Spec.beyondMaxPushId connection.maxPushId push = false)
    (notTunnel : message.tunnel = false) :
    (promiseVerdict connection message push block fields recover).must.any Http3Spec.Err.isConn = false := by
  rw [(promise_protocol_errors connection message push block fields recover bounded notTunnel).1]
  simp only [granted, Http3Spec.errIf, Bool.false_eq_true, ite_false, List.nil_append]
  split
  · rfl
  · exact header_section_no_connection _ _ _ _

theorem promise_recorded_member (connection : Http3Spec.ConnState) (push : Nat)
    (fields : List FieldLine) (recover : Bool) :
    ∃ promised, (push, promised) ∈ (promiseRecorded connection push fields recover).promised := by
  cases previous : connection.promised.find? (fun item => item.1 == push) with
  | none =>
    exact ⟨protocolFields fields, by simp [promiseRecorded, previous]⟩
  | some pair =>
    have id : pair.1 = push := by simpa using List.find?_some previous
    refine ⟨pair.2, ?_⟩
    simp only [promiseRecorded, previous]
    simpa only [← id] using List.mem_of_find?_eq_some previous

theorem promise_recorded_cancel (connection : Http3Spec.ConnState) (push : Nat)
    (fields : List FieldLine) (recover : Bool) (client : connection.role = .client)
    (bounded : VarInt push) (granted : Http3Spec.beyondMaxPushId connection.maxPushId push = false) :
    Http3Spec.ClientMayCancelPush (promiseRecorded connection push fields recover) push := by
  have role : (promiseRecorded connection push fields recover).role = connection.role := by
    unfold promiseRecorded
    split <;> rfl
  have maximum : (promiseRecorded connection push fields recover).maxPushId = connection.maxPushId := by
    unfold promiseRecorded
    split <;> rfl
  exact ⟨role.trans client, bounded, maximum ▸ granted, promise_recorded_member connection push fields recover⟩

theorem promise_full_allowed (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool)
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false) (outcome : Http3Spec.Outcome)
    (simple : outcome = .ok ∨ (∃ code, outcome = .connError code) ∨ ∃ code, outcome = .streamError code)
    (allowed : Http3Spec.Allowed (promiseVerdict connection message push block fields recover) outcome) :
    Http3Spec.Allowed (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)) outcome := by
  have localAllowed : Http3Spec.Allowed
      (Http3Spec.streamStep connection (.response message) (.decodedFrame wire fields recover)) outcome := by
    simpa only [Http3Spec.streamStep, actual_promise_verdict connection message wire push block fields recover bounded parsed]
      using allowed
  rw [Http3Spec.step_checked_stream _ _ (.decodedFrame wire fields recover) trivial]
  change Http3Spec.Allowed (Http3Spec.checkedStreamStep connection (.response message)
    (.decodedFrame wire fields recover)) outcome
  rcases simple with rfl | ⟨code, rfl⟩ | ⟨code, rfl⟩
  · apply Http3Spec.checked_stream_ok _ _ _ localAllowed
    intro pid received next
    simp only [Http3Spec.streamStep,
      actual_promise_verdict connection message wire push block fields recover bounded parsed,
      (promise_protocol_errors connection message push block fields recover bounded notTunnel).2.2] at next
    cases next
  · exact Http3Spec.checked_stream_connection _ _ _ _ localAllowed
  · exact Http3Spec.checked_stream_stream_error _ _ _ _ localAllowed

theorem promise_full_next (connection : Http3Spec.ConnState) (message : Http3Spec.MsgState)
    (wire : Http3Spec.RawFrame) (push : Nat) (block : Bytes) (fields : List FieldLine) (recover : Bool)
    (bounded : VarInt push)
    (parsed : Http3Spec.checkPayload wire = { frame := some (.pushPromise push block) })
    (notTunnel : message.tunnel = false) :
    (Http3Spec.step connection (.response message) (.decodedFrame wire fields recover)).next =
      (promiseVerdict connection message push block fields recover).next := by
  rw [Http3Spec.step_checked_stream _ _ (.decodedFrame wire fields recover) trivial]
  simp only [Http3Spec.refreshStream, Http3Spec.checkedStreamStep, Http3Spec.streamStep,
    actual_promise_verdict connection message wire push block fields recover bounded parsed,
    Http3Spec.checkPushResult,
    (promise_protocol_errors connection message push block fields recover bounded notTunnel).2.2]

#print axioms actual_promise_verdict
#print axioms promise_no_required_connection
#print axioms promise_recorded_cancel
#print axioms promise_full_allowed
#print axioms promise_full_next

end Http3Engine.Refinement
