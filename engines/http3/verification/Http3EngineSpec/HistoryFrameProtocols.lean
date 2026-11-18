import Http3EngineSpec.HistoryArrivalProtocols
import Http3EngineSpec.HistoryPlacement
import Http3EngineSpec.FrameProtocolRefinement

namespace Http3Engine.Refinement

open Classical

inductive FrameProtocolAt (limits : Qpack.Limits) (c : Config) (state : Connection) (history : List Http3Spec.PushReception)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame)
    (excess recover interim : Bool) : Frame → Connection → Prop where
  | control (frame : Frame) (kind : row.kind = .control)
      (joined : ControlStateProtocolRefines c state next row frame raw) :
      FrameProtocolAt limits c state history id row raw excess recover interim frame next
  | placement (frame : Frame) (error : Error) (code : Http3Spec.H3Error)
      (same : error = Error.ofHttpError code)
      (allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] recover)) (.connError code)) :
      FrameProtocolAt limits c state history id row raw excess recover interim frame (connectionError state error)
  | data (bytes : Bytes) (wire : raw = ⟨Http3Spec.FrameType.data, bytes⟩)
      (joined : DataProtocolAt c state history id row interim bytes next) :
      FrameProtocolAt limits c state history id row raw excess recover interim (.data bytes) next
  | headers (sec : Section)
      (joined : HeadersArrivalProtocolAt limits c state history id row raw sec excess recover interim next) :
      FrameProtocolAt limits c state history id row raw excess recover interim (.headers sec) next
  | waiting (push : Nat) (sec : Section) (kind : row.kind = .push push)
      (joined : WaitingPushProtocolRefines limits c state id push row raw sec excess next) :
      FrameProtocolAt limits c state history id row raw excess recover interim (.headers sec) next
  | promise (push : Nat) (sec : Section)
      (joined : PromiseArrivalProtocolAt limits c state history id push row raw sec excess recover next) :
      FrameProtocolAt limits c state history id row raw excess recover interim (.pushPromise push sec) next
  | unknown (kind : Nat) (bytes : Bytes) (wire : raw = ⟨kind, bytes⟩)
      (unassigned : UnknownFrame kind)
      (allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] false)) .ok) :
      FrameProtocolAt limits c state history id row raw excess recover interim (.unknown kind bytes)
        { state with unknownBytes := state.unknownBytes + bytes.length }
  /-- RFC 9114 sections 9 and 10.5: an accepted unknown frame crossing the
  unknown-input limit closes with H3_EXCESSIVE_LOAD from the prior state. -/
  | unknownExcess (kind : Nat) (bytes : Bytes) (wire : raw = ⟨kind, bytes⟩)
      (unassigned : UnknownFrame kind)
      (limit : Http3Spec.ResourceLimitClose (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] false)) .excessiveLoad) :
      FrameProtocolAt limits c state history id row raw excess recover interim (.unknown kind bytes)
        (connectionError state .excessiveLoad)

theorem run_frame_protocol_with_history {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    {history : List Http3Spec.PushReception} (historyValid : ReceivingHistory c state history)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (frame : Frame)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (source : FramedSource row) (bounded : VarInt raw.type)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) (ready : FrameReady state id frame) :
    FrameProtocolAt limits c state history id row raw excess recover interim frame
      (receiveFrame c state id frame duplicates excess recover) := by
  rcases source.2 with control | message
  · exact .control frame control
      (run_control_state_protocol_refines negotiation execution id row raw limits frame duplicates excess recover
        found source.1 control bounded parsed)
  · have facts := run_message_certificates configuration execution found source.1 message
    have streamBound := facts.encoding.streams id row found
    cases placement : placementError c state row frame with
    | some error =>
      obtain ⟨code, same, allowed⟩ := facts.placement_with_history history
        (message_placement_refines c state row raw limits frame error message bounded parsed placement) interim recover
      rw [receive_placement_error c state id row frame duplicates excess recover error found source placement]
      exact .placement frame error code same allowed
    | none =>
      cases frame with
      | data bytes =>
        have wire := data_payload_identity (decoded_frame_payload limits c state row raw (.data bytes) parsed)
        apply FrameProtocolAt.data bytes wire
        rw [receive_data_dispatch c state id row bytes duplicates excess recover found source.1 message ready]
        exact data_protocol_restore_history historyValid facts
          (run_data_protocol_refines configuration execution found source.1 message interim bytes)
      | headers sec =>
        by_cases authorized : PushReady state row
        · apply FrameProtocolAt.headers sec
          apply headers_arrival_restore_history historyValid facts streamBound
          exact run_ready_headers_protocol_refines configuration execution id row raw limits sec
            duplicates excess recover interim found source.1 message authorized (ready row found) parsed
        · rcases message with request | ⟨push, pushed⟩
          · simp [PushReady, request] at authorized
          · exact .waiting push sec pushed (run_waiting_push_protocol_refines configuration execution
              id push row raw limits sec duplicates excess recover found source.1 pushed authorized
              (ready row found) placement parsed)
      | pushPromise push sec =>
        rcases message with request | ⟨other, pushed⟩
        · have permission : c.role = .client ∧ row.tunnel = false ∧ VarInt push ∧
              (∃ maximum, state.sentMaximumPush = some maximum ∧ push ≤ maximum) := by
            simp only [placementError, request] at placement
            split_ifs at placement; simp_all
          apply FrameProtocolAt.promise push sec
          apply promise_arrival_restore_history historyValid permission.1 permission.2.2.1 permission.2.1
          exact run_placed_promise_protocol_refines configuration execution id push row raw limits sec
            duplicates excess recover found source.1 request (ready row found) placement parsed
        · simp [placementError, pushed] at placement
      | settings settings | cancelPush push | goaway bound | maxPushId push =>
        rcases message with request | ⟨push, pushed⟩ <;> simp [placementError, *] at placement
      | unknown kind bytes =>
        rcases decoded_unknown_kind limits c state row raw kind bytes parsed bounded with reserved | unknown
        · have forbidden : ¬ UnknownFrame kind := fun valid => Bool.noConfusion (reserved.symm.trans valid.2.2)
          rcases message with request | ⟨push, pushed⟩ <;> simp [placementError, *] at placement
        · have wire : raw = ⟨kind, bytes⟩ := by
            have payload := decoded_frame_payload limits c state row raw (.unknown kind bytes) parsed
            cases raw
            simp_all [PayloadMatches]
          have joined := run_unknown_message_refines configuration execution found source.1 message
            kind bytes interim duplicates excess recover unknown
          rw [joined.1]
          have allowed : Http3Spec.Allowed (Http3Spec.step { promiseSnapshot c state with receivedPushes := history }
              (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] false)) .ok := by
            subst raw
            exact ReceivingHistory.message_allowed historyValid facts interim
              (.decodedFrame ⟨kind, bytes⟩ [] false) (by trivial)
              (unknown_not_promise kind bytes unknown) .ok (Or.inl rfl) joined.2
          unfold receiveUnknown
          split
          · exact FrameProtocolAt.unknown kind bytes wire unknown allowed
          · exact FrameProtocolAt.unknownExcess kind bytes wire unknown ⟨allowed, rfl⟩

#print axioms run_frame_protocol_with_history

end Http3Engine.Refinement
