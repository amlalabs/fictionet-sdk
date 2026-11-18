import Http3EngineSpec.ControlSuccessorRefinement
import Http3EngineSpec.HeadersArrivalProtocolRefinement
import Http3EngineSpec.PromiseArrivalProtocolRefinement
import Http3EngineSpec.WaitingPushProtocolRefinement
import Http3EngineSpec.DataInputProtocolRefinement
import Http3EngineSpec.UnknownFrameRefinement

namespace Http3Engine.Refinement

open Classical

/-- Fresh frame dispatch retains the actual raw input and the concrete
engine result. HTTP message outcomes use full protocol steps; QPACK and
resource outcomes retain their independent byte-based certificates.
Control and message connection projections are named separately here. -/
inductive FrameProtocolRefines (limits : Qpack.Limits) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame)
    (excess recover interim : Bool) : Frame → Connection → Prop where
  | control (frame : Frame) (kind : row.kind = .control)
      (joined : ControlStateProtocolRefines c state next row frame raw) :
      FrameProtocolRefines limits c state id row raw excess recover interim frame next
  | placement (frame : Frame) (error : Error) (code : Http3Spec.H3Error)
      (same : error = Error.ofHttpError code)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] recover)) (.connError code)) :
      FrameProtocolRefines limits c state id row raw excess recover interim frame (connectionError state error)
  | data (bytes : Bytes) (wire : raw = ⟨Http3Spec.FrameType.data, bytes⟩)
      (joined : DataProtocolRefines c state id row interim bytes next) :
      FrameProtocolRefines limits c state id row raw excess recover interim (.data bytes) next
  | headers (sec : Section)
      (joined : HeadersArrivalProtocolRefines limits c state id row raw sec excess recover interim next) :
      FrameProtocolRefines limits c state id row raw excess recover interim (.headers sec) next
  | waiting (push : Nat) (sec : Section) (kind : row.kind = .push push)
      (joined : WaitingPushProtocolRefines limits c state id push row raw sec excess next) :
      FrameProtocolRefines limits c state id row raw excess recover interim (.headers sec) next
  | promise (push : Nat) (sec : Section)
      (joined : PromiseArrivalProtocolRefines limits c state id push row raw sec excess recover next) :
      FrameProtocolRefines limits c state id row raw excess recover interim (.pushPromise push sec) next
  | unknown (kind : Nat) (bytes : Bytes) (wire : raw = ⟨kind, bytes⟩)
      (unassigned : UnknownFrame kind)
      (allowed : Http3Spec.Allowed (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] false)) .ok) :
      FrameProtocolRefines limits c state id row raw excess recover interim (.unknown kind bytes)
        { state with unknownBytes := state.unknownBytes + bytes.length }
  /-- RFC 9114 sections 9 and 10.5: the protocol accepts the unknown frame,
  and the endpoint's unknown-input limit closes with H3_EXCESSIVE_LOAD from
  the prior state. -/
  | unknownExcess (kind : Nat) (bytes : Bytes) (wire : raw = ⟨kind, bytes⟩)
      (unassigned : UnknownFrame kind)
      (limit : Http3Spec.ResourceLimitClose (Http3Spec.step (promiseSnapshot c state)
        (receivingStream c id row (receivingMeaning row interim)) (.decodedFrame raw [] false)) .excessiveLoad) :
      FrameProtocolRefines limits c state id row raw excess recover interim (.unknown kind bytes)
        (connectionError state .excessiveLoad)

theorem run_frame_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (frame : Frame)
    (duplicates excess recover interim : Bool) (found : state.streams id = some row)
    (source : FramedSource row) (bounded : VarInt raw.type)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) (ready : FrameReady state id frame) :
    FrameProtocolRefines limits c state id row raw excess recover interim frame
      (receiveFrame c state id frame duplicates excess recover) := by
  rcases source.2 with control | message
  · exact .control frame control
      (run_control_state_protocol_refines negotiation execution id row raw limits frame duplicates excess recover
        found source.1 control bounded parsed)
  · cases placement : placementError c state row frame with
    | some error =>
      obtain ⟨code, same, allowed⟩ := run_message_placement_allowed configuration execution found source.1 message
        (message_placement_refines c state row raw limits frame error message bounded parsed placement) interim recover
      rw [receive_placement_error c state id row frame duplicates excess recover error found source placement]
      exact .placement frame error code same allowed
    | none =>
      cases frame with
      | data bytes =>
        have wire := data_payload_identity (decoded_frame_payload limits c state row raw (.data bytes) parsed)
        apply FrameProtocolRefines.data bytes wire
        rw [receive_data_dispatch c state id row bytes duplicates excess recover found source.1 message ready]
        exact run_data_protocol_refines configuration execution found source.1 message interim bytes
      | headers sec =>
        by_cases authorized : PushReady state row
        · exact .headers sec (run_ready_headers_protocol_refines configuration execution id row raw limits sec
            duplicates excess recover interim found source.1 message authorized (ready row found) parsed)
        · rcases message with request | ⟨push, pushed⟩
          · simp [PushReady, request] at authorized
          · exact .waiting push sec pushed (run_waiting_push_protocol_refines configuration execution
              id push row raw limits sec duplicates excess recover found source.1 pushed authorized
              (ready row found) placement parsed)
      | pushPromise push sec =>
        rcases message with request | ⟨other, pushed⟩
        · exact .promise push sec (run_placed_promise_protocol_refines configuration execution id push row raw limits sec
            duplicates excess recover found source.1 request (ready row found) placement parsed)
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
          unfold receiveUnknown
          split
          · exact .unknown kind bytes wire unknown (wire ▸ joined.2)
          · exact .unknownExcess kind bytes wire unknown ⟨wire ▸ joined.2, rfl⟩

/-- Step admission supplies the parser source and backpressure facts.
This theorem covers its core frame dispatch; Result alternatives and wire
error-code choices are separate transitions composed by the outer relation. -/
theorem step_frame_dispatch_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {state after : Connection}
    (execution : Run c (initial c negotiated) events state)
    {id : Nat} {frame : Frame} {duplicates excess recover : Bool}
    (step : Step c state (.frame id frame duplicates excess recover) after) (interim : Bool) :
    ∃ limits raw row bytes, state.streams id = some row ∧ FramedSource row ∧
      Http3Spec.splitFrame bytes = some (raw, []) ∧
      decodePeerFrame limits c state row raw = .ok frame ∧
      FrameProtocolRefines limits c state id row raw excess recover interim frame
        (receiveFrame c state id frame duplicates excess recover) := by
  obtain ⟨limits, raw, row, bytes, found, source, framed, parsed, _⟩ := step_frame_shape step
  refine ⟨limits, raw, row, bytes, found, source, framed, parsed, ?_⟩
  apply run_frame_protocol_refines configuration negotiation execution id row raw limits frame
    duplicates excess recover interim found source _ parsed (step_frame_ready step)
  have bound := (Http3Spec.split_frame_bounds framed).1
  unfold VarInt Http3Spec.varintMax Wire.Varint.max
  omega

#print axioms run_frame_protocol_refines
#print axioms step_frame_dispatch_refines

end Http3Engine.Refinement
