import Http3EngineSpec.FeedbackSending
import Http3EngineSpec.AbortSending
import Http3EngineSpec.ControlFrameSending
import Http3EngineSpec.CancelPushSending

/-! Local events outside message sending, field encoding and the QPACK
encoder, each refined against the protocol relation that governs it. -/

namespace Http3Engine.Refinement

/-- Locally chosen outputs that are not messages or encoder instructions.
`feedback`: sent decoder instructions are QPACK decoder steps
(RFC 9204 section 4.4). `aborts`: every RESET_STREAM and STOP_SENDING code a
local event queues is permitted by `Http3Spec.CanSendCode` (RFC 9114 sections
4.1.1 and 8). `frames`: SETTINGS, MAX_PUSH_ID, GOAWAY, unknown frames and
unknown stream types we send are accepted by the peer's receiving rules
(RFC 9114 sections 5.2, 6.2, 7.2.4, 7.2.6 to 7.2.8 and 9). `cancels`: CANCEL_PUSH
frames local events queue on our control stream are accepted by the peer
(RFC 9114 section 7.2.3). -/
structure LocalControlRefines (c : Config) (before : Connection) (event : Event)
    (after : Connection) : Prop where
  feedback : LocalFeedbackRefines c before event after
  aborts : LocalAbortRefines c before event after
  frames : LocalFrameRefines c before event after
  cancels : LocalCancelPushRefines c before event after

theorem run_local_control_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    (step : CoreStep c before event after) : LocalControlRefines c before event after :=
  ⟨core_local_feedback_refines step, core_local_abort_refines step,
    core_local_frame_refines configuration negotiation execution step,
    core_local_cancel_push_refines configuration negotiation execution step⟩

#print axioms run_local_control_refines

end Http3Engine.Refinement
