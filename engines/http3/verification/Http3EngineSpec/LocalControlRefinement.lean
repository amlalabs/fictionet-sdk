import Http3EngineSpec.FeedbackSending

/-! Local events outside message sending, field encoding and the QPACK
encoder, each refined against the protocol relation that governs it. -/

namespace Http3Engine.Refinement

/-- Locally chosen outputs that are not messages or encoder instructions.
`feedback`: sent decoder instructions are QPACK decoder steps
(RFC 9204 section 4.4). -/
structure LocalControlRefines (c : Config) (before : Connection) (event : Event)
    (after : Connection) : Prop where
  feedback : LocalFeedbackRefines c before event after

theorem core_local_control_refines {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : LocalControlRefines c before event after :=
  ⟨core_local_feedback_refines step⟩

#print axioms core_local_control_refines

end Http3Engine.Refinement
