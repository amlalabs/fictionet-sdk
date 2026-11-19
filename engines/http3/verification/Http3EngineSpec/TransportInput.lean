import Http3EngineSpec.InputRefinement

/-! Provider operands and incremental DATA retain their wire domains.
HTTP error classification cannot turn a QUIC integer into an unbounded
natural. RFC 9000 sections 2.1, 16, 19.4 and 19.5; RFC 9114 section 7.1. -/

namespace Http3Engine.Refinement

def TransportInputParsed : Event → Prop
  | .peerOpen id | .finish id =>
      ∃ bytes, Http3Spec.decodeVarint bytes = some (id, [])
  | .reset id error | .stop id error =>
      (∃ bytes, Http3Spec.decodeVarint bytes = some (id, [])) ∧
      ∃ bytes, Http3Spec.decodeVarint bytes = some (error.code, [])
  | .transportClosed cause => cause.Valid
  | _ => True

def IncrementalFrameParsed : Event → Prop
  | .dataChunk _ bytes => ∃ framed,
      Http3Spec.splitFrame framed = some (⟨Http3Spec.FrameType.data, bytes⟩, [])
  | .sectionRequired _ push _ | .sectionPrefix _ push _ =>
      ∀ id, push = some id → ∃ bytes, Http3Spec.decodeVarint bytes = some (id, [])
  | _ => True

theorem core_transport_input_parsed {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : TransportInputParsed event := by
  cases step <;> try trivial
  case peerOpen id provider fresh credit => exact varint_input provider.1
  case finish => exact varint_input (by assumption)
  case reset => exact ⟨varint_input (by assumption), varint_input (by assumption)⟩
  case stop => exact ⟨varint_input (by assumption), varint_input (by assumption)⟩

theorem core_incremental_frame_parsed {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : IncrementalFrameParsed event := by
  cases step <;> try trivial
  case sectionRequired id push encoded bounds source ready =>
    exact fun value same => varint_input (bounds value same)
  case sectionPrefix id push pfx bounds ready =>
    exact fun value same => varint_input (bounds value same)
  case dataChunk id bytes bounded source ready =>
    have size : bytes.length < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at bounded; omega
    exact ⟨_, by simpa only [List.append_nil] using
      (Http3Spec.raw_frame_reads ⟨Http3Spec.FrameType.data, bytes⟩
        (by change 0 < 2 ^ 62; decide) size [])⟩

theorem step_transport_input_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : TransportInputParsed event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · cases result <;> first
      | exact core_transport_input_parsed (by assumption)
      | (subst event; exact ⟨varint_input (by assumption), varint_input (by assumption)⟩)
  · trivial

theorem step_incremental_frame_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : IncrementalFrameParsed event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · cases result <;> first
      | exact core_incremental_frame_parsed (by assumption)
      | (subst event; trivial)
  · trivial

#print axioms step_transport_input_parsed
#print axioms step_incremental_frame_parsed

end Http3Engine.Refinement
