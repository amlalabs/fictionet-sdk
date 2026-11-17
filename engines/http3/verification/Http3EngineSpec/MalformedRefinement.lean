import Http3EngineSpec.InputRefinement

/-! Codec errors have concrete failing wire inputs. These witnesses do not
turn semantic failures (for example a missing dynamic reference) into
syntax errors. RFC 9114 section 7.1; RFC 9204 sections 6 and 7.4. -/

namespace Http3Engine.Refinement

def overlongInstruction : Bytes := [255] ++ List.replicate 10 255 ++ [127]

theorem malformed_encoder_octets :
    Qpack.parseEncoderInstr (Qpack.Satisfiable.wide 0) overlongInstruction =
      .error .overLimit := by decide +kernel

theorem malformed_decoder_octets :
    Qpack.parseDecoderInstr (Qpack.Satisfiable.wide 0) overlongInstruction =
      .error .overLimit := by decide +kernel

def protocolScope : Scope → Qpack.Scope
  | .connection => .connection
  | .stream => .stream

/-- Every admitted codec fault can arise from the corresponding protocol
reader, and its error code and scope are permitted by that protocol. The
octets are existential because `Event.malformed` deliberately erases them. -/
def FaultParsed (fault : Fault) : Prop :=
  (∃ raw : Http3Spec.RawFrame,
    Http3Spec.checkPayload raw = { frame := none, must := [.conn .frameError] } ∧
    fault = ⟨.frame, .connection⟩) ∨
  (∃ limits bytes failure,
    Qpack.parseEncoderInstr limits bytes = .error failure ∧ failure ≠ .truncated ∧
    fault = ⟨.encoderStream, .connection⟩) ∨
  (∃ limits bytes failure,
    Qpack.parseDecoderInstr limits bytes = .error failure ∧ failure ≠ .truncated ∧
    fault = ⟨.decoderStream, .connection⟩) ∨
  (∃ limits bytes failure,
    Qpack.Interface.readSection limits bytes = .error failure ∧
    fault.error.code = Qpack.ErrorCode.decompressionFailed.value ∧
    (Qpack.sectionFail failure).allows ⟨.decompressionFailed, protocolScope fault.scope⟩)

theorem codec_fault_parsed {state : Connection} {id : Nat} {fault : Fault}
    (admitted : CodecFault state id fault) : FaultParsed fault := by
  obtain ⟨row, _, failure⟩ := admitted
  rcases failure with ⟨error, scope, _⟩ | ⟨error, scope, _⟩ |
    ⟨error, scope, _⟩ | ⟨error, _⟩
  · apply Or.inl
    refine ⟨⟨Http3Spec.FrameType.settings, [0]⟩, ?_, ?_⟩
    · decide +kernel
    · cases fault; simp_all
  · apply Or.inr ∘ Or.inl
    refine ⟨Qpack.Satisfiable.wide 0, overlongInstruction, .overLimit,
      malformed_encoder_octets, by decide, ?_⟩
    cases fault; simp_all
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    refine ⟨Qpack.Satisfiable.wide 0, overlongInstruction, .overLimit,
      malformed_decoder_octets, by decide, ?_⟩
    cases fault; simp_all
  · apply Or.inr ∘ Or.inr ∘ Or.inr
    refine ⟨Qpack.Satisfiable.wide 0, [], .truncated, rfl, ?_, ?_⟩
    · rw [error]; rfl
    · cases fault.scope <;> simp [Qpack.sectionFail, Qpack.dfEither,
        Qpack.QpackError.allows, protocolScope]

def MalformedParsed : Event → Prop
  | .malformed _ fault => FaultParsed fault
  | _ => True

theorem core_malformed_parsed {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : MalformedParsed event := by
  cases step <;> try trivial
  exact codec_fault_parsed (by assumption)

theorem step_malformed_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : MalformedParsed event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · cases result <;> first
      | exact core_malformed_parsed (by assumption)
      | (subst event; trivial)
  · trivial

#print axioms malformed_encoder_octets
#print axioms malformed_decoder_octets
#print axioms codec_fault_parsed
#print axioms step_malformed_parsed

end Http3Engine.Refinement
