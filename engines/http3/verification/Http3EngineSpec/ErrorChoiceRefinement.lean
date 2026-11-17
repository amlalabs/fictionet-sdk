import Http3EngineSpec.PeerErrorRefinement

namespace Http3Spec

/-- RFC 9114 section 8 permits promotion of a stream error without
permitting a mandatory connection error to be demoted. -/
theorem allowed_stream_promoted {verdict : Verdict} {error : H3Error}
    (allowed : Allowed verdict (.streamError error)) : Allowed verdict (.connError error) := by
  rcases allowed.1 with member | ⟨rfl, specific, member⟩
  · exact Or.inr (Or.inl member)
  · apply Or.inr ∘ Or.inr ∘ Or.inr
    exact ⟨rfl, Or.inl (fun empty => by simp [empty] at member)⟩

theorem allowed_connection_general {verdict : Verdict} {error : H3Error}
    (allowed : Allowed verdict (.connError error)) : Allowed verdict (.connError .generalProtocolError) := by
  rcases allowed with connection | stream | ⟨push, pushed⟩ | ⟨_, present⟩
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (fun empty => by simp [empty] at connection)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (fun empty => by simp [empty] at stream)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (fun empty => by simp [empty] at pushed)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, present⟩))

theorem allowed_stream_general {verdict : Verdict} {error : H3Error}
    (allowed : Allowed verdict (.streamError error)) : Allowed verdict (.streamError .generalProtocolError) := by
  refine ⟨?_, allowed.2⟩
  rcases allowed.1 with member | ⟨_, specific, member⟩
  · exact Or.inr ⟨rfl, error, member⟩
  · exact Or.inr ⟨rfl, specific, member⟩

/-- Reserved wire errors have no collision with HTTP/3's assigned codes. -/
theorem grease_error_unassigned (code : Nat) (reserved : isGrease code = true) :
    knownErrorCode code = none := by
  apply List.find?_eq_none.mpr
  intro error member
  cases error <;> simp only [H3Error.code, beq_iff_eq]
  all_goals intro same; subst code; contradiction

#print axioms allowed_stream_promoted
#print axioms allowed_connection_general
#print axioms allowed_stream_general
#print axioms grease_error_unassigned

end Http3Spec

namespace Http3Engine.Refinement

/-- Error selection keeps the numeric code, uses an unassigned reserved
no-error code, or selects the general protocol error. Scope and stream
identity remain fixed by LowerChoice's command constructors. -/
def ProtocolErrorChoice (required chosen : Error) : Prop :=
  chosen.code = required.code ∨
    (required = .noError ∧ VarInt chosen.code ∧ Http3Spec.isGrease chosen.code = true ∧
      Http3Spec.knownErrorCode chosen.code = none) ∨
    (chosen = .general ∧ ∃ specific, required = Error.ofHttpError specific ∧
      specific ∈ [.streamCreationError, .closedCriticalStream, .frameUnexpected, .frameError,
        .idError, .settingsError, .missingSettings, .messageError])

theorem error_choice_protocol {required chosen : Error} (choice : ErrorChoice required chosen) :
    ProtocolErrorChoice required chosen := by
  rcases choice with rfl | ⟨rfl, code, rfl, bounded, reserved⟩ | ⟨specific, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl, bounded, reserved, Http3Spec.grease_error_unassigned code reserved⟩)
  · apply Or.inr ∘ Or.inr
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at specific
    rcases specific with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.streamCreationError, rfl, by simp⟩
    · exact ⟨.closedCriticalStream, rfl, by simp⟩
    · exact ⟨.frameUnexpected, rfl, by simp⟩
    · exact ⟨.frameError, rfl, by simp⟩
    · exact ⟨.idError, rfl, by simp⟩
    · exact ⟨.settingsError, rfl, by simp⟩
    · exact ⟨.missingSettings, rfl, by simp⟩
    · exact ⟨.messageError, rfl, by simp⟩

inductive ProtocolLowerChoice : Lower → Lower → Prop where
  | same (out : Lower) : ProtocolLowerChoice out out
  | reset (id : Nat) (required chosen : Error) (code : ProtocolErrorChoice required chosen) :
      ProtocolLowerChoice (.reset id required) (.reset id chosen)
  | stop (id : Nat) (required chosen : Error) (code : ProtocolErrorChoice required chosen) :
      ProtocolLowerChoice (.stop id required) (.stop id chosen)
  | close (required chosen : Error) (code : ProtocolErrorChoice required chosen) :
      ProtocolLowerChoice (.close required) (.close chosen)

theorem lower_choice_protocol {required chosen : Lower} (choice : LowerChoice required chosen) :
    ProtocolLowerChoice required chosen := by
  cases choice with
  | same out => exact .same _
  | reset id required chosen valid => exact .reset id required chosen (error_choice_protocol valid)
  | stop id required chosen valid => exact .stop id required chosen (error_choice_protocol valid)
  | close required chosen valid => exact .close required chosen (error_choice_protocol valid)

def ProtocolWireChoices (before result chosen : Connection) : Prop :=
  chosen = result ∨ ∃ old fresh, result.lower = before.lower ++ old ∧
    old.length = fresh.length ∧ (∀ pair ∈ old.zip fresh, ProtocolLowerChoice pair.1 pair.2) ∧
    chosen = { result with lower := before.lower ++ fresh }

theorem wire_choices_protocol {before result chosen : Connection} (choice : WireChoices before result chosen) :
    ProtocolWireChoices before result chosen := by
  rcases choice with rfl | ⟨old, fresh, produced, length, choices, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨old, fresh, produced, length, fun pair member => lower_choice_protocol (choices pair member), rfl⟩

#print axioms error_choice_protocol
#print axioms lower_choice_protocol
#print axioms wire_choices_protocol

end Http3Engine.Refinement
