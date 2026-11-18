import Http3EngineSpec
import Http3EngineSpec.WireParsing
import Http3EngineSpec.SatisfiableCodec
import Http3Streaming

/-!
Wire witnesses for stream headers and QPACK instructions. The HTTP/3
varint domain is enforced at decoded-event admission; QPACK prefixed
integers have no wire maximum and use sufficiently wide decoder limits.
RFC 9114 sections 6.2 and 6.2.2; RFC 9204 sections 4.1 through 4.4.
-/

namespace Http3Engine.Refinement

def ScalarInstructionParsed : Event → Prop
  | .prefix _ kind _ => ∃ bytes, Http3Spec.decodeVarint bytes = some (kind, [])
  | .pushId _ push => ∃ bytes, Http3Spec.decodeVarint bytes = some (push, [])
  | .encoder _ instruction => ∃ limits bytes,
      Qpack.parseEncoderInstr limits bytes = .ok (instruction, [])
  | .decoder _ instruction => ∃ limits bytes,
      Qpack.parseDecoderInstr limits bytes = .ok (instruction, [])
  | _ => True

theorem varint_input {value : Nat} (wire : VarInt value) :
    ∃ bytes, Http3Spec.decodeVarint bytes = some (value, []) := by
  have fits : value < 2 ^ 62 := by unfold VarInt Http3Spec.varintMax Wire.Varint.max at wire; omega
  exact ⟨Http3Spec.Writing.integer value, by
    simpa using Http3Spec.varint_encoding_reads (Http3Spec.Writing.integer_encoding value fits) []⟩

theorem core_scalar_instruction_parsed {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : ScalarInstructionParsed event := by
  cases step <;> try trivial
  case «prefix» => exact varint_input (by assumption)
  case pushId => exact varint_input (by assumption)
  case encoder =>
    rename_i stream instruction source
    exact ⟨_, _, by simpa using Qpack.Satisfiable.encoder_reads instruction []⟩
  case decoder =>
    rename_i stream instruction source
    exact ⟨_, _, by simpa using Qpack.Satisfiable.decoder_reads instruction []⟩

theorem result_scalar_instruction_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Result c before event after) : ScalarInstructionParsed event := by
  cases step <;> first
    | exact core_scalar_instruction_parsed (by assumption)
    | (subst event; trivial)

theorem step_scalar_instruction_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : ScalarInstructionParsed event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · exact result_scalar_instruction_parsed result
  · trivial

/-- The adapter's successful scalar reads always satisfy admission. This
is a consequence of decoding, not an additional restriction on peer bytes. -/
theorem parsed_varint_admitted {bytes rest : Bytes} {value : Nat}
    (parsed : Http3Spec.decodeVarint bytes = some (value, rest)) : VarInt value := by
  have bounded := Http3Spec.Streaming.decodeVarint_bound parsed
  unfold VarInt Http3Spec.varintMax Wire.Varint.max
  omega

def rawPrefixBytes (pfx : Qpack.Interface.Prefix) : Bytes :=
  Qpack.intEncode 8 0 pfx.encodedRequired ++
    Qpack.intEncode 7 (if pfx.sign then 128 else 0) pfx.delta

/-- Wire syntax does not require a valid reconstructed count or base.
Those are receiver checks, so their invalid values remain representable
inputs and retain their required QPACK error behavior. -/
theorem raw_prefix_reads (pfx : Qpack.Interface.Prefix) (rest : Bytes) :
    Qpack.Interface.readPrefix (Qpack.Satisfiable.wide (pfx.encodedRequired + pfx.delta))
      (rawPrefixBytes pfx ++ rest) = .ok (pfx, rest) := by
  rcases pfx with ⟨encoded, sign, delta⟩
  obtain ⟨b1, r1, second, lo, hi, readSecond⟩ :=
    Qpack.Satisfiable.readInt_wide 7 (if sign then 128 else 0) delta
      (by cases sign <;> decide) (by cases sign <;> decide)
      (encoded + delta) (by omega) .deltaBase rest
  obtain ⟨b0, r0, first, _, _, readFirst⟩ :=
    Qpack.Satisfiable.readInt_wide 8 0 encoded (by decide) (by decide)
      (encoded + delta) (by omega) .requiredInsertCount
      (Qpack.intEncode 7 (if sign then 128 else 0) delta ++ rest)
  have flag : decide (b1.toNat ≥ 128) = sign := by
    cases sign <;> simp at lo hi ⊢ <;> omega
  simp only [second, List.cons_append] at readFirst
  simp only [rawPrefixBytes, first, second, List.cons_append, List.append_assoc,
    Qpack.Interface.readPrefix, readFirst, readSecond, flag]

/-- Incremental section events carry the syntax of the prefix and ordered
representations. Reconstructed Required Insert Count and Base are checked
separately against the frozen arrival state. -/
def SectionPiecesParsed : Event → Prop
  | .sectionRequired _ _ encoded => ∃ limits first rest,
      Qpack.readInt limits .requiredInsertCount 8 first rest = .ok (encoded, [])
  | .sectionPrefix _ _ pfx => ∃ limits bytes,
      Qpack.Interface.readPrefix limits bytes = .ok (pfx, [])
  | .sectionComplete _ sec _ _ _ => ∃ limits bytes,
      Qpack.Interface.readReps limits bytes = .ok sec.lines
  | .sectionTooLarge _ minimum => ∃ limits bytes lines,
      VarInt bytes.length ∧ Qpack.Interface.readReps limits bytes = .ok lines ∧
      minimum = (lines.map representationMinimum).sum
  | _ => True

theorem core_section_pieces_parsed {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : SectionPiecesParsed event := by
  cases step <;> try trivial
  case sectionRequired stream push encoded pushBound source ready =>
    obtain ⟨first, rest, _, _, _, parsed⟩ :=
      Qpack.Satisfiable.readInt_wide 8 0 encoded (by decide) (by decide)
        encoded (Nat.le_refl _) .requiredInsertCount []
    exact ⟨_, first, rest, by simpa using parsed⟩
  case sectionPrefix stream push pfx pushBound ready =>
    exact ⟨_, rawPrefixBytes pfx, by simpa using raw_prefix_reads pfx []⟩
  case sectionComplete stream head limits bytes duplicates excess repair lengthBound decoded ready =>
    refine ⟨limits, bytes, ?_⟩
    unfold completedPeerSection StartedSection.section
    cases result : Qpack.Interface.readReps limits bytes with
    | error fault => simp [result, Except.toOption] at decoded
    | ok lines => rfl
  case sectionTooLarge stream limits bytes lines bounded parsed ready =>
    exact ⟨limits, bytes, lines, bounded, parsed, rfl⟩

theorem step_section_pieces_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : SectionPiecesParsed event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · cases result <;> first
      | exact core_section_pieces_parsed (by assumption)
      | (subst event; trivial)
  · trivial

/-- The existing byte adapter and complete-frame transition use the same
protocol parse, including the rule to leave misplaced sections unread. -/
theorem fieldInput_decode (adapter : Interface.Adapter) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (frame : Frame) (bytes : Bytes) :
    Interface.fieldInput adapter c state id row frame bytes =
      match decodePeerFields (adapter.sectionLimits c) c state row frame bytes with
      | .error fault => .malformed id fault
      | .ok value => .frame id value adapter.policy.rejectDuplicates
          adapter.policy.rejectExcess adapter.policy.repair := by
  unfold Interface.fieldInput decodePeerFields
  simp only [Kind.message]
  split
  · rename_i located
    simp only [located, ite_true]
    cases Qpack.Interface.readSection (adapter.sectionLimits c) bytes <;> rfl
  · rename_i elsewhere
    simp [elsewhere]

theorem frameInput_decode (adapter : Interface.Adapter) (c : Config) (state : Connection)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) :
    Interface.frameInput adapter c state id row raw =
      match decodePeerFrame (adapter.sectionLimits c) c state row raw with
      | .error fault => .malformed id fault
      | .ok value => .frame id value adapter.policy.rejectDuplicates
          adapter.policy.rejectExcess adapter.policy.repair := by
  unfold Interface.frameInput decodePeerFrame
  split
  · rfl
  · cases parsed : (Http3Spec.checkPayload raw).frame with
    | none => rfl
    | some frame =>
      cases frame <;> first
        | rfl
        | exact fieldInput_decode adapter c state id row _ _

/-- This relation retains the actual raw frame and decoder inputs. It
includes reserved types and malformed QPACK prefixes; protocol acceptance
or the corresponding required error is a separate state-rule obligation. -/
def FrameParsed (c : Config) (state : Connection) : Event → Prop
  | .frame id frame _ _ _ => ∃ limits raw row bytes,
      state.streams id = some row ∧ Http3Spec.splitFrame bytes = some (raw, []) ∧
      decodePeerFrame limits c state row raw = .ok frame
  | _ => True

theorem core_frame_parsed {c : Config} {before after : Connection} {event : Event}
    (step : CoreStep c before event after) : FrameParsed c before event := by
  cases step <;> try trivial
  case frame id raw limits row duplicates excess repair found source typeBound lengthBound decoded ready =>
    have parsed : decodePeerFrame limits c before row raw =
        .ok (decodedPeerFrame limits c before row raw) := by
      unfold decodedPeerFrame
      cases result : decodePeerFrame limits c before row raw with
      | error fault => simp [result, Except.toOption] at decoded
      | ok frame => rfl
    refine ⟨limits, raw, row,
      Http3Spec.Writing.integer raw.type ++ Http3Spec.Writing.integer raw.payload.length ++ raw.payload,
      found, ?_, parsed⟩
    simpa using Http3Spec.raw_frame_reads raw
      (by unfold VarInt Http3Spec.varintMax Wire.Varint.max at typeBound; omega)
      (by unfold VarInt Http3Spec.varintMax Wire.Varint.max at lengthBound; omega) []

theorem step_frame_parsed {c : Config} {before after : Connection} {event : Event}
    (step : Step c before event after) : FrameParsed c before event := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, rfl, _⟩
  · cases result <;> first
      | exact core_frame_parsed (by assumption)
      | (subst event; trivial)
  · trivial

#print axioms step_scalar_instruction_parsed
#print axioms parsed_varint_admitted
#print axioms raw_prefix_reads
#print axioms step_section_pieces_parsed
#print axioms frameInput_decode
#print axioms step_frame_parsed

end Http3Engine.Refinement
