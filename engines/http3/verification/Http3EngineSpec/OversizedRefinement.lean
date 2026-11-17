import Http3EngineSpec.InputRefinement
import Http3EngineSpec.ResourceRefinement
import Http3EngineSpec.FieldRefinement
import Http3EngineSpec.Sections
import Http3EngineSpec.FieldRefusalRules

namespace Http3Engine.Refinement

/-- Early refusal is supported by real representation octets and their
computed lower bound; an arbitrary numeric size assertion cannot enter Step. -/
theorem step_oversized_source {c : Config} {before after : Connection} {id minimum : Nat}
    (step : Step c before (.sectionTooLarge id minimum) after) :
    ∃ limits bytes lines,
      VarInt bytes.length ∧ Qpack.Interface.readReps limits bytes = .ok lines ∧
      minimum = (lines.map representationMinimum).sum ∧ c.fieldMax < minimum := by
  obtain ⟨limits, bytes, lines, bounded, parsed, size⟩ := step_section_pieces_parsed step
  exact ⟨limits, bytes, lines, bounded, parsed, size, (SectionSize.partial_step_ready step).1⟩

/-- The wire-derived bound also lower-bounds every successful protocol
interpretation, regardless of which dynamic table supplies its references. -/
theorem prefix_minimum_protocol (table : Table) (sec : Section) (lines : List Rep)
    (pairs : List (FieldLine × Option Nat))
    (resolved : lines.mapM (fun rep =>
      (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption) = some pairs) :
    (lines.map representationMinimum).sum ≤
      Http3Spec.fieldListSize (protocolFields (pairs.map Prod.fst)) := by
  have same : resolveLine normativeStaticTable table sec = fun rep =>
      (Qpack.resolveRep (tableView table) sec.required sec.base rep).toOption := by
    funext rep
    exact representation_protocol table sec rep
  have decoded := SectionSize.decoded_lines_minimum normativeStaticTable table sec lines pairs
    (by simpa only [same] using resolved)
  simpa only [protocol_field_size] using decoded

theorem prefix_minimum_shared (lines : List Rep) :
    Http3Spec.fieldPrefixMinimum lines = (lines.map representationMinimum).sum := rfl

/-- The protocol's partial-section refusal permission is discharged by
the actual parse and computed minimum supplied by this Step, not by a
claimed size or an invented complete field section. -/
theorem step_oversized_protocol {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {id minimum : Nat}
    (step : Step c before (.sectionTooLarge id minimum) after) :
    ∃ limits bytes lines, VarInt bytes.length ∧ Qpack.Interface.readReps limits bytes = .ok lines ∧
      Http3Spec.msgErr ∈ Http3Spec.fieldPrefixErrors (settingsValues c.localSettings).fields limits bytes := by
  obtain ⟨limits, bytes, lines, bounded, parsed, size, large⟩ := step_oversized_source step
  have advertised : (settingsValues c.localSettings).fields = some c.fieldMax := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, present, _⟩ := configuration
    cases found : (settingsValues c.localSettings).fields with
    | none => exact False.elim (present found)
    | some maximum => simp [Config.fieldMax, found]
  refine ⟨limits, bytes, lines, bounded, parsed, ?_⟩
  simp [Http3Spec.fieldPrefixErrors, advertised, parsed, prefix_minimum_shared,
    ← size, large, Http3Spec.errIf]

open Interface.Sections.Examples in
/-- The concrete five-octet reader refusal remains admitted. Its declared
frame still has an unread suffix; no completion or decoded-field assertion
is fabricated to justify the thirty-five-byte lower bound. -/
theorem excessive_reader_step :
    Step smallConfig prefixed (.sectionTooLarge 0 35)
      (closeNotifications smallConfig prefixed (receiveSectionTooLarge smallConfig prefixed 0)) := by
  have parsed : Qpack.Interface.readReps Qpack.floorLimits [0x21, 120, 2, 121, 122] =
      .ok [.literal false [120] [121, 122]] := by decide +kernel
  have ready : SectionTooLargeReady smallConfig prefixed 0 35 := by
    refine ⟨?_, { row with pending := [.started head] }, head, ?_, rfl, rfl⟩
    · decide +kernel
    · simp [prefixed, putStream]
  have core := CoreStep.sectionTooLarge (c := smallConfig) prefixed 0 Qpack.floorLimits
    [0x21, 120, 2, 121, 122] [.literal false [120] [121, 122]]
    (by unfold VarInt; decide) parsed ready
  refine Or.inl ⟨rfl, ?_, _, _, .core _ core, Or.inl rfl, rfl⟩
  exact Or.inr rfl

#print axioms step_oversized_source
#print axioms prefix_minimum_protocol
#print axioms prefix_minimum_shared
#print axioms step_oversized_protocol
#print axioms excessive_reader_step

end Http3Engine.Refinement
