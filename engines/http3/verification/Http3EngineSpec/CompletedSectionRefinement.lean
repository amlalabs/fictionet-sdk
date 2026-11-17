import Http3EngineSpec.ParsedFieldRefinement
import Http3EngineSpec.RequiredRefinement
import Http3EngineSpec.OversizedRefinement

namespace Http3Engine.Refinement

open Classical

theorem PendingOrder.started_bound {head : StartedSection}
    (order : PendingOrder [.started head]) :
    ∀ push, head.push = some push → VarInt push := by
  cases order with
  | started _ bounded => exact bounded

theorem started_frame_section (head : StartedSection) (sec : Section) :
    (head.frame sec).sec = some sec := by
  cases present : head.push <;> simp [StartedSection.frame, Frame.sec, present]

theorem started_frame_field (head : StartedSection) (sec : Section)
    (bounded : ∀ push, head.push = some push → VarInt push) : PendingField (head.frame sec) := by
  cases present : head.push with
  | none => simp [StartedSection.frame, present, PendingField]
  | some push => simpa only [StartedSection.frame, present, PendingField] using bounded push present

/-- Completion consumes the actual representation body. Its prefix remains
valid at the original arrival count, rather than being reconstructed against
insertions that arrived while this stream waited. -/
inductive CompletedSectionRefines (limits : Qpack.Limits) (body : Bytes) (c : Config)
    (state : Connection) (id : Nat) (sec : Section) (excess recover interim : Bool) : Connection → Prop where
  | oversized (row : Stream) (head : StartedSection)
      (found : state.streams id = some row) (held : row.pending = [.started head])
      (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
      (prefixValid : PrefixValid (settingsValues c.localSettings).table head.arrival sec)
      (error : Http3Spec.msgErr ∈ Http3Spec.fieldPrefixErrors
        (settingsValues c.localSettings).fields limits body) :
      CompletedSectionRefines limits body c state id sec excess recover interim
        (oversizedHeaders c (putStream state id { row with pending := [] }) id { row with pending := [] })
  | processed (row : Stream) (head : StartedSection)
      (found : state.streams id = some row) (held : row.pending = [.started head])
      (parsed : Qpack.Interface.readReps limits body = .ok sec.lines)
      (prefixValid : PrefixValid (settingsValues c.localSettings).table head.arrival sec)
      (meaning : ParsedFieldFrameRefines limits body c
        (putStream state id { row with pending := [] }) id { row with pending := [] }
        excess recover interim (head.frame sec) next) :
      CompletedSectionRefines limits body c state id sec excess recover interim next

theorem run_completed_section_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (sec : Section) (limits : Qpack.Limits) (body : Bytes)
    (duplicates excess recover interim : Bool)
    (ready : SectionCompleteReady state id sec)
    (parsed : Qpack.Interface.readReps limits body = .ok sec.lines) :
    CompletedSectionRefines limits body c state id sec excess recover interim
      (receiveSectionComplete c state id sec duplicates excess recover) := by
  obtain ⟨row, head, found, live, held, same, covered, usable⟩ := ready
  have pending := run_pending_state execution id row found
  have order : PendingOrder [.started head] := held ▸ pending.1
  have bounded := order.started_bound
  have message := (pending.2 (by simp [held])).2
  have encoding := (initial_encoding_state c negotiated).run configuration execution
  have nextEncoding := encoding.putStream id { row with pending := [] } (encoding.streams id row found)
  have declaration := run_received_declaration execution id row found
  have frozen := run_prefix_state execution id row found live (.started head) (by simp [held])
  have prefixValid : PrefixValid (settingsValues c.localSettings).table head.arrival sec := by
    unfold PrefixValid
    rw [congrArg Section.encodedRequired same, congrArg Section.required same,
      congrArg Section.sign same, congrArg Section.delta same, congrArg Section.base same]
    exact frozen
  have admitted : SectionCompleteReady state id sec :=
    ⟨row, head, found, live, held, same, covered, usable⟩
  simp only [receiveSectionComplete, found, held, admitted, not_true_eq_false, ite_false]
  split
  · rename_i excessive
    apply CompletedSectionRefines.oversized row head found held parsed prefixValid
    obtain ⟨maximum, advertised, large⟩ := excessive
    have excessiveMinimum : maximum < Http3Spec.fieldPrefixMinimum sec.lines := large
    simp [Http3Spec.fieldPrefixErrors, advertised, parsed, excessiveMinimum, Http3Spec.errIf]
  · apply CompletedSectionRefines.processed row head found held parsed prefixValid
    apply parsed_field_frame_refines configuration _ id { row with pending := [] } _ duplicates excess recover interim
      nextEncoding declaration message (started_frame_field head sec bounded) limits body
    intro other actual
    rw [started_frame_section] at actual
    cases actual
    exact parsed

theorem completed_section_body {head : StartedSection} {limits : Qpack.Limits} {body : Bytes}
    (decoded : (Qpack.Interface.readReps limits body).toOption.isSome = true) :
    Qpack.Interface.readReps limits body = .ok (completedPeerSection head limits body).lines := by
  cases result : Qpack.Interface.readReps limits body with
  | error error => simp [result, Except.toOption] at decoded
  | ok lines => simp [completedPeerSection, result, StartedSection.section, Except.toOption]

#print axioms run_completed_section_refines
#print axioms completed_section_body

end Http3Engine.Refinement
