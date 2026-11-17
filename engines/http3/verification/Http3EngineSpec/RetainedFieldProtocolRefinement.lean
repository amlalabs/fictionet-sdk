import Http3EngineSpec.ParsedFieldProtocolRefinement
import Http3EngineSpec.RetainedFrameRefinement

namespace Http3Engine.Refinement

/-- Internal resumption interprets retained representations, with a canonical
body parse witness. Fresh input and incremental completion use their original
octets in their own refinement relations. -/
def RetainedFieldProtocolRefines (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (excess recover interim : Bool) (frame : Frame) (next : Connection) : Prop :=
  ∃ sec, frame.sec = some sec ∧
    Qpack.Interface.readReps (retainedLimits sec) (retainedBody sec) = .ok sec.lines ∧
    ParsedFieldProtocolRefines (retainedLimits sec) (retainedBody sec) c state id row
      excess recover interim frame next

theorem retained_field_protocol_refines {c : Config} (configuration : ConfigValid c)
    (state : Connection) (id : Nat) (row : Stream) (frame : Frame)
    (duplicates excess recover interim : Bool) (facts : MessageCertificates c state id row)
    (field : PendingField frame) :
    RetainedFieldProtocolRefines c state id row excess recover interim frame
      (processFrame c state id row frame duplicates excess recover) := by
  have sectionExists : ∃ sec, frame.sec = some sec := by
    cases frame <;> simp_all [PendingField, Frame.sec]
  obtain ⟨sec, source⟩ := sectionExists
  refine ⟨sec, source, retained_body_parsed sec, ?_⟩
  apply parsed_field_protocol_refines configuration state id row frame duplicates excess recover interim facts field
  intro other actual
  rw [source] at actual
  cases actual
  exact retained_body_parsed sec

#print axioms retained_field_protocol_refines

end Http3Engine.Refinement
