import Http3EngineSpec.ResumeRefinement
import Http3EngineSpec.RetainedFieldProtocolRefinement

namespace Http3Engine.Refinement

/-- Internal resumption has no new peer bytes. Its concrete retained frame
or saved FIN is interpreted by the complete protocol rules, using certificates
preserved across removal of that pending item. -/
inductive ResumeProtocolRefines (c : Config) (state : Connection) (id : Nat)
    (excess recover interim : Bool) : Connection → Prop where
  | idle : ResumeProtocolRefines c state id excess recover interim state
  | frame (row : Stream) (frame : Frame) (rest : List Pending)
      (found : state.streams id = some row) (held : row.pending = .frame frame :: rest)
      (savedPrefix : ∀ sec, frame.sec = some sec →
        ∃ arrival, PrefixValid (settingsValues c.localSettings).table arrival sec)
      (meaning : RetainedFieldProtocolRefines c (putStream state id { row with pending := rest }) id
        { row with pending := rest } excess recover interim frame next) :
      ResumeProtocolRefines c state id excess recover interim next
  | finish (row : Stream) (found : state.streams id = some row) (held : row.pending = [.finish])
      (meaning : FinishProtocolRefines c (putStream state id { row with pending := [] }) id
        { row with pending := [] } interim next) :
      ResumeProtocolRefines c state id excess recover interim next

theorem run_resume_protocol_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (duplicates excess recover interim : Bool) :
    ResumeProtocolRefines c state id excess recover interim (resume c state id duplicates excess recover) := by
  classical
  have pending := run_pending_state execution
  unfold resume
  split
  · exact .idle
  · rename_i row found
    split
    · exact .idle
    · split
      · exact .idle
      · rename_i first rest held
        have ordered := pending id row found
        have occupied : row.pending ≠ [] := by simp [held]
        have live := (ordered.2 occupied).1
        have message := (ordered.2 occupied).2
        have facts := run_message_certificates configuration execution found live message
        dsimp only
        cases first with
        | required count => exact .idle
        | started head => exact .idle
        | frame frame =>
          have field : PendingField frame := by
            have shape : PendingOrder (.frame frame :: rest) := held ▸ ordered.1
            cases shape <;> assumption
          apply ResumeProtocolRefines.frame row frame rest found held
          · exact run_prefix_state execution id row found live (.frame frame) (by simp [held])
          · exact retained_field_protocol_refines configuration _ id { row with pending := rest } frame
              duplicates excess recover interim (facts.pending rest) field
        | finish =>
          have last : rest = [] := (held ▸ ordered.1).finish_last
          subst rest
          apply ResumeProtocolRefines.finish row found held
          have nextFacts := facts.pending []
          exact finish_protocol_refines c _ id { row with pending := [] }
            (nextFacts.responses id _ nextFacts.found) (nextFacts.received id _ nextFacts.found)
            nextFacts.live nextFacts.message interim (nextFacts.method interim) (nextFacts.rejection interim)

#print axioms run_resume_protocol_refines

end Http3Engine.Refinement
