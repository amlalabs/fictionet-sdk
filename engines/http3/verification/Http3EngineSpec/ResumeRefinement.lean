import Http3EngineSpec.RetainedFrameRefinement
import Http3EngineSpec.ReceivingFinish
import Http3EngineSpec.PrefixStateRun

namespace Http3Engine.Refinement

/-- Internal resumption either stutters, interprets the retained field
syntax through QPACK and HTTP, or consumes the actual saved FIN through
the shared message completion rule. The pending shape is not a premise. -/
inductive ResumeRefines (c : Config) (state : Connection) (id : Nat)
    (excess recover interim : Bool) : Connection → Prop where
  | idle : ResumeRefines c state id excess recover interim state
  | frame (row : Stream) (frame : Frame) (rest : List Pending)
      (found : state.streams id = some row) (held : row.pending = .frame frame :: rest)
      (savedPrefix : ∀ sec, frame.sec = some sec →
        ∃ arrival, PrefixValid (settingsValues c.localSettings).table arrival sec)
      (meaning : RetainedFrameRefines c (putStream state id { row with pending := rest }) id
        { row with pending := rest } excess recover interim frame next) :
      ResumeRefines c state id excess recover interim next
  | finish (row : Stream) (found : state.streams id = some row) (held : row.pending = [.finish])
      (meaning : MessageFinishRefines c (putStream state id { row with pending := [] }) id
        { row with pending := [] } interim (promiseSnapshot c state) false (receivingStream c id row) next) :
      ResumeRefines c state id excess recover interim next

theorem run_resume_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (duplicates excess recover interim : Bool) :
    ResumeRefines c state id excess recover interim (resume c state id duplicates excess recover) := by
  classical
  have pending := run_pending_state execution
  have encoding := (initial_encoding_state c negotiated).run configuration execution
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
        have message := (ordered.2 occupied).2
        have declaration := run_received_declaration execution id row found
        have encodingNext := encoding.putStream id { row with pending := rest } (encoding.streams id row found)
        dsimp only
        cases first with
        | required count => exact .idle
        | started head => exact .idle
        | frame frame =>
          have field : PendingField frame := by
            have shape : PendingOrder (.frame frame :: rest) := held ▸ ordered.1
            cases shape <;> assumption
          apply ResumeRefines.frame row frame rest found held
          · exact run_prefix_state execution id row found (ordered.2 occupied).1 (.frame frame) (by simp [held])
          · exact retained_frame_refines configuration _ id { row with pending := rest } frame
              duplicates excess recover interim encodingNext declaration message field
        | finish =>
          have last : rest = [] := (held ▸ ordered.1).finish_last
          subst rest
          apply ResumeRefines.finish row found held
          exact processFinish_refines c _ id { row with pending := [] } interim
            (promiseSnapshot c state) false (receivingStream c id row) declaration message

#print axioms run_resume_refines

end Http3Engine.Refinement
