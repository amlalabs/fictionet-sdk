import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.RunStepsOnce

/-! # The fold: a trace runs when every call has its law

`RunFrom` (RunRecords.lean) asks, at each call of a trace, for the step the call's native code made and
for the clauses of `Replay.next` at it, and that the rest runs from the model, the ledger and the records
after it. `RunFrom.of_calls` is the fold along the trace: what stands before a call (`StandsWith`) stands
after it by the step law (`StandsWith.step`), so the trace runs once every call has

* `KeepsProgram`: the ledger after the call is true of the native state (StandsStep.lean), and
* `CallRuns`: there is a step of the model for the call, and at every such step the call's clauses hold.

The steps are the steps of the run (`RunStepOf`); they are one list (`StepsOf.unique`), so the list is
bound before the steps of the model.

NOT PROVED here and premises of the fold: `KeepsProgram` and `CallRuns` for every call (they are the
other clauses of the whole-stack statement, call by call), and for `RunAllowed.of_calls` that the start stands. Nothing here
is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The law of one call, from a state that stands: its native code made a step of the model, and at
every such step the step of the run has the clauses of `Replay.next`, with the arm of the ledger the
state after the call names and TCP's clock after it. -/
def CallRuns (o : Offsets) (s : Settings) {before after : p.State} (call : PublicCall p before after) : Prop :=
  ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records}, StandsWith o s n before m g r →
    call.StepsSaw m ∧
    ∀ next seen, call.Saw m next seen → call.Valid p m next seen → PublicReached p after next →
      ∃ step items told tcpNow, RunStepOf call step ∧
        UdpItemsOf (PublicObservation.udps seen) items ∧
        RecordsHold o s (r.and (recordsSeen seen items)) ∧
        CallShows o s g r (recordsSeen seen items) step tcpNow ∧
        Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧
        DraftAsPlaced after.sockets told step.call ∧
        (sends step.call = true →
          PollDoes o s (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow) r
            (recordsSeen seen items) step) ∧
        TcpClock g step tcpNow

/-- **The fold.** A trace runs from what stands at its first state, with the steps of its run. -/
theorem RunFrom.of_calls {o : Offsets} {s : Settings}
    (keeps : ∀ {before after : p.State} (call : PublicCall p before after), KeepsProgram o s call)
    (each : ∀ {before after : p.State} (call : PublicCall p before after), CallRuns o s call)
    {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {steps : List Step},
      StandsWith o s n before m g r → StepsOf (fun _ _ => RunStepOf) calls steps →
      RunFrom o s (fun _ _ => RunStepOf) calls m g r steps := by
  induction calls with
  | nil state =>
    intro n m g r steps _ shown
    cases shown
    exact rfl
  | cons call rest ih =>
    intro n m g r steps stands shown
    cases shown with
    | cons first more =>
      obtain ⟨steps_, all⟩ := each call stands
      refine ⟨steps_, fun next seen saw valid reached => ?_⟩
      obtain ⟨step, items, told, tcpNow, ran, read, hold, shows, tells, placed, does, clock⟩ :=
        all next seen saw valid reached
      obtain rfl := first.unique ran
      exact ⟨_, _, items, told, tcpNow, rfl, ran, read, hold, shows, tells, placed, does,
        ih (stands.step (keeps call) saw valid reached ran.shown read tells placed clock) more⟩

/-- The steps of the run are allowed with the records of the run, once the start stands. -/
theorem RunAllowed.of_calls {o : Offsets} {s : Settings}
    (keeps : ∀ {before after : p.State} (call : PublicCall p before after), KeepsProgram o s call)
    (each : ∀ {before after : p.State} (call : PublicCall p before after), CallRuns o s call)
    {initial final : p.State} {start : PublicNetStart p initial} (calls : PublicTrace p initial final)
    {steps : List Step} (shown : StepsOf (fun _ _ => RunStepOf) calls steps)
    (model : ∃ m, p.InitialModel start m ∧ PublicReached p initial m)
    (stands : ∀ m, p.InitialModel start m → PublicReached p initial m →
      ∃ n, StandsWith o s n initial m { limit := s.receiveLimit, now := s.started } {}) :
    RunAllowed o s (fun _ _ => RunStepOf) start calls steps :=
  ⟨model, fun m made reached =>
    let ⟨_, at_⟩ := stands m made reached
    RunFrom.of_calls keeps each calls at_ shown⟩

#print axioms RunFrom.of_calls
#print axioms RunAllowed.of_calls

end StackAccept
