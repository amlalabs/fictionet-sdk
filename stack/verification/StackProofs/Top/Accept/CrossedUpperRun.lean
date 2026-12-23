import StackProofs.Top.Accept.CrossedUpper
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # `Crossed.upper` of the whole-stack statement at every state of every trace

The clause (Acceptance/Rules.lean): what IP handed up is what TCP and UDP took, TCP the datagrams of
protocol 6 and UDP those of 17. Here it is said of the running stack: for a network the public
constructor made and every trace of public calls from it, every state of the trace is reached at a
model, and for every model it is reached at, the records of that model (`RecordsOf`, whatever number
of the constructor's Link events is left out) have the clause.

Nothing is chosen: the clause is asked of every model and every records of it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The clause, of the records `r`. -/
def UpperCrossed (r : Records) : Prop :=
  ∃ H, LinkedRecords (unlesson isLesson isLessonAnswer r.ipEvents) H ∧
    Merge byProtocol 6#u8 17#u8 H r.tcpEvents (passedIn r.udpLog)

/-- `UpperCrossed` is the text of the clause: the field of `Crossed` has this type. -/
theorem Crossed.upperCrossed {o : Offsets} {s : Settings} {r : Records} (crossed : Crossed o s r) :
    UpperCrossed r := crossed.upper

/-- The state is reached at a model, and the records of every model it is reached at have the clause. -/
def UpperAt (state : p.State) : Prop :=
  (∃ m, PublicReached p state m) ∧
    ∀ (m : PublicModel p) (n : Nat) (r : Records), PublicReached p state m → RecordsOf n m r → UpperCrossed r

/-- `UpperAt` before every call of the trace and after its last. -/
def UpperFrom : {before after : p.State} → PublicTrace p before after → Prop
  | before, _, .nil _ => UpperAt before
  | before, _, .cons _ rest => UpperAt before ∧ UpperFrom rest

theorem upper_from {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p}, PublicReached p before m → UpperFrom calls := by
  induction calls with
  | nil state => intro m reached; exact ⟨⟨m, reached⟩, fun _ _ _ at_ records => crossed_upper at_ records⟩
  | cons call rest ih =>
    intro m reached
    obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
    exact ⟨⟨⟨m, reached⟩, fun _ _ _ at_ records => crossed_upper at_ records⟩, ih there⟩

/-- **`Crossed.upper` for the running stack.** A network the public constructor made, any trace of
public calls from it: at every state of the trace, what IP handed up is what TCP and UDP took. -/
theorem crossed_upper_run {initial final : p.State} (start : PublicNetStart p initial)
    (calls : PublicTrace p initial final) : UpperFrom calls := by
  obtain ⟨m, -, reached⟩ := public_net_constructed_reached start
  exact upper_from calls reached

#print axioms crossed_upper_run

end StackAccept
