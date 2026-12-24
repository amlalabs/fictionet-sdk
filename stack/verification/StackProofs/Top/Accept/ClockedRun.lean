import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.StartClock
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # `Clocked` (row 41 of the whole-stack statement) at every call of every trace

`CallShows.clock` is `Clocked g step`: after a poll the step's time is the later of the ledger's
time and the time asked, and after any other call it is the ledger's time. Here it is said of the
running stack: for a network the public constructor made, at every call of every trace of public
calls, for every step the call shows (`StepOf`), and for every ledger the replay can have reached.

The ledger's time is never chosen: `Replay.nil` starts it at the settings' `started`, and
`Program.after` sets it to the step's time whatever the call told (`told`), the records and TCP's
clock are. So `ClockedFrom` lets all of those be anything. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- `Clocked` holds at every call of the trace from the ledger `g`: for every step the call shows,
and then from every ledger `Program.after` can give for that step. -/
def ClockedFrom (o : Offsets) (s : Settings) :
    {before after : p.State} → PublicTrace p before after → Program → Prop
  | _, _, .nil _, _ => True
  | _, _, @PublicTrace.cons _ _ _ _ call rest, g =>
    ∀ step, StepOf call step → Clocked g step ∧
      ∀ (told : Program) (r more : Records) (tcpNow : Nat),
        ClockedFrom o s rest (told.after o s step r more tcpNow)

/-- From a reached state whose interface clock is the ledger's time. -/
theorem clocked_from (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {g : Program}, PublicReached p before m → g.now = before.ifaceState.now.micros.val →
      ClockedFrom o s calls g := by
  induction calls with
  | nil state => intro m g _ _; trivial
  | cons call rest ih =>
    intro m g reached knew step shown
    refine ⟨clocked reached call shown knew, fun told r more tcpNow => ?_⟩
    obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
    exact ih there shown.clock_after

/-- **Row 41 for the running stack.** A network the public constructor made, any settings it was made
as asked with, any trace of public calls from it: `Clocked` at every call, from the ledger of
`Replay.nil` at those settings. `made_as_asked` gives such settings for every start. -/
theorem clocked_run {o : Offsets} {initial final : p.State} {start : PublicNetStart p initial} {s : Settings}
    (asked : MadeAsAsked o start s) (calls : PublicTrace p initial final) :
    ClockedFrom o s calls { limit := s.receiveLimit, now := s.started } :=
  let ⟨_, _, reached⟩ := public_net_constructed_reached start
  clocked_from o s calls reached asked.clock.symm

#print axioms clocked_run

end StackAcceptJoin
