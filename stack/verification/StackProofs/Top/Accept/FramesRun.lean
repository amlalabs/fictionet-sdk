import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Accept.LimitKept
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderJoin
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollNetTraceStartReached

/-! # `CallShows.frames` of the whole-stack statement at every call of every trace

The clause (Acceptance/WholeStack.lean): the frames Link counts in what the call added are the frames
the step read, but for those past the receive limit the program knows, and then the frames it wrote.
Here it is said of the running stack: for a network made as asked and every trace of public calls
from it, at every call, for the step of the call's run (`RunStepOf`) and the ledger the replay has
before the call.

What the call added is `recordsSeen seen items`, with `seen` what a step of the trace theorem's law
for the call showed, with its device calls (`PublicCall.Ordered`). The seen is the law's: the clause
is proved for EVERY such step from every model the state is reached at, and the law has one
(`PublicCall.ordered`), so it does not matter which one the records of the whole statement name.

The ledger's limit is never chosen: `Replay.nil` starts it at the settings' limit, and every arm of
`Tells` and `Program.after` fix it (`LimitHeld.step`). So `FramesFrom` lets the records the ledger
goes on with be anything. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The clause at every call of the trace from the ledger `g`: the law has a step for the call, and
for the step of the run the clause holds of what every step of the law showed; then the same from
every ledger a `Tells` and `Program.after` can give for that step. -/
def FramesFrom (o : Offsets) (s : Settings) : {before after : p.State} → PublicTrace p before after → Program → Prop
  | _, _, .nil _, _ => True
  | before, _, .cons call rest, g =>
    (∃ m next seen entries calls, PublicReached p before m ∧ call.Ordered m next seen entries calls) ∧
      ∀ step, RunStepOf call step →
        (∀ (m next : PublicModel p) (seen : List (PublicObservation p)) (entries : List (PublicDeviceEntry p.D))
            (calls : List (PublicDeviceCall p.D)) (items : List UdpItem),
            PublicReached p before m → call.Ordered m next seen entries calls →
            framesPassed (recordsSeen seen items).linkEvents =
              (step.read.filter (·.length ≤ g.limit.val)).map .came ++ step.wrote.map .went) ∧
          ∀ (told : Program) (r r' more : Records) (tcpNow : Nat), Tells o s r more g told step →
            FramesFrom o s rest (told.after o s step r' more tcpNow)

/-- From a reached state whose receive limit the ledger knows. -/
theorem frames_from (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {g : Program}, PublicReached p before m → LimitHeld before g → FramesFrom o s calls g := by
  induction calls with
  | nil state => intro m g _ _; trivial
  | cons call rest ih =>
    intro m g reached held
    obtain ⟨next, seen, entries, calls, ordered, there⟩ :=
      call.ordered reached fun _ => public_call_steps call reached
    refine ⟨⟨m, next, seen, entries, calls, reached, ordered⟩, fun step ran => ⟨?_, ?_⟩⟩
    · intro m' next' seen' entries' calls' items _ ordered'
      exact run_frames ordered' held ran items
    · intro told r r' more tcpNow tells
      exact ih there (LimitHeld.step reached held ran.shown tells)

/-- **`CallShows.frames` for the running stack.** A network the public constructor made as asked
with the settings `s`, any trace of public calls from it: the clause at every call, from the ledger
of `Replay.nil`. The seen is the law's. -/
theorem frames_run {initial final : p.State} {o : Offsets} {start : PublicNetStart p initial} {s : Settings}
    (made : MadeAsAsked o start s) (calls : PublicTrace p initial final) :
    FramesFrom o s calls { limit := s.receiveLimit, now := s.started } := by
  obtain ⟨m, model, reached⟩ := public_net_constructed_reached start
  exact frames_from o s calls reached (LimitHeld.start made model)

#print axioms frames_run

end StackAccept
