import StackProofs.Top.Accept.CarriedRead
import StackProofs.Top.Accept.FramesRun
import StackProofs.Top.Accept.MediumMade
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # `CallShows.carried` of the whole-stack statement at every call of every trace

The clause (Acceptance/WholeStack.lean): each packet Link took in the call is in a frame of its own
among the frames the step wrote, in order, after the header of the medium. Here for a network made
as asked and every trace of public calls from it, at every call, for the step of the call's run
(`RunStepOf`) and what a step of the trace theorem's law for the call showed (`recordsSeen seen
items`, as in `frames_run`). Nothing is assumed.

Link's rules are kept at every reached state (`PublicReached.crossed`), before the call and after
it, and the rules put each packet they take in a frame (`carried_of_kept`). The frames handed down
are the frames the step wrote by `CallShows.frames` (`run_frames`). The settings of Link say "IP
alone" exactly on the medium IP (`PublicReached.bareIp`), and the medium of a network just made is
the one the settings name (`medium_made`).

The run is a `PublicTrace`. All that is said of a call is in `run_carried`; `carried_from` only
goes along the trace. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The medium of the settings is the one the stack holds. -/
def MediumHeld (state : p.State) (s : Settings) : Prop :=
  state.ifaceState.stack.link.medium = s.medium

/-- A call leaves the medium as it was. -/
theorem MediumHeld.step {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {s : Settings} (reached : PublicReached p before m)
    (valid : call.Valid p m next seen) (there : PublicReached p after next) (held : MediumHeld before s) :
    MediumHeld after s := by
  unfold MediumHeld at held ⊢
  rw [there.lower.medium, valid.follows.base, ← reached.lower.medium]
  exact held

/-- **`CallShows.carried`** for a call of the trace: the step of its run, and the records the
stack's step for the call added. -/
theorem run_carried {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    (reached : PublicReached p before m) (ordered : call.Ordered m next seen entries calls)
    (there : PublicReached p after next) {s : Settings} (medium : MediumHeld before s) {g : Program}
    (limit : LimitHeld before g) {step : Step} (ran : RunStepOf call step) (items : List UdpItem) :
    ∃ carriers, List.Sublist carriers step.wrote ∧
      List.Forall₂ (fun packet frame => packet <+: packetIn s.medium frame)
        (packetsTaken (recordsSeen seen items).linkEvents) carriers := by
  have same : m.base.medium = s.medium := reached.lower.medium.symm.trans medium
  have bare := reached.bareIp
  rw [same] at bare
  have before_ := reached.crossed.lower.lower
  have after_ := there.crossed.lower.lower
  rw [ordered.valid.follows.base, ordered.valid.follows.linkLog, ordered.valid.follows.linkEvents] at after_
  rw [m.base.linkRfc] at before_ after_
  exact carried_of_kept bare before_ after_ (wrote_of_frames (run_frames ordered limit ran items))

/-- The clause at every call of the trace from the ledger `g`, in the shape of `FramesFrom`: the law
has a step for the call, and for the step of the run the clause holds of what every step of the law
showed that ends at a reached state. -/
def CarriedFrom (o : Offsets) (s : Settings) : {before after : p.State} → PublicTrace p before after → Program → Prop
  | _, _, .nil _, _ => True
  | before, _, .cons (middle := mid) call rest, g =>
    (∃ m next seen entries calls, PublicReached p before m ∧ call.Ordered m next seen entries calls ∧
        PublicReached p mid next) ∧
      ∀ step, RunStepOf call step →
        (∀ (m next : PublicModel p) (seen : List (PublicObservation p)) (entries : List (PublicDeviceEntry p.D))
            (calls : List (PublicDeviceCall p.D)) (items : List UdpItem),
            PublicReached p before m → call.Ordered m next seen entries calls → PublicReached p mid next →
            ∃ carriers, List.Sublist carriers step.wrote ∧
              List.Forall₂ (fun packet frame => packet <+: packetIn s.medium frame)
                (packetsTaken (recordsSeen seen items).linkEvents) carriers) ∧
          ∀ (told : Program) (r r' more : Records) (tcpNow : Nat), Tells o s r more g told step →
            CarriedFrom o s rest (told.after o s step r' more tcpNow)

/-- From a reached state whose medium the settings name and whose receive limit the ledger knows. -/
theorem carried_from (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {g : Program}, PublicReached p before m → MediumHeld before s → LimitHeld before g →
      CarriedFrom o s calls g := by
  induction calls with
  | nil state => intro m g _ _ _; trivial
  | cons call rest ih =>
    intro m g reached medium held
    obtain ⟨next, seen, entries, calls, ordered, there⟩ :=
      call.ordered reached fun _ => public_call_steps call reached
    refine ⟨⟨m, next, seen, entries, calls, reached, ordered, there⟩, fun step ran => ⟨?_, ?_⟩⟩
    · intro m' next' seen' entries' calls' items reached' ordered' there'
      exact run_carried reached' ordered' there' medium held ran items
    · intro told r r' more tcpNow tells
      exact ih there (medium.step reached ordered.valid there) (LimitHeld.step reached held ran.shown tells)

/-- **`CallShows.carried` for the running stack.** A network the public constructor made as asked
with the settings `s`, any trace of public calls from it: the clause at every call, from the ledger
of `Replay.nil`. -/
theorem carried_run {initial final : p.State} {o : Offsets} {start : PublicNetStart p initial} {s : Settings}
    (made : MadeAsAsked o start s) (calls : PublicTrace p initial final) :
    CarriedFrom o s calls { limit := s.receiveLimit, now := s.started } := by
  obtain ⟨m, model, reached⟩ := public_net_constructed_reached start
  exact carried_from o s calls reached (medium_made _ _ _ _ _ made model) (LimitHeld.start made model)

#print axioms run_carried
#print axioms carried_from
#print axioms carried_run

end StackAccept
