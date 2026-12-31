import StackProofs.Top.Accept.CarriedRead
import StackProofs.Top.Accept.LimitHeld
import StackProofs.Top.Accept.RunFrames
import StackProofs.Top.Glue.PollNetTraceLinkBareIp

/-! # `CallShows.carried` of the whole-stack statement

The clause (Acceptance/WholeStack.lean): each packet Link took in the call is in a frame of its own among the frames the step
wrote, in order, after the header of the medium. `run_carried` proves it of a call from a reached state, for the step of the
call's run (`RunStepOf`) and what a step of the trace theorem's law for the call showed (`recordsSeen seen items`).

Link's rules are kept at every reached state (`PublicReached.crossed`), before the call and after it, and the rules put each
packet they take in a frame (`carried_of_kept`). The frames handed down are the frames the step wrote by `CallShows.frames`
(`run_frames`). The settings of Link say "IP alone" exactly on the medium IP (`PublicReached.bareIp`), and a call leaves the
medium as it was (`MediumHeld.step`). -/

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

#print axioms run_carried

end StackAccept
