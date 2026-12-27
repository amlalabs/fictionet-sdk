import StackProofs.Lemmas.TookMem
import StackProofs.Top.Accept.CarriedRead
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # Link has no frame as refused by the device

The stack never tells Link that the device refused a frame: it asks the device for room before Link makes
one. The trace theorem says so of each call (`PublicCall.Valid.frames`): Link counts what the device events
show, and those have no refusal. So no event of the call takes a refusal from below (`run_not_refused`), and none is
a refused frame of Link's own (`run_refusedOwn`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- In a call Link is told of no refusal by the device. -/
theorem not_told_refused {seen : List (PublicObservation p)}
    (frames : linkDeviceFrames (PublicObservation.links seen) = PublicObservation.deviceLinkFrames seen)
    (why : fictionet_interface_datagrams.SendRefusal) : .unsent why ∉ PublicObservation.links seen := by
  intro here
  have counted : LinkDeviceFrame.refused ∈ PublicObservation.deviceLinkFrames seen :=
    frames ▸ List.mem_filterMap.mpr ⟨_, here, rfl⟩
  obtain ⟨o, _, shows⟩ := List.mem_filterMap.mp counted
  cases o <;> simp at shows

/-- **No event of a call takes a refusal of the device**, whatever the device refused. -/
theorem run_not_refused {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (reached : PublicReached p before m) (valid : call.Valid p m next seen)
    (there : PublicReached p after next) {e : LinkConfigEv} (step : e ∈ PublicObservation.linkSteps seen)
    (why : StackBoundary.SendRefusal) : .deviceRefused why ∉ (linkConfigRfc m.base.linkCfg).below e := by
  intro takes
  have before_ := reached.crossed.lower.lower.below
  have after_ := there.crossed.lower.lower.below
  rw [valid.follows.base, valid.follows.linkLog, valid.follows.linkEvents, List.flatMap_append, tookBelow_append,
    List.nil_append, before_] at after_
  have took := List.append_cancel_left after_
  rw [m.base.linkRfc] at took
  rcases mem_tookBelow (took ▸ List.mem_flatMap.mpr ⟨_, step, takes⟩) with ⟨x, came_, _, is⟩ | ⟨_, no | no | no⟩
  · cases x with
    | never told => exact not_told_refused valid.frames told (mem_came_never.mp came_)
    | record => cases is
  all_goals cases no

/-- A call puts no refused frame of Link's own on record. -/
theorem run_refusedOwn {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (reached : PublicReached p before m) (valid : call.Valid p m next seen)
    (there : PublicReached p after next) (items : List UdpItem) (why : StackBoundary.SendRefusal)
    (frame : _root_.Link.Calls.OwnRefused) :
    .rule (.deviceRefusedOwn why frame) ∉ (recordsSeen seen items).linkLog := by
  intro here
  obtain ⟨e, step, is_⟩ := List.mem_map.mp here
  obtain rfl : e = .normal (.deviceRefusedOwn why frame) := by
    cases e with
    | normal ev => cases ev <;> cases is_; rfl
    | _ => cases is_
  exact run_not_refused reached valid there step why (.head _)

end StackAccept
