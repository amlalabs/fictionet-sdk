import StackProofs.Top.Glue.PollRefusedTurn

/-! # The device calls of a run

A native run is the same run over the recording device, and adds the entries of its calls to the list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

/-- A native run from `dev` to `next` at the time `now`, over the recording device.
`again before after` is the same run with these lists beside the device. It adds the same
entries whatever the list was. -/
def PublicRecordedRun (driver : device.Device D) (now : fictionet_core.Time) (dev next : D)
    (again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop) : Prop :=
  ∃ entries calls, PublicDeviceOrder driver dev entries calls next ∧ (∀ call ∈ calls, call.now = now) ∧
    ∀ l, again l (l ++ entries)

theorem PublicRecordedRun.still {dev : D} {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (same : ∀ l, again l l) : PublicRecordedRun driver now dev dev again :=
  ⟨[], [], .done _, fun _ here => (nomatch here), fun l => by rw [List.append_nil]; exact same l⟩

theorem PublicRecordedRun.imp {dev next : D}
    {again other : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicRecordedRun driver now dev next again) (so : ∀ a b, again a b → other a b) :
    PublicRecordedRun driver now dev next other := by
  obtain ⟨entries, calls, order, times, all⟩ := run
  exact ⟨entries, calls, order, times, fun l => so _ _ (all l)⟩

/-- One run after the other. -/
theorem PublicRecordedRun.then {a b c : D}
    {first second whole : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (one : PublicRecordedRun driver now a b first) (two : PublicRecordedRun driver now b c second)
    (join : ∀ x y z, first x y → second y z → whole x z) : PublicRecordedRun driver now a c whole := by
  obtain ⟨entries, calls, order, times, all⟩ := one
  obtain ⟨more, next, order', times', all'⟩ := two
  refine ⟨entries ++ more, calls ++ next, order.append order', fun call here => ?_, fun l => ?_⟩
  · exact (List.mem_append.mp here).elim (times call) (times' call)
  · rw [← List.append_assoc]; exact join _ _ _ (all l) (all' _)

/-- A run whose answers are known is a run. -/
theorem PublicAnsweredRun.recorded {dev next : D} {noFull : Prop}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicAnsweredRun driver now dev next noFull again) : PublicRecordedRun driver now dev next again :=
  let ⟨entries, calls, order, times, _, _, all⟩ := run
  ⟨entries, calls, order, times, all⟩

theorem PublicTurnAnswered.recorded {dev next : D} {went : iface.Went} {held : Prop}
    {again : List (PublicDeviceEntry D) → List (PublicDeviceEntry D) → Prop}
    (run : PublicTurnAnswered driver now dev next went held again) : PublicRecordedRun driver now dev next again :=
  let ⟨_, _, _, run⟩ := run
  run.recorded

#print axioms PublicRecordedRun.then

end StackGlue.Poll
