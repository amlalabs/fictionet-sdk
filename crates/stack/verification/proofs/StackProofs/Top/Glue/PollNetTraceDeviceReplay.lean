import StackProofs.Top.Glue.PollNetTraceDeviceReplayCall

/-! # The device calls of a whole trace

`PublicDeviceReplay` follows the same trace, models and observations as `PublicReplay`,
with the device calls of each public call beside them. It holds for every `PublicReplay`.
Its whole list runs from the device at the start of the trace to the one at its end, and
shows every frame that crossed: those read, those past the receive limit, and those
written, on Ethernet and on bare IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `Holds` is what is kept of the state, the model and the observations of each call. -/
inductive PublicDeviceReplay (p : PublicProfile)
    (Holds : p.State → PublicModel p → List (PublicObservation p) → Prop) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → PublicModel p →
    List (PublicObservation p) → List (PublicDeviceCall p.D) → Prop where
  | nil (state : p.State) (model : PublicModel p) : PublicDeviceReplay p Holds (.nil state) model model [] []
  | cons {before middle after : p.State} {call : PublicCall p before middle} {rest : PublicTrace p middle after}
      {start next final : PublicModel p} {head tail : List (PublicObservation p)}
      {calls more : List (PublicDeviceCall p.D)} (step : call.Valid p start next head)
      (receipt : call.DeviceReceipt head calls) (holds : Holds middle next head)
      (continued : PublicDeviceReplay p Holds rest next final tail more) :
      PublicDeviceReplay p Holds (.cons call rest) start final (head ++ tail) (calls ++ more)

variable {p : PublicProfile} {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
variable {initial final : p.State} {trace : PublicTrace p initial final} {start last : PublicModel p}
variable {seen : List (PublicObservation p)} {calls : List (PublicDeviceCall p.D)}

theorem PublicDeviceReplay.replay (device : PublicDeviceReplay p Holds trace start last seen calls) :
    PublicReplay p trace start last seen := by
  induction device with
  | nil state model => exact .nil state model
  | cons step _ _ _ ih => exact .cons step ih

theorem PublicDeviceReplay.shown (device : PublicDeviceReplay p Holds trace start last seen calls) :
    calls.filterMap PublicDeviceCall.frame = PublicObservation.physical seen := by
  induction device with
  | nil => rfl
  | cons _ receipt _ _ ih => rw [List.filterMap_append, receipt.shown, ih, PublicObservation.physical_append]

#print axioms PublicDeviceReplay.replay
#print axioms PublicDeviceReplay.shown
end StackGlue.Poll
