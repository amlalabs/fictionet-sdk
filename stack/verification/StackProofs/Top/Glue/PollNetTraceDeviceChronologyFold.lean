import StackProofs.Top.Glue.PollNetTraceDeviceReplay
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderJoin

/-! # Every device call of a whole trace, in the order it was made

`PublicOrderedReplay` follows a trace as `PublicReplay` does, with the same models and
observations, and holds for each public call `PublicCall.Ordered`. Its `rows` has one list
for each public call: every native call that call made of the device, with the device
before and after it. A refusal, a buffer too short and a release are there too, also when
the device is the same after them.

The rows are settled by the native code of the trace alone (`PublicTrace.DeviceOrders`).
Put together they are one order of native calls, from the device at the start of the trace
to the one at its end, and the device calls of `PublicDeviceReplay` are those same ones. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `rows` has one list for each call of the trace, in order: the device calls the native
code of that call made. -/
def PublicTrace.DeviceOrders {p : PublicProfile} : {before after : p.State} → PublicTrace p before after →
    List (List (PublicDeviceEntry p.D)) → Prop
  | _, _, .nil _, rows => rows = []
  | _, _, .cons call rest, rows => ∃ entries more, rows = entries :: more ∧ call.DeviceOrder entries ∧
      rest.DeviceOrders more

/-- `Holds` is what is kept of the state, the model and the observations of each call. -/
inductive PublicOrderedReplay (p : PublicProfile)
    (Holds : p.State → PublicModel p → List (PublicObservation p) → Prop) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → PublicModel p →
    List (PublicObservation p) → List (List (PublicDeviceEntry p.D)) → List (PublicDeviceCall p.D) → Prop where
  | nil (state : p.State) (model : PublicModel p) : PublicOrderedReplay p Holds (.nil state) model model [] [] []
  | cons {before middle after : p.State} {call : PublicCall p before middle} {rest : PublicTrace p middle after}
      {start next final : PublicModel p} {head tail : List (PublicObservation p)}
      {entries : List (PublicDeviceEntry p.D)} {rows : List (List (PublicDeviceEntry p.D))}
      {calls more : List (PublicDeviceCall p.D)} (step : call.Ordered start next head entries calls)
      (holds : Holds middle next head) (continued : PublicOrderedReplay p Holds rest next final tail rows more) :
      PublicOrderedReplay p Holds (.cons call rest) start final (head ++ tail) (entries :: rows) (calls ++ more)

variable {p : PublicProfile} {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
variable {initial final : p.State} {trace : PublicTrace p initial final} {start last : PublicModel p}
variable {seen : List (PublicObservation p)} {rows : List (List (PublicDeviceEntry p.D))}
variable {calls : List (PublicDeviceCall p.D)}

/-- One choice of rows for a trace. -/
theorem PublicTrace.DeviceOrders.unique {one two : List (List (PublicDeviceEntry p.D))}
    (first : trace.DeviceOrders one) (second : trace.DeviceOrders two) : one = two := by
  induction trace generalizing one two with
  | nil => exact Eq.trans first (Eq.symm second)
  | cons call rest ih =>
    obtain ⟨_, _, rfl, here, more⟩ := first
    obtain ⟨_, _, rfl, here', more'⟩ := second
    rw [here.unique here', ih more more']

/-- The rows are those of the native code of the trace, call by call. -/
theorem PublicOrderedReplay.orders (ordered : PublicOrderedReplay p Holds trace start last seen rows calls) :
    trace.DeviceOrders rows := by
  induction ordered with
  | nil => rfl
  | cons step _ _ ih => exact ⟨_, _, rfl, step.order, ih⟩

/-- Lane 193's replay: the same models, observations and device calls. -/
theorem PublicOrderedReplay.device (ordered : PublicOrderedReplay p Holds trace start last seen rows calls) :
    PublicDeviceReplay p Holds trace start last seen calls := by
  induction ordered with
  | nil state model => exact .nil state model
  | cons step holds _ ih => exact .cons step.valid step.receipt holds ih

/-- The replay of the trace, with the same models and observations. -/
theorem PublicOrderedReplay.replay (ordered : PublicOrderedReplay p Holds trace start last seen rows calls) :
    PublicReplay p trace start last seen :=
  ordered.device.replay

/-- All rows together: each entry is a native call on the device the one before it left,
from the first device of the trace to the last, and `calls` are the same taken together. -/
theorem PublicOrderedReplay.order (ordered : PublicOrderedReplay p Holds trace start last seen rows calls) :
    PublicDeviceOrder p.driver initial.dev rows.flatten calls final.dev := by
  induction ordered with
  | nil state _ => exact .done state.dev
  | cons step _ _ ih => exact step.native.append ih

/-- Laws for the calls that take no device give the whole trace. -/
theorem public_trace_ordered_replays
    (others : ∀ {before after : p.State} (call : PublicCall p before after) {model : PublicModel p},
      PublicReached p before model → (∀ now, ¬ call.DeviceTime now) → call.Steps model)
    (trace : PublicTrace p initial final) (reached : PublicReached p initial start) :
    ∃ last seen rows calls,
      PublicOrderedReplay p (fun state model _ => PublicReached p state model) trace start last seen rows calls ∧
        PublicReached p final last := by
  induction trace generalizing start with
  | nil state => exact ⟨start, [], [], [], .nil state start, reached⟩
  | cons call _ ih =>
    obtain ⟨_, _, _, _, step, there⟩ := call.ordered reached (others call reached)
    obtain ⟨last, _, _, _, rest, done⟩ := ih there
    exact ⟨last, _, _, _, .cons step there rest, done⟩

#print axioms PublicTrace.DeviceOrders.unique
#print axioms PublicOrderedReplay.orders
#print axioms PublicOrderedReplay.device
#print axioms PublicOrderedReplay.replay
#print axioms PublicOrderedReplay.order
#print axioms public_trace_ordered_replays

end StackGlue.Poll
