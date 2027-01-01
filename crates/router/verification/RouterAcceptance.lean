import RouterAcceptance.Contained
import RouterAcceptance.Given
import RouterAcceptance.Native
import RouterProofs.Top.FinalAnswers
import RouterAcceptance.Planted.Back
import RouterAcceptance.Planted.Conflicts
import RouterAcceptance.Planted.ConflictFilter
import RouterAcceptance.Planted.ConflictRefused
import RouterAcceptance.Planted.Damaged
import RouterAcceptance.Planted.Floods
import RouterAcceptance.Planted.Good
import RouterAcceptance.Planted.Hangs
import RouterAcceptance.Planted.Late
import RouterAcceptance.Planted.Leaks
import RouterAcceptance.Planted.Waits

/-! # What is proved of the router

`Answers` is proved here of the translated router via `router_answers`: for every device, every rule, and every
container that satisfies `Keeps` (arrays and `Vec`s), every call returns after a bounded number of steps
and the router comes to rest. Borrowed slices (`room::borrowed`), a function as a rule (`rules::function`),
and any device other than the Lean-written `wire` device in `RouterAcceptance.Given` are not shown to meet
the premises.

`Contained` (nothing goes out but what came in and its routes and its rule send there, and messages of the router's
own about it) is defined in `RouterAcceptance.Contained` and checked against planted wrong routers in
`RouterAcceptance.Planted.*`. It is proved of the translated router, for the same containers, in
`RouterProofs.Contained.Top.router_contained`. -/

open Aeneas.Std fictionet_router fictionet_router.interface

set_option autoImplicit false

namespace RouterAccept

variable {D R Ports Routes Slots : Type} {MTU : Usize} {portRoom : room.Room Ports (Port (Recorded D))}
  {routeRoom : room.Room Routes RouteBy} {slotRoom : room.Room Slots (memory.Slot MTU)}
  {portsIn : Ports → List (Port (Recorded D))} {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}

/-- With devices and a rule whose calls return, every call of the router does, and it comes to rest. -/
theorem router_answers {driver : fictionet_stack.device.Device D} {rule : rules.Rule R} (slots : Slots)
    (working : Working driver) (replying : Replying rule)
    (ports : Keeps portRoom portsIn) (routes : Keeps routeRoom routesIn) (places : Keeps slotRoom slotsIn) :
    Answers (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
      (stepsOf (slotsIn slots).length MTU.val) (routeStepsOf (slotsIn slots).length MTU.val)
      (roundsOf (slotsIn slots).length) :=
  RouterProofs.Top.router_answers slots working replying ports routes places

end RouterAccept
