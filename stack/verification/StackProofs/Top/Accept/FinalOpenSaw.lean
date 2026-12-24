import StackProofs.Top.Accept.FinalStands

/-! # OPEN: the step of the model that the native code of a call made

NOT PROVED. Both are asked of the join from the model the step laws give to the records of the run.

`call_saw`: `PublicCall.Saw` has a case only for the calls that call no layer, `setReceiveLimit` and
`tcpConsume`. For every other call it has none, so this is false as `Saw` stands and waits for its
cases. It also asks that the step `Saw` names is the one the device order is read from (`Ordered`) and
the one whose settings on the logs of IP and Link are named (`LowerShown`): `PublicCall.ordered` and
`PublicCall.lower_shown` each give a step of their own.

`call_items`: the items of what UDP logged in one call. The whole log of a reached model has items
(`UdpItemsOf.of_crossing`); that the part of one call has them is stated nowhere. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

theorem call_saw {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (call : PublicCall p before after) :
    ∃ next seen entries calls, call.Saw m next seen ∧ call.Ordered m next seen entries calls ∧
      call.LowerShown seen ∧ PublicReached p after next := sorry

theorem call_items {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} (reached : PublicReached p before m) (saw : call.Saw m next seen)
    (valid : call.Valid p m next seen) (there : PublicReached p after next) :
    ∃ items, UdpItemsOf (PublicObservation.udps seen) items := sorry

end StackAccept.FinalOpen
