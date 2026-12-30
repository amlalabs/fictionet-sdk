import StackProofs.Top.Glue.InsideRest

/-! # IP reads its routes at the clock of the stack -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop (RestAt)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- `IpLayerTop.RoutesAt` at the clock of the stack, which is not the last one. -/
def IpRoutesNow {im : IpMemory} (s : stackOn! lm im) : Prop :=
  s.last_now.val < U64.max ∧ IpLayerTop.RoutesAt (ipMem im) s.ip s.last_now

theorem IpRest.routesNow {im : IpMemory} {s : stackOn! lm im} (rest : IpRest s) : IpRoutesNow s := ⟨RestAt.small rest, rest.routes⟩

end StackGlue.Poll
