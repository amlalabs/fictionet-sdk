import StackProofs.Top.Glue.PollNetTraceCall
import StackProofs.Top.Glue.PollNetTraceIpOnePoll

/-! # The steps of a public call that can call IP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The steps of the call that can call IP, in the order the native code took them, each with
the calls of IP it made. For a poll they follow its own native run from its first call to its
last, and no step is left out. A setter of the stack is one call of IP, at the stack's last
clock. Any other call has none, so IP is then the very same. -/
def PublicCall.IpSteps {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (steps : List (IpStepMade p.R p.MB p.UdpTurn)) : Prop :=
  let own (op : IpOp) : List (IpStepMade p.R p.MB p.UdpTurn) :=
    [⟨.own, [stackCall op before.ifaceState.stack after.ifaceState.stack]⟩]
  match call with
  | .poll timestamp _ _ _ => PollSteps p before timestamp steps
  | .pollEgress timestamp _ _ _ => PollEgressSteps p before timestamp steps
  | .pollIngressSingle timestamp _ _ _ => PollIngressSingleSteps p before timestamp steps
  | .pollMaintenance timestamp _ _ => PollMaintenanceSteps p before.ifaceState timestamp steps
  | .configure addressing answer .. => steps = own (.configure addressing.v4 addressing.n4 addressing.v6 addressing.n6
      addressing.routing answer)
  | .setAnyIp on .. => steps = own (.setAnyIp on)
  | .setReassemblyTimeout ms .. => steps = own (.setReassembly ms)
  | .joinGroup4 group answer .. => steps = own (.join4 group answer)
  | .joinGroup6 group answer .. => steps = own (.join6 group answer)
  | .leaveGroup4 group answer .. => steps = own (.leave4 group answer)
  | .leaveGroup6 group answer .. => steps = own (.leave6 group answer)
  | _ => steps = []

/-- **A public call has one list of steps.** It is fixed by the state before the call and what
the call holds: no second list, with a call fewer, more, elsewhere or under another step. -/
theorem PublicCall.IpSteps.one {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {a b : List (IpStepMade p.R p.MB p.UdpTurn)} (x : call.IpSteps a) (y : call.IpSteps b) : a = b := by
  cases call with
  | poll => exact PollSteps.one x y
  | pollEgress => exact PollEgressSteps.one x y
  | pollIngressSingle => exact PollIngressSingleSteps.one x y
  | pollMaintenance => exact PollMaintenanceSteps.one x y
  | _ => exact Eq.trans x (Eq.symm y)

#print axioms PublicCall.IpSteps.one

end StackGlue.Poll
