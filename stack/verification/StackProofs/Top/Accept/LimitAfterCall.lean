import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollLimitKeptPolls
import StackProofs.Top.Glue.PollNetTraceLimitAfterWake
import StackProofs.Top.Glue.PollNetTraceLimitAfterLists
import StackProofs.Top.Glue.PollNetTraceLimitAfterAnyIp
import StackProofs.Top.Glue.PollNetTraceLimitAfterGroups
import StackProofs.Top.Glue.PollNetTraceLimitAfterTimeout
import StackProofs.Top.Glue.PollNetTraceLimitAfterHardware
import StackProofs.Top.Glue.PollNetTraceLimitAfterLearn

/-! # The receive limit Link holds after a public call

After `set_receive_limit` it is the limit asked; after every other call it is the one before.

The polls and the calls that set the interface keep it by the trace theorem's own walk of each call
(`PollLimitKeptPolls.lean`, `PollNetTraceLimitAfter*.lean`); the other calls return the stack they were given.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- **The receive limit Link holds after a public call.** -/
theorem PublicCall.limit_after {before after : p.State} {m : PublicModel p}
    (call : PublicCall p before after) (reached : PublicReached p before m) :
    after.ifaceState.stack.link.receive_limit =
      (match shownBy call with
        | .receiveLimit limit => limit
        | _ => before.ifaceState.stack.link.receive_limit) := by
  cases call
  case poll ran => exact PublicCall.poll_limit reached ran
  case pollEgress ran => exact PublicCall.pollEgress_limit reached ran
  case pollIngressSingle ran => exact PublicCall.pollIngressSingle_limit reached ran
  case pollMaintenance ran => exact PublicCall.pollMaintenance_limit reached ran
  case pollAt ran => exact PublicCall.pollAt_limit ran
  case pollDelay ran => exact PublicCall.pollDelay_limit ran
  case setIpAddrs ran => exact PublicCall.setIpAddrs_limit (StackEffect.set_ip_addrs_ran ran).1
  case setRoutes ran => exact PublicCall.setRoutes_limit ran
  case setAnyIp ran => exact PublicCall.setAnyIp_limit (StackEffect.set_any_ip_ran ran).1
  case joinGroup4 ran => exact PublicCall.joinGroup4_limit reached ran
  case joinGroup6 ran => exact PublicCall.joinGroup6_limit reached ran
  case leaveGroup4 ran => exact PublicCall.leaveGroup4_limit reached ran
  case leaveGroup6 ran => exact PublicCall.leaveGroup6_limit reached ran
  case setReceiveLimit limit next ran =>
    have same : _ = next :=
      Library.ok_inj ((StackEffect.set_receive_limit_eq before.ifaceState.stack limit).symm.trans ran)
    exact (congrArg (fun s : Stack p.R p.MB => s.link.receive_limit) same).symm
  case setReassemblyTimeout ran => exact PublicCall.setReassemblyTimeout_limit ran
  case setHardwareAddr ran => exact PublicCall.setHardwareAddr_limit reached ran
  case learnNeighbour4 ran => exact PublicCall.learnNeighbour4_limit ran
  all_goals rfl

#print axioms PublicCall.limit_after

end StackAccept
