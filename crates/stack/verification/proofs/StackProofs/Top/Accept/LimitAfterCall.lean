import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.SocketViewCalls
import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceAddressesGiven
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollLimitKeptPolls
import StackProofs.Top.Glue.PollNetTraceLimitAfterWake
import StackProofs.Top.Glue.PollNetTraceLimitAfterLists
import StackProofs.Top.Glue.PollNetTraceLimitAfterAnyIp
import StackProofs.Top.Glue.PollNetTraceLimitAfterGroups
import StackProofs.Top.Glue.PollNetTraceLimitAfterTimeout
import StackProofs.Top.Glue.PollNetTraceLimitAfterHardware
import StackProofs.Top.Glue.PollNetTraceLimitAfterLearn
import StackProofs.Top.Glue.PollPublicRoutesInstalled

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
    Stack.receive_limit p.link.mem after.ifaceState.stack =
      (match shownBy call with
        | .receiveLimit limit => ok limit
        | _ => Stack.receive_limit p.link.mem before.ifaceState.stack) := by
  cases call
  case poll ran => exact PublicCall.poll_limit reached ran
  case pollEgress ran => exact PublicCall.pollEgress_limit reached ran
  case pollIngressSingle ran => exact PublicCall.pollIngressSingle_limit reached ran
  case pollAt ran => exact PublicCall.pollAt_limit ran
  case pollDelay ran => exact PublicCall.pollDelay_limit ran
  case setIpAddrs ran =>
    obtain ⟨_, gives, ⟨-, rfl, -⟩ | ⟨-, tells⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact PublicCall.setIpAddrs_limit gives
    · obtain ⟨_, there⟩ := reached.given gives
      exact (there.tell_ip_addrs_limit tells).trans (PublicCall.setIpAddrs_limit gives)
  case setRoutes ran => exact PublicCall.setRoutes_limit ran
  case applyRoutes waits ran =>
    exact congrArg ok (interface_configure_unbounded (reached.routes_due_configures (StackEffect.apply_routes_ran waits ran).1)).2
  case setAnyIp ran => exact PublicCall.setAnyIp_limit (StackEffect.set_any_ip_ran ran).1
  case joinGroup4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    exact PublicCall.joinGroup4_limit reached took
  case joinGroup6 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    exact PublicCall.joinGroup6_limit reached took
  case leaveGroup4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    exact PublicCall.leaveGroup4_limit reached took
  case leaveGroup6 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    exact PublicCall.leaveGroup6_limit reached took
  case setReceiveLimit limit _ ran =>
    obtain ⟨next, took, rfl⟩ := StackEffect.interface_set_receive_limit_iff.mp ran
    have same : _ = next :=
      Library.ok_inj ((StackEffect.set_receive_limit_eq before.ifaceState.stack limit).symm.trans took)
    exact (congrArg (fun s : stackOn! p.link p.R p.MB => Stack.receive_limit p.link.mem s) same).symm
  case setReassemblyTimeout ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_reassembly_timeout_iff.mp ran
    exact PublicCall.setReassemblyTimeout_limit took
  case setHardwareAddr ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_set_hardware_addr_iff.mp ran
    exact PublicCall.setHardwareAddr_limit reached took
  case learnNeighbour4 ran =>
    obtain ⟨_, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
    exact PublicCall.learnNeighbour4_limit took
  case connect ran =>
    have kept := congrArg (fun i : p.Iface => Stack.receive_limit p.link.mem i.stack) (StackEffect.tcpSockets_connect_frame
      (StackEffect.tcp_view_connect _ ▸ ran))
    exact kept
  all_goals rfl

end StackAccept
