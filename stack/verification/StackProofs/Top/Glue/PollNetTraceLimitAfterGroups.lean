import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicPollJoinGroups

/-! # The receive limit after the four group calls

At a reached state a group call writes IP's group tables and its ring of owed messages, and no other
field of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

variable {model : PublicModel p}

/-- A group call keeps the receive limit Link holds. -/
theorem MulticastCall.run_limit (reached : PublicReached p before model) {call : IpLayerTop.MulticastCall}
    {answer : Bool} {next : Stack p.R p.MB} (ran : call.run before.ifaceState.stack = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
  have live := reached.lower.lower.ip
  have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) live ran
  unfold MulticastKept at kept
  have same := congrArg (fun s : Stack p.R p.MB => s.link.receive_limit) kept
  exact same

/-- `joinGroup4` keeps the receive limit Link holds. -/
theorem PublicCall.joinGroup4_limit (reached : PublicReached p before model) {group : U32} {answer : Bool}
    {next : Stack p.R p.MB} (ran : Stack.join_group4 before.ifaceState.stack group = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  MulticastCall.run_limit reached (call := .join4 group) ran

/-- `joinGroup6` keeps the receive limit Link holds. -/
theorem PublicCall.joinGroup6_limit (reached : PublicReached p before model) {group : U128} {answer : Bool}
    {next : Stack p.R p.MB} (ran : Stack.join_group6 before.ifaceState.stack group = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  MulticastCall.run_limit reached (call := .join6 group) ran

/-- `leaveGroup4` keeps the receive limit Link holds. -/
theorem PublicCall.leaveGroup4_limit (reached : PublicReached p before model) {group : U32} {answer : Bool}
    {next : Stack p.R p.MB} (ran : Stack.leave_group4 before.ifaceState.stack group = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  MulticastCall.run_limit reached (call := .leave4 group) ran

/-- `leaveGroup6` keeps the receive limit Link holds. -/
theorem PublicCall.leaveGroup6_limit (reached : PublicReached p before model) {group : U128} {answer : Bool}
    {next : Stack p.R p.MB} (ran : Stack.leave_group6 before.ifaceState.stack group = ok (answer, next)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  MulticastCall.run_limit reached (call := .leave6 group) ran

#print axioms PublicCall.joinGroup4_limit
#print axioms PublicCall.joinGroup6_limit
#print axioms PublicCall.leaveGroup4_limit
#print axioms PublicCall.leaveGroup6_limit

end StackGlue.Poll
