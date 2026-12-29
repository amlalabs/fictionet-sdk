import FictionetStack.Groups.Stack_receive_limit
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
    {answer : Bool} {next : stackOn! p.link p.ip} (ran : call.run before.ifaceState.stack = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack := by
  have live := reached.lower.lower.ip
  have kept := ipNativeUnified_group_kept (before := before.ifaceState.stack) live ran
  unfold MulticastKept at kept
  have same := congrArg (fun s : stackOn! p.link p.ip => Stack.receive_limit p.link.mem p.ip.mem s) kept
  exact same

/-- `joinGroup4` keeps the receive limit Link holds. -/
theorem PublicCall.joinGroup4_limit (reached : PublicReached p before model) {group : U32} {answer : Bool}
    {next : stackOn! p.link p.ip} (ran : Stack.join_group4 p.link.mem p.ip.mem before.ifaceState.stack group = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  MulticastCall.run_limit reached (call := .join4 group) ran

/-- `joinGroup6` keeps the receive limit Link holds. -/
theorem PublicCall.joinGroup6_limit (reached : PublicReached p before model) {group : U128} {answer : Bool}
    {next : stackOn! p.link p.ip} (ran : Stack.join_group6 p.link.mem p.ip.mem before.ifaceState.stack group = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  MulticastCall.run_limit reached (call := .join6 group) ran

/-- `leaveGroup4` keeps the receive limit Link holds. -/
theorem PublicCall.leaveGroup4_limit (reached : PublicReached p before model) {group : U32} {answer : Bool}
    {next : stackOn! p.link p.ip} (ran : Stack.leave_group4 p.link.mem p.ip.mem before.ifaceState.stack group = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  MulticastCall.run_limit reached (call := .leave4 group) ran

/-- `leaveGroup6` keeps the receive limit Link holds. -/
theorem PublicCall.leaveGroup6_limit (reached : PublicReached p before model) {group : U128} {answer : Bool}
    {next : stackOn! p.link p.ip} (ran : Stack.leave_group6 p.link.mem p.ip.mem before.ifaceState.stack group = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  MulticastCall.run_limit reached (call := .leave6 group) ran

end StackGlue.Poll
