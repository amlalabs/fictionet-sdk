import FictionetStack.Groups.Stack_receive_limit
import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollPublicWakeReads

/-! # The receive limit after the wake reads

`poll_at` and `poll_delay` return the interface they were given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `pollAt` keeps the receive limit Link holds. -/
theorem PublicCall.pollAt_limit {timestamp : time.Instant} {answer : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  congrArg (fun i : p.Iface => Stack.receive_limit p.link.mem p.ip.mem i.stack) (PollAtRead.of_run ran).2

/-- `pollDelay` keeps the receive limit Link holds. -/
theorem PublicCall.pollDelay_limit {timestamp : time.Instant} {answer : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.link.mem p.ip.mem p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    Stack.receive_limit p.link.mem p.ip.mem next.stack = Stack.receive_limit p.link.mem p.ip.mem before.ifaceState.stack :=
  congrArg (fun i : p.Iface => Stack.receive_limit p.link.mem p.ip.mem i.stack) (PollDelayRead.of_run ran).2

end StackGlue.Poll
