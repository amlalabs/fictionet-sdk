import StackProofs.Top.Glue.PollNetTraceProfile
import StackProofs.Top.Glue.PollPublicWakeReads

/-! # The receive limit after the wake reads

`poll_at` and `poll_delay` return the interface they were given. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `pollAt` keeps the receive limit Link holds. -/
theorem PublicCall.pollAt_limit {timestamp : time.Instant} {answer : Option time.Instant} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_at p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  congrArg (fun i : p.Iface => i.stack.link.receive_limit) (PollAtRead.of_run ran).2

/-- `pollDelay` keeps the receive limit Link holds. -/
theorem PublicCall.pollDelay_limit {timestamp : time.Instant} {answer : Option time.Duration} {next : p.Iface}
    (ran : iface.InterfaceOf.poll_delay p.tcp p.udp before.ifaceState timestamp before.sockets = ok (answer, next)) :
    next.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit :=
  congrArg (fun i : p.Iface => i.stack.link.receive_limit) (PollDelayRead.of_run ran).2

#print axioms PublicCall.pollAt_limit
#print axioms PublicCall.pollDelay_limit

end StackGlue.Poll
