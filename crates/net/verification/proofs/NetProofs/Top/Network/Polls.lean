import NetProofs.Acceptance.NetworkCalls
import NetProofs.Top.Calls.Poll
import NetProofs.Top.Calls.PollParts

/-! # The polls of a network are the stack's

`PollsMeet` for the calls that run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetCalls

set_option autoImplicit false

namespace NetAccept

theorem polls_meet : PollsMeet nativeNetwork where
  poll _ n now dev := poll_eq n now dev
  pollIngressSingle _ n now dev := poll_ingress_single_eq n now dev
  pollEgress _ n now dev := poll_egress_eq n now dev
  pollAt _ n now := poll_at_eq n now
  pollDelay _ n now := poll_delay_eq n now

#print axioms polls_meet

end NetAccept
