import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage

/-! # The receive limit after `learn_neighbour4`

The call writes Link's ARP table, its used count, its hint and its next work, notes when Link is next due,
tells IP that it may send, and writes no other field of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `learnNeighbour4` keeps the receive limit Link holds. -/
theorem PublicCall.learnNeighbour4_limit {address : U32} {link : Std.Array U8 6#usize} {next : Stack p.R p.MB}
    {told : p.Sockets}
    (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      before.ifaceState.stack before.sockets address link = ok (next, told)) :
    next.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
  have kept := congrArg (fun s : Stack p.R p.MB => s.link.receive_limit) (stack_learn_neighbour4_frame ran)
  exact kept

#print axioms PublicCall.learnNeighbour4_limit

end StackGlue.Poll
