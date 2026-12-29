import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_receive_limit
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
theorem PublicCall.learnNeighbour4_limit {address : U32} {link : Std.Array U8 6#usize} {next : stackOn! p.link p.R p.MB}
    {told : p.Sockets}
    (ran : Stack.learn_neighbour4 p.link.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
      before.ifaceState.stack before.sockets address link = ok (next, told)) :
    Stack.receive_limit p.link.mem next = Stack.receive_limit p.link.mem before.ifaceState.stack := by
  have kept := congrArg (fun s : stackOn! p.link p.R p.MB => Stack.receive_limit p.link.mem s) (stack_learn_neighbour4_frame ran)
  exact kept

end StackGlue.Poll
