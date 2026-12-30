import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerRefusal
import StackWork.Loops.InsideDeliver

/-! # The sockets refuse no more than they are handed

So the bounds on the work of a packet that stays inside hold for the stack's own sockets. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace fictionet_stack.Counted

variable {TM UM TE UE B G C O U P D A : Type}
variable (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)

theorem sockets_refuse_no_more : RefusesNoMore (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) := by
  intro _ _ _ _ _ run
  rcases StackGlue.Poll.socket_arrive_refusal_holds tcp udp run with rfl | ⟨_, _, rfl, rfl⟩ <;> exact le_rfl

end fictionet_stack.Counted
