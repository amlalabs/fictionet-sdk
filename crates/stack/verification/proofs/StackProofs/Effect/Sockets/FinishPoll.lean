import FictionetStack.Groups.sockets_upper_SocketSet_finish_poll
import Library

/-! The end of a poll that takes one frame at most, `finish_poll`: the one place proofs read it. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
  {now : U64}

/-- What the calls of the application left in TCP waits from `now`, and then `finish_egress_poll`. -/
theorem socketSet_finish_poll_iff {changed : Bool} :
    sockets.upper.SocketSet.finish_poll tcp udp ss now = ok (changed, after) ↔
      ∃ host, fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host now = ok host ∧
        sockets.upper.SocketSet.finish_egress_poll tcp udp { ss with tcp := { ss.tcp with host, now } } =
          ok (changed, after) := by
  unfold sockets.upper.SocketSet.finish_poll
  exact ⟨Library.bind_ok_inv, fun ⟨_, waits, sweep⟩ => by rw [waits, Std.bind_ok, sweep]⟩

#print axioms socketSet_finish_poll_iff

end StackEffect
