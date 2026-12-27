import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome

/-! # `SocketSet.remove_udp` is the close of the UDP sockets -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `remove_udp` gives the answer and the UDP sockets of `close`, and leaves the rest of the set. -/
theorem socketSet_remove_udp_closes
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : Sockets} {h : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_udp tcp udp before h = ok (answer, after)) :
    sockets.udp_calls.UdpSockets.close udp before.udp h = ok (answer, after.udp) ∧
      after = { before with udp := after.udp } := by
  unfold sockets.SocketSet.remove_udp at run
  obtain ⟨⟨_, us⟩, close, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
  exact ⟨close, rfl⟩

#print axioms socketSet_remove_udp_closes

end StackGlue.Poll
