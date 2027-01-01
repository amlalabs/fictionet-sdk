import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_unblocked
import Library

/-! # The socket set's `unblocked`

TCP's table is marked as having input, TCP is told that it may send, and then UDP. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE UE B G C O U P D A : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
variable {s s' : sockets.SocketSet TM UM TE B G C O UE U P D A}

/-- A run of the socket set's `unblocked`: TCP's `unblocked` on the host, the UDP sockets' `unblock`, the three
marks of TCP's table, and no other field. -/
theorem socket_unblocked_ran (run : sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp s = ok s') :
    ∃ host us,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
        tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp.host = ok host ∧
      sockets.udp.UdpSockets.unblock udp s.udp = ok us ∧
      s' = { s with
        tcp := { s.tcp with due_at := 0#u64, input := true, touched := true, host := host }, udp := us } := by
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨host, clears, run⟩ := Library.bind_ok_inv run
  obtain ⟨us, unblocks, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact ⟨host, us, clears, unblocks, rfl⟩

/-- The UDP sockets' `unblock` tells the layer, or leaves the sockets as they are. -/
theorem udp_unblock_ran {u u' : sockets.udp.UdpSockets UM UE U P D A}
    (run : sockets.udp.UdpSockets.unblock udp u = ok u') : u' = u ∨ ∃ layer,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
        udp.fictionet_layer_udpmemoryMemoryInst u.udp = ok layer ∧ u' = { u with udp := layer } := by
  unfold sockets.udp.UdpSockets.unblock at run
  split at run
  · unfold sockets.udp.UdpSockets.unblock_cold at run
    obtain ⟨_, tells, run⟩ := Library.bind_ok_inv run
    exact .inr ⟨_, tells, (Library.ok_inj run).symm⟩
  · exact .inl (Library.ok_inj run).symm

/-- The UDP sockets' `unblock` changes the layer alone. -/
theorem udp_unblock_keeps {u u' : sockets.udp.UdpSockets UM UE U P D A}
    (run : sockets.udp.UdpSockets.unblock udp u = ok u') : ∃ layer, u' = { u with udp := layer } := by
  rcases udp_unblock_ran run with rfl | ⟨_, -, rfl⟩ <;> exact ⟨_, rfl⟩

theorem udp_unblock_entries {u u' : sockets.udp.UdpSockets UM UE U P D A}
    (run : sockets.udp.UdpSockets.unblock udp u = ok u') : u'.entries = u.entries := by
  obtain ⟨_, rfl⟩ := udp_unblock_keeps run
  rfl

end StackEffect
