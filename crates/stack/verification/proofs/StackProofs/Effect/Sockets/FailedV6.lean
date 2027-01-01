import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_failed_v6
import Library

/-! # The socket set's `failed_v6`

TCP is told of the failed lookup, and then UDP. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE UE B G C O U P D A : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
variable {s s' : sockets.SocketSet TM UM TE B G C O UE U P D A}

/-- A run of the socket set's `failed_v6`: both layers' own, and no other field. -/
theorem socket_failed_v6_iff {now : U64} {hop : U128} :
    sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp s now hop = ok s' ↔
    ∃ host table,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
        tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp.host now hop = ok host ∧
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6
        udp.fictionet_layer_udpmemoryMemoryInst s.udp.udp now hop = ok table ∧
      s' = { s with tcp := { s.tcp with host }, udp := { s.udp with udp := table } } := by
  constructor <;> intro run
  · unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 at run
    obtain ⟨_, tcpTold, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, udpTold, run⟩ := Library.bind_ok_inv run
    exact ⟨_, _, tcpTold, udpTold, (Library.ok_inj run).symm⟩
  · obtain ⟨_, _, tcpTold, udpTold, rfl⟩ := run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6
    rw [tcpTold, Std.bind_ok, udpTold, Std.bind_ok]

end StackEffect
