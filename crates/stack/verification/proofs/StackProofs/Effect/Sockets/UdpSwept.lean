import FictionetStack.Groups.sockets_udp_UdpSockets_sweep_leaving_loop

/-! The rows a poll and an open free first: those of closed UDP sockets that have nothing left to send. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type}
local notation "Table" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The rows of closed sockets with nothing left to send were freed, where the table has a closed socket. -/
def UdpSwept (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : Table) : Prop :=
  (if before.leaving > 0#usize then sockets.udp.UdpSockets.sweep_leaving udp before else ok before) = ok after

end StackEffect
