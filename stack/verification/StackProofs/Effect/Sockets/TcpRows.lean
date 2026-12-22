import FictionetStack.Groups.sockets_tcp_TcpSockets_rows

/-! `TcpSockets.rows`, the one place proofs read it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The table has as many places as the TCP layer has rows. -/
theorem tcpSockets_rows_eq (s : TcpSocks) :
    sockets.tcp.TcpSockets.rows tcp s =
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.host.rows := by
  unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory
  rw [Std.bind_ok]

end StackEffect
