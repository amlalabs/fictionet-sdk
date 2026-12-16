import StackProofs.Top.Glue.PollPublicActiveUdpWakeScan
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

/-! # The UDP half of the socket set's wake

The socket set asks the UDP layer only while its occupancy is not zero. A
closing row still counts, so the occupancy is the named and the leaving rows,
not the number of physical rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The deadline the socket set takes for UDP, as it reads it. -/
def udpFacadeWake (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) : Result U64 :=
  if ss.udp.count > 0#usize then udpLayerWake udp ss else ok core.num.U64.MAX

/-- The branch the socket set takes for UDP, and its answer. -/
inductive UdpFacadeBranch (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) (wake : U64) : Prop where
  | asked (occupied : 0 < ss.udp.count.val) (layer : udpLayerWake udp ss = ok wake)
      (answer : UdpWakeAnswer udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp wake)
  | skipped (unoccupied : ss.udp.count = 0#usize) (isMax : wake = core.num.U64.MAX)
      (empty : ∀ i sock, ¬ UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock)

/-- At any occupied table, the socket set's read of UDP returns, and skipping the
layer gives the answer the layer would give. -/
theorem udp_facade_wake (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {ss : Socks} {capacity : Usize} (table : UdpSocketOccupiedTable udp ss.udp capacity) :
    ∃ wake, udpFacadeWake udp ss = ok wake ∧ udpLayerWake udp ss = ok wake ∧
      UdpFacadeBranch udp ss wake ∧
      UdpWakeAnswer udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp wake := by
  sorry

/-- The whole native wake of the socket set: the least of the TCP deadline and
the UDP deadline, each read through its own branch. -/
theorem socket_set_wake_active (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {ss : Socks} {tcpWake udpWake : U64}
    (tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false → tcpHostWake tcp ss = ok core.num.U64.MAX)
    (tcpRead : tcpHostWake tcp ss = ok tcpWake) (udpRead : udpFacadeWake udp ss = ok udpWake) :
    sockets.upper.SocketSet.wake tcp udp ss = ok (if tcpWake < udpWake then tcpWake else udpWake) := by
  sorry

end StackGlue.Poll
