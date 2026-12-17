import StackProofs.Top.Glue.PollPublicActiveUdpWakeReads
import StackProofs.Lemmas.StackStorageSliceVec

/-! # The active UDP wake with owned and borrowed socket storage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} (boot : fictionet_layer_udp.Bootstrap)

/-- The observation at any occupied UDP table, with owned socket storage. -/
theorem active_udp_wake_observed_owned {s : iface.InterfaceOf R MB} {ss} {capacity : Usize} {lower tcpWake : U64}
    (table : UdpSocketOccupiedTable (vecUdpSocketsMemory boot) (sockets.SocketSet.udp ss) capacity)
    (tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false →
      tcpHostWake vecTcpSocketsMemory ss = ok core.num.U64.MAX)
    (lowerRead : Stack.lower_wake s.stack = ok lower) (tcpRead : tcpHostWake vecTcpSocketsMemory ss = ok tcpWake) :
    ∃ udpWake wake, ActiveUdpWakeObserved vecTcpSocketsMemory (vecUdpSocketsMemory boot) s ss lower tcpWake udpWake wake :=
  active_udp_wake_observed (vecUdpStorageLaws boot).rows table tcpIdle lowerRead tcpRead

/-- The same with borrowed socket storage. -/
theorem active_udp_wake_observed_borrowed {s : iface.InterfaceOf R MB} {ss} {capacity : Usize} {lower tcpWake : U64}
    (table : UdpSocketOccupiedTable (borrowUdpSocketsMemory boot) (sockets.SocketSet.udp ss) capacity)
    (tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false →
      tcpHostWake borrowTcpSocketsMemory ss = ok core.num.U64.MAX)
    (lowerRead : Stack.lower_wake s.stack = ok lower) (tcpRead : tcpHostWake borrowTcpSocketsMemory ss = ok tcpWake) :
    ∃ udpWake wake, ActiveUdpWakeObserved borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) s ss lower tcpWake udpWake wake :=
  active_udp_wake_observed (borrowUdpStorageLaws boot).rows table tcpIdle lowerRead tcpRead

#print axioms active_udp_wake_observed_owned
#print axioms active_udp_wake_observed_borrowed

end StackGlue.Poll
