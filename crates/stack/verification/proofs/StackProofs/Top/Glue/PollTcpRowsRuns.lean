import StackProofs.Top.Glue.PollTcpRowsFrame
import TcpLayer.Top.Runs.RunHolds

/-! # A poll keeps the first run of ready octets

What came before the end of a receive ring stays there: only a RECEIVE moves the start of the ring up, and a poll makes
none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (RunHolds)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {table : p.TcpTable} {set : p.Sockets} {reads : U64}
  {places : TcpProtoSpec.HostCalls.RowPlaces} {nm : fictionet_interface_streams.tcp.TcpName} {k : Nat}

theorem TcpTablePolled.run_holds (moved : TcpTablePolled p.tcp p.udp reads table set)
    (fits : k ≤ places.receive_bytes.val)
    (holds : RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst places table.host nm k) :
    RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst places set.tcp.host nm k :=
  have frame : TcpRowsFrame p.tcp (Machines.callTime reads) fun now : p.TcpTable =>
      RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst places now.host nm k :=
    ⟨fun kept _ _ holds => holds.of_runs kept, fun ⟨_, settled, _⟩ holds =>
      settled.keep (I := fun host => RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst places host nm k)
        p.storage.tcpMemory (fun holds _ settle => holds.settle p.storage.tcpLayer fits settle) holds⟩
  frame.polled p.storage.tcpLayer p.storage.tcpEntries moved holds

#print axioms TcpTablePolled.run_holds

end StackGlue.Poll
