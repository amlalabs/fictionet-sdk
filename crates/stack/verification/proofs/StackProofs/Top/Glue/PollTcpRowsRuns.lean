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
  {config : fictionet_layer_tcp.memory.Config} {i : Usize} {k : Nat}

theorem TcpTablePolled.run_holds (moved : TcpTablePolled p.tcp p.udp reads table set)
    (fits : k ≤ config.receive_bytes.val)
    (holds : RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst config table.host i k) :
    RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst config set.tcp.host i k :=
  have frame : TcpRowsFrame p.tcp (Machines.callTime reads) fun now : p.TcpTable =>
      RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst config now.host i k :=
    ⟨fun kept _ _ holds => holds.of_runs kept, fun ⟨_, settle, _⟩ holds => holds.settle p.storage.tcpLayer fits settle⟩
  frame.polled p.storage.tcpLayer p.storage.tcpEntries moved holds

#print axioms TcpTablePolled.run_holds

end StackGlue.Poll
