import StackProofs.Top.Glue.PollReturnsTrace
import TcpLayer.Top.Calls.EstablishedAcked

/-! # After any sequence of public calls, an established place has its SYN acknowledged

From the network the constructors made: what `accept` asks of a place TCP tells as ESTABLISHED, it gets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {initial final : p.State}

theorem PublicTrace.established_acknowledged (start : PublicNetStart p initial) (calls : PublicTrace p initial final)
    {slot : Usize}
    (state : stream.Tcp.row_state p.tcp.fictionet_layer_tcpmemoryMemoryInst final.sockets.tcp.host slot =
      ok (some .Established)) :
    stream.Tcp.row_syn_acknowledged p.tcp.fictionet_layer_tcpmemoryMemoryInst final.sockets.tcp.host slot =
      ok true := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  obtain ⟨_, reached, -⟩ := calls.tablesKept reached (start.tablesKept reached)
  exact TcpTop.TcpRel.established_acknowledged reached.tcp.1 state

end StackGlue.Poll

#print axioms StackGlue.Poll.PublicTrace.established_acknowledged
