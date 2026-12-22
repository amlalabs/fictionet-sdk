import TcpWork.Calls.TcpFindInFlows
import FictionetLayerTcp.Groups.Tcp_find_filed
import FictionetLayerTcpCounted.Tcp_find_filed

/-! # The work of `Tcp.find_filed`

The row at place 0, then the segment's bucket: no scan of the rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.find_filed.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (network : fictionet_proto_tcp.segment.Network) (source_port destination_port : Std.U16) :
    Bounded (Tcp.find_filed memoryMemoryInst self network source_port destination_port)
      (3 + matches_peer.cost + (1 + flow_of.cost + 4 * (2 + matches_peer.cost))) := by
  have flows := Tcp.find_in_flows.work memoryMemoryInst self
  unfold Tcp.find_filed
  bound_done

end fictionet_layer_tcp.Counted
