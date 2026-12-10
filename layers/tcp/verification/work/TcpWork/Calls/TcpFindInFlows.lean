import TcpWork.Loops.TcpFindInFlowsLoop

/-! # The work of `Tcp.find_in_flows`

The `FLOW_WAYS` ways of the segment's bucket, the same on every table. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The work of one walk over a bucket's ways. -/
abbrev Tcp.findInFlowsWork : Nat := 1 + flow_of.cost + 4 * (2 + matches_peer.cost)

theorem Tcp.find_in_flows.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (count : Std.Usize)
    (network : fictionet_proto_tcp.segment.Network) (source_port destination_port : Std.U16) :
    Bounded (Tcp.find_in_flows memoryMemoryInst self count network source_port destination_port)
      Tcp.findInFlowsWork := by
  have hW : (FLOW_WAYS).val = 4 := by simp [FLOW_WAYS]
  unfold Tcp.find_in_flows
  bound_done

end fictionet_layer_tcp.Counted
