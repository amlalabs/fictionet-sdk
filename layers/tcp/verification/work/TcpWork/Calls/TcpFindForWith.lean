import TcpWork.Loops.TcpFindForWithLoop

/-! # The work of `Tcp.find_for_with`

The rows' count read, then one scan of the `n` rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.find_for_with.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _} (LISTENER_ONLY : Bool)
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (network : fictionet_proto_tcp.segment.Network) (source_port destination_port : Std.U16)
    {n : Std.Usize}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n) :
    Bounded (Tcp.find_for_with LISTENER_ONLY memoryMemoryInst self network source_port
      destination_port) (2 + n.val * (2 + matches_peer.cost)) := by
  unfold Tcp.find_for_with
  bound_done

end fictionet_layer_tcp.Counted
