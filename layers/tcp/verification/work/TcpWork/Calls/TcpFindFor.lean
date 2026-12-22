import TcpWork.Calls.TcpFindForWith
import FictionetLayerTcp.Groups.Tcp_find_for
import FictionetLayerTcpCounted.Tcp_find_for

/-! # The work of `Tcp.find_for`

`find_for_with` for a connection or the first listener: one scan of the rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.find_for.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (network : fictionet_proto_tcp.segment.Network) (source_port destination_port : Std.U16)
    {n : Std.Usize}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n) :
    Bounded (Tcp.find_for memoryMemoryInst self network source_port destination_port)
      (3 + n.val * (2 + matches_peer.cost)) := by
  have scan := Tcp.find_for_with.work false memoryMemoryInst self network source_port
    destination_port hc
  unfold Tcp.find_for
  bound_done

end fictionet_layer_tcp.Counted
