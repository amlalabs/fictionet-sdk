import TcpWork.Loops.TcpPersistentListenerSlotLoop

/-! # The work of `Tcp.persistent_listener_slot`

One scan of the `n` rows, the count read each round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.persistent_listener_slot.work {M : Type _} {Clause0_Buffer : Type _}
    {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (network : fictionet_proto_tcp.segment.Network) (destination_port : Std.U16) {n : Std.Usize}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n) :
    Bounded (Tcp.persistent_listener_slot memoryMemoryInst self network destination_port)
      (2 + n.val * (3 + bound_to_peer.cost)) := by
  have loop := Tcp.persistent_listener_slot_loop_rounds_le memoryMemoryInst self network
    destination_port 0#usize n hc
  unfold Tcp.persistent_listener_slot
  bound_done

end fictionet_layer_tcp.Counted
