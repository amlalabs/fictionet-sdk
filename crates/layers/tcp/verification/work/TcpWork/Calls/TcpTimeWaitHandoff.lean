import FictionetLayerTcpCounted.Tcp_syn_would_owe_reset
import TcpWork.Calls.TcpFindForWith
import FictionetLayerTcpCounted.Tcp_time_wait_handoff

/-! # The work of `Tcp.time_wait_handoff`

A SYN to a row in TIME-WAIT looks for the listener on its port: one scan of
the `n` rows. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.time_wait_handoff.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) («at» : Std.Usize)
    (network : fictionet_proto_tcp.segment.Network) (source_port destination_port : Std.U16)
    (seg : arrive.Seg) (mss : Option Std.U16) (mtu : Std.U32) {n : Std.Usize}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n) :
    Bounded (Tcp.time_wait_handoff memoryMemoryInst self «at» network source_port destination_port
      seg mss mtu)
      (6 + arrive.has.cost + arrive.Conn.may_hand_off_time_wait.cost +
        Tcp.syn_would_owe_reset.cost + n.val * (2 + matches_peer.cost)) := by
  have scan := Tcp.find_for_with.work true memoryMemoryInst self network source_port
    destination_port hc
  unfold Tcp.time_wait_handoff
  bound_done

end fictionet_layer_tcp.Counted
