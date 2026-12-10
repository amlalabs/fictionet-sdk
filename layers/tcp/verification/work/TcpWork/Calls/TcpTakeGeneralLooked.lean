import FictionetLayerTcpCounted.Tcp_tick_row_for_take
import ProtoTcpWork.Calls.SegmentDecodeReceived
import TcpWork.Calls.TcpFindFor
import TcpWork.Calls.CookieTcpCookieOverflow
import TcpWork.Calls.CookieTcpOpenCookieListener
import TcpWork.Calls.TcpTimeWaitHandoff
import TcpWork.Hosts.HeldSteps

/-! # The work of `Tcp.take_general_looked`

The general path: the segment decoded (its checksum over the `L` octets and
its options), its row found (a scan of the `n` rows, or the caller's lookup),
the row ticked and, if that closed it, found again; a SYN cookie's
confirmation opened, a TIME-WAIT row's SYN handed to the listener (a scan of
the rows), and the row step (`K`). A segment no row takes is answered with a
cookie (a scan of the rows for the listener) or a reset. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_general_looked.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (ce : Bool) (now : Std.U64) (mtu : Std.U32) (looked : Lookup)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take_general_looked memoryMemoryInst self network bytes syns ce now mtu looked)
      (9 * bytes.length + 15 * n.val + 3 * K + 2000) := by
  have dec := fictionet_proto_tcp.Counted.segment.decode_received.work
  unfold fictionet_proto_tcp.Counted.segment.decodeWork at dec
  have hc := hh.count
  have row := rw.row
  have rowMtu := rw.row_mtu
  have r_row := @rule_row _ _ _ _ _ memoryMemoryInst P n laws
  have r_tick := @rule_tick _ _ _ _ _ memoryMemoryInst P n F K laws rw
  have r_open := @rule_open _ _ _ _ _ memoryMemoryInst P n F K laws rw
  have r_wend := @rule_write_end _ _ _ _ _ memoryMemoryInst P n F K laws rw
  have r_vac := @rule_vacant _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_general_looked
  bound_walk
  all_goals (try held_forward [r_tick, r_open, r_wend, r_vac, r_row])
  all_goals (try held_close rw)
  all_goals (try held_split_runs)
  iterate 4 (all_goals (try walk_one_run))
  all_goals (try held_split_runs)
  iterate 4 (all_goals (try walk_one_run))
  all_goals (try held_forward [r_tick, r_open, r_wend, r_vac, r_row])
  all_goals (try held_close rw)
  all_goals (try unfold fictionet_proto_tcp.Counted.segment.decodeWork)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
