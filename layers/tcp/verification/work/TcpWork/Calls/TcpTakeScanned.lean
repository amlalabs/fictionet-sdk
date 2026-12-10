import TcpWork.Calls.TcpTakeFast
import TcpWork.Calls.TcpTakeGeneralLooked
import TcpWork.Calls.TcpFile

/-! # The work of `Tcp.take_scanned`

A segment no filed row holds: the scan of the `n` rows, the header-predicted
take on the row it names (filing it), or the general path. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_scanned.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (source_port destination_port : Std.U16) (seq_wire ack_wire w3 w4 : Std.U32)
    (data_offset header_len : Std.Usize) (flags : Std.U8) (window : Std.U16) (now : Std.U64)
    (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take_scanned memoryMemoryInst self network bytes syns source_port
      destination_port seq_wire ack_wire w3 w4 data_offset header_len flags window now mtu)
      (11 * bytes.length + 20 * n.val + 4 * K + 3000) := by
  have hc := hh.count
  have r_clock := @rule_clock _ _ _ _ _ memoryMemoryInst P n
  have r_fast := @rule_fast _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_scanned
  bound_walk
  all_goals (try held_forward [r_clock, r_fast])
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
