import TcpWork.Calls.TcpTakeScanned
import TcpWork.Calls.TcpFindFiled

/-! # The work of `Tcp.take_unmarked_with_mtu`

The clock stepped, the header read; a header-predicted segment's row looked
for at place 0 and in the flow table, then taken there or by the scan
(`take_scanned`); any other segment by the general path. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_unmarked_with_mtu.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (now : Std.U64) (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take_unmarked_with_mtu memoryMemoryInst self network bytes syns now mtu)
      (11 * bytes.length + 20 * n.val + 4 * K + 3100) := by
  have r_clock := @rule_clock _ _ _ _ _ memoryMemoryInst P n
  have r_fast := @rule_fast _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_unmarked_with_mtu
  bound_walk
  all_goals (try held_forward [r_clock, r_fast])
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
