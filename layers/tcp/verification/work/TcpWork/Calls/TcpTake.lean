import TcpWork.Calls.TcpTakeUnmarkedWithMtu

/-! # The work of `Tcp.take`

`take_unmarked_with_mtu` with the standalone MSS defaults. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns)
    (now : Std.U64) (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take memoryMemoryInst self network bytes syns now)
      (11 * bytes.length + 20 * n.val + 4 * K + 3200) := by
  have r_clock := @rule_clock _ _ _ _ _ memoryMemoryInst P n
  have r_fast := @rule_fast _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take
  bound_walk
  all_goals (try held_forward [r_clock, r_fast])
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
