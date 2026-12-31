import TcpWork.Calls.TcpTakePredicted
import TcpWork.Calls.TcpTakeGeneralLooked
import TcpWork.Calls.TcpFile

/-! # The work of `Tcp.take_unfiled`

A segment no filed row holds: the scan of the `n` rows, the header-predicted
take on the row it names (filing it), or the general path. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_unfiled.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (bytes : Slice Std.U8) (syns : Syns) (traffic : U8)
    (now : Std.U64) (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : bytes.length ≤ L) :
    Bounded (Tcp.take_unfiled memoryMemoryInst self network bytes syns traffic now mtu)
      (11 * bytes.length + 20 * n.val + 4 * K + 4200) := by
  have hc := hh.count
  have r_clock := @rule_clock _ _ _ _ _ memoryMemoryInst P n
  have r_fast := @rule_predicted _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_unfiled
  bound_walk
  all_goals (try held_forward [r_clock, r_fast])
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
