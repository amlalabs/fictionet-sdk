import FictionetLayerTcpCounted.Tcp_take_fast_ack_state
import TcpWork.Hosts.HeldSteps

/-! # The work of `Tcp.take_fast_ack_state`

The header-predicted branch for a pure ACK on a row in SYN-RECEIVED,
FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK: the header and the row's checks,
the ACK of the SYN, SND.UNA's advance (row-level, `K`), the window and the
state's own step, a fixed number of steps besides. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_fast_ack_state.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) («at» : Std.Usize)
    (bytes : Slice Std.U8) (now : Std.U64)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take_fast_ack_state memoryMemoryInst self «at» bytes now) (K + 900) := by
  have una := rw.una
  have r_row := @rule_row _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_fast_ack_state
  bound_walk
  all_goals (try held_forward [r_row])
  all_goals (try held_close rw)
  all_goals (try (
    refine rw.ack_ite_parts ?ackRun ?ackHeld ?ackE1 ?ackE2 ?ackE3 ?ackE4 ?ackE5
    case ackRun => assumption
    all_goals first | rfl | held_close rw))
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
