import TcpWork.Calls.RingRingCopyIntoFree
import TcpWork.Calls.TcpTakePredictedStateAck

/-! # The work of `Tcp.take_predicted`

The header-predicted take on the row at `at`: the row's checks, the text
copied (and summed) into the receive ring (twice the segment's length at
most), or for a pure ACK SND.UNA's advance (row-level, `K`); a row in
SYN-RECEIVED or closing whose guard turns the segment away goes to
`take_predicted_state_ack`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.take_predicted.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) («at» : Std.Usize)
    (bytes : Slice Std.U8)
    (seq_wire ack_wire w3 w4 : Std.U32) (data_offset header_len : Std.Usize) (flags : Std.U8)
    (window : Std.U16) (now : Std.U64)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows) :
    Bounded (Tcp.take_predicted memoryMemoryInst self «at» bytes seq_wire ack_wire w3 w4 data_offset
      header_len flags window now) (2 * bytes.length + K + 2000) := by
  have una := rw.una
  have r_row := @rule_row _ _ _ _ _ memoryMemoryInst P n laws
  unfold Tcp.take_predicted
  bound_walk
  all_goals (try held_forward [r_row])
  all_goals (try held_close rw)
  all_goals (try (
    apply held_write laws
    all_goals first | assumption | held_close rw))
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
