import TcpWork.Loops.AssembleFirstFromLoop
import TcpWork.Loops.AssembleInsertLoop
import TcpWork.Loops.AssembleMergeFromLoop
import TcpWork.Loops.AssembleRemoveLoop
import FictionetLayerTcpCounted.assemble_Runs_add
import FictionetLayerTcpCounted.arrive_Conn_accept_ack
import FictionetLayerTcpCounted.arrive_Conn_arrive_ack_with
import FictionetLayerTcpCounted.arrive_Conn_ingest_sack_blocks_loop

/-! # Work of `assemble.Runs.add`

Each of its loops walks at most the `len` runs of the table: the search for
the place (two steps a run), the shift up for an insert, the merge and the
shift down for a removal (one step a run each). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.first_from.work (rows : Slice assemble.Run) (len : Std.Usize) («at» : Std.U64) :
    Bounded (assemble.first_from rows len «at») (1 + len.val * 2) := by
  unfold assemble.first_from
  bound_done

theorem assemble.insert.work (rows : Slice assemble.Run) (len i : Std.Usize)
    (start «end» : Std.U64) :
    Bounded (assemble.insert rows len i start «end») (1 + len.val) := by
  unfold assemble.insert
  bound_done

theorem assemble.remove.work (rows : Slice assemble.Run) (len i count : Std.Usize) :
    Bounded (assemble.remove rows len i count) (1 + len.val) := by
  unfold assemble.remove
  bound_done

theorem assemble.merge_from.work (rows : Slice assemble.Run) (len i : Std.Usize)
    («end» : Std.U64) :
    Bounded (assemble.merge_from rows len i «end») (2 + seq.max64.cost + 2 * len.val) := by
  unfold assemble.merge_from
  bound_done

theorem assemble.add_at.work (rows : Slice assemble.Run) (len : Std.Usize)
    (start «end» : Std.U64) :
    Bounded (assemble.add_at rows len start «end») (4 + seq.max64.cost + 4 * len.val) := by
  unfold assemble.add_at
  bound_done

theorem assemble.Runs.add_at.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (start «end» : Std.U64) :
    Bounded (assemble.Runs.add_at i1 i2 self start «end»)
      (6 + 2 * seq.max64.cost + 4 * self.len.val) := by
  unfold assemble.Runs.add_at
  bound_done

theorem assemble.Runs.add.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (start «end» : Std.U64) :
    Bounded (assemble.Runs.add i1 i2 self start «end»)
      (7 + 2 * seq.max64.cost + 4 * self.len.val) := by
  unfold assemble.Runs.add
  bound_done

end fictionet_layer_tcp.Counted
