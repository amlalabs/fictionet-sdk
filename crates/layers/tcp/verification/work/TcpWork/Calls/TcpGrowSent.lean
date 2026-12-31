import TcpLayer.Inv.TopInv.TaggedList
import TcpWork.Calls.RowsRead
import TcpWork.Loops.FlightFlightMoveToLoop
import FictionetLayerTcpCounted.Tcp_grow_sent

/-! # Work of `Tcp.grow_sent`

The chosen row's table is read. Where it is short of places, the storage is asked for more, and
the row's packets move there (`flight.Flight.move_to`, `5` steps a group). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.move_to.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (larger : E) :
    Bounded (flight.Flight.move_to i1 i2 self larger) (4 + 5 * self.len.val) := by
  have rounds := flight.Flight.move_to_loop_rounds_le
  unfold flight.Flight.move_to
  bound_done

variable {M Buffer Runs Rows Owed : Type} {mem : memory.Memory M Buffer Runs Rows Owed}

private theorem Tcp.move_sent.work (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {self : Tcp M Buffer Runs Rows Owed} {F : Nat} (packets : PacketsLe mem self.rows F) («at» : Std.Usize) :
    Bounded (Tcp.move_sent mem self «at»)
      (8 + ring.Ring.capacity.cost + flight.flight_runs_for.cost + flight.Flight.more_runs.cost + 5 * F) := by
  have moved : ∀ runs answer table, mem.more_sent self.rows runs = ok (answer, table) →
      ∀ row back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table «at» =
        ok (some row, back) → row.flight.len.val ≤ F := by
    intro runs answer table asked row back read
    obtain ⟨_, _, again, same⟩ := laws.more self.rows runs
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (again.symm.trans asked)
    exact packets «at» row ((same.row «at»).symm.trans (rows_row_of_row_mut laws.rows read))
  unfold Tcp.move_sent
  bound_walk_split
  all_goals bound_prep
  all_goals first
    | scalar_tac
    | (have := moved _ _ _ (by assumption) _ _ (by assumption); scalar_tac)

theorem Tcp.grow_sent.work (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {self : Tcp M Buffer Runs Rows Owed} {F : Nat} (packets : PacketsLe mem self.rows F) (chosen : Prepared) :
    Bounded (Tcp.grow_sent mem self chosen)
      (10 + flight.Flight.is_short.cost + ring.Ring.capacity.cost + flight.flight_runs_for.cost +
        flight.Flight.more_runs.cost + 5 * F) := by
  have move := Tcp.move_sent.work laws packets
  unfold Tcp.grow_sent
  bound_done

end fictionet_layer_tcp.Counted
