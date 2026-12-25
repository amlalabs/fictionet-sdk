import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Join.HoldersInPlace
import TcpLayer.Top.Join.SettleOthers
import TcpLayer.Top.Join.SettleRel

/-! # The first run of ready octets gets no shorter

`RunHolds mem config s at_ k`: from the start of the receive ring of the row at `at_` to the end of the ring there
are at least `k` octets, or the row is over with nothing to read. So a first run of `k` octets that was shown there
stays one run, whatever else comes in (`Top/Runs/Read.lean`). Only a RECEIVE moves the start up, by no more than it takes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {config : memory.Config}
  {s next : Tcp M Bf Rn Rw Ow} {i at_ : Usize} {k : Nat}

/-- If the place holds a row that is not over with nothing to read, `k` octets lie between the start of its receive
ring and the end of the ring. -/
def RunHolds (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (k : Nat) : Prop :=
  ∀ row, SlotSome mem s at_ row → ¬ Spent row → row.recv_buffer.start.val + k ≤ config.receive_bytes.val

theorem RunHolds.mono {less : Nat} (holds : RunHolds mem config s i k) (le : less ≤ k) : RunHolds mem config s i less :=
  fun row slot open_ => (Nat.add_le_add_left le _).trans (holds row slot open_)

/-- A row that is not over with nothing to read was not so before. -/
theorem open_before {old row : conn.Conn Bf Rn} (held : HeldAs old row) (open_ : ¬ Spent row) : ¬ Spent old :=
  mt (Onward.of_held held).spent open_

/-- A step that moves no start up keeps it. -/
theorem RunHolds.of_runs (holds : RunHolds mem config s i k) (kept : RunsKept mem s next) :
    RunHolds mem config next i k := fun row slot open_ =>
  let ⟨old, prior, same⟩ := kept.back i row slot
  (Nat.add_le_add_right same.front k).trans (holds old prior (open_before same.toHeldAs open_))

/-- A step that takes octets leaves the rest. The start is inside the ring after it (`TcpRel.run_holds`). -/
theorem RunHolds.of_taken {taken : Usize → Nat} (holds : RunHolds mem config s i k)
    (inside : RunHolds mem config next i 0) (kept : RowsTaken mem taken s next) :
    RunHolds mem config next i (k - taken i) := fun row slot open_ => by
  obtain ⟨old, prior, same, moved⟩ := kept.back i row slot
  have := holds old prior (open_before same.toHeldAs open_)
  have := inside row slot open_
  omega

/-- A step that clears the ring of one place and keeps the others. -/
theorem RunHolds.of_but (holds : RunHolds mem config s i k) (fits : k ≤ config.receive_bytes.val)
    (others : RowsKeptBut mem at_ s next)
    (cleared : ∀ row, SlotSome mem next at_ row → row.recv_buffer.start = 0#usize) :
    RunHolds mem config next i k := fun row slot open_ => by
  by_cases here : i = at_
  · subst here
    rw [cleared row slot]
    simpa using fits
  · obtain ⟨old, prior, same⟩ := others.back i row here slot
    exact (Nat.add_le_add_right same.front k).trans (holds old prior (open_before same.toHeldAs open_))

/-- `count` octets taken from the row at `at_` itself. -/
theorem RunHolds.of_consume (laws : TcpStorageLaws mem) {count : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (holds : RunHolds mem config s i k)
    (inside : RunHolds mem config next i 0)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (consumed : user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row')
    (written : next.rows = back (some row')) :
    RunHolds mem config next i (k - if i = at_ then count.val else 0) :=
  holds.of_taken inside (.of_write laws select written (HeldStill.of_consume consumed))

theorem RunHolds.settle (laws : TcpStorageLaws mem) (holds : RunHolds mem config s i k)
    (fits : k ≤ config.receive_bytes.val) {did : Bool} (run : Tcp.settle mem s at_ = ok (did, next)) :
    RunHolds mem config next i k := fun row slot open_ => by
  obtain ⟨n, counted, _⟩ := id slot
  rcases settle_rows laws ⟨n, (settle_others laws run).count.symm.trans counted⟩ run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩
  · exact holds row slot open_
  · exact holds.of_but fits cleared.others cleared.front row slot open_

#print axioms RunHolds.of_runs
#print axioms RunHolds.of_consume
#print axioms RunHolds.settle

end TcpTop
