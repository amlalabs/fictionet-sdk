import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Join.HoldersInPlace
import TcpLayer.Top.Join.SettleOthers
import TcpLayer.Top.Join.SettleRel

/-! # The first run of ready octets gets no shorter

`RunHolds mem places s nm k`: from the start of the receive ring of the row that `nm` names to the end of the ring, whose
size `places` says, there are at least `k` octets, or the row is over with nothing to read. So a first run of `k` octets that was shown there
stays one run, whatever else comes in (`Top/Runs/Read.lean`). Only a RECEIVE moves the start up, by no more than it takes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {places : RowPlaces}
  {s next : Tcp M Bf Rn Rw Ow} {nm : TcpName} {at_ : Usize} {k : Nat}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- If the place of `nm` holds a row of that name that is not over with nothing to read, `k` octets lie between the
start of its receive ring and the end of the ring. -/
def RunHolds (mem : memory.Memory M Bf Rn Rw Ow) (places : RowPlaces) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName)
    (k : Nat) : Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation → ¬ Spent row →
    row.recv_buffer.start.val + k ≤ places.receive_bytes.val

theorem RunHolds.mono {less : Nat} (holds : RunHolds mem places s nm k) (le : less ≤ k) : RunHolds mem places s nm less :=
  fun row slot same open_ => (Nat.add_le_add_left le _).trans (holds row slot same open_)

/-- A row that is not over with nothing to read was not so before. -/
theorem open_before {old row : conn.Conn Bf Rn} (held : HeldAs old row) (open_ : ¬ Spent row) : ¬ Spent old :=
  mt (Onward.of_held held).spent open_

/-- A step that moves no start up keeps it. -/
theorem RunHolds.of_runs (holds : RunHolds mem places s nm k) (kept : RunsKept mem s next) :
    RunHolds mem places next nm k := fun row slot own open_ =>
  let ⟨old, prior, same⟩ := kept.back nm.row row slot
  (Nat.add_le_add_right same.front k).trans
    (holds old prior (same.generation.symm.trans own) (open_before same.toHeldAs open_))

/-- A step that takes octets leaves the rest. The start is inside the ring after it (`TcpRel.run_holds`). -/
theorem RunHolds.of_taken {taken : Usize → Nat} (holds : RunHolds mem places s nm k)
    (inside : RunHolds mem places next nm 0) (kept : RowsTaken mem taken s next) :
    RunHolds mem places next nm (k - taken nm.row) := fun row slot own open_ => by
  obtain ⟨old, prior, same, moved⟩ := kept.back nm.row row slot
  have := holds old prior (same.generation.symm.trans own) (open_before same.toHeldAs open_)
  have := inside row slot own open_
  omega

/-- A step that clears the ring of one place and keeps the others. -/
theorem RunHolds.of_but (holds : RunHolds mem places s nm k) (fits : k ≤ places.receive_bytes.val)
    (others : RowsKeptBut mem at_ s next)
    (cleared : ∀ row, SlotSome mem next at_ row → row.recv_buffer.start = 0#usize) :
    RunHolds mem places next nm k := fun row slot own open_ => by
  by_cases here : nm.row = at_
  · subst here
    rw [cleared row slot]
    simpa using fits
  · obtain ⟨old, prior, same⟩ := others.back nm.row row here slot
    exact (Nat.add_le_add_right same.front k).trans
      (holds old prior (same.generation.symm.trans own) (open_before same.toHeldAs open_))

/-- `count` octets taken from the row at `at_` itself. -/
theorem RunHolds.of_consume (laws : TcpStorageLaws mem) {count : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (holds : RunHolds mem places s nm k)
    (inside : RunHolds mem places next nm 0)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (consumed : user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row')
    (written : next.rows = back (some row')) :
    RunHolds mem places next nm (k - if nm.row = at_ then count.val else 0) :=
  holds.of_taken inside (.of_write laws select written (HeldStill.of_consume consumed))

theorem RunHolds.settle (laws : TcpStorageLaws mem) (holds : RunHolds mem places s nm k)
    (fits : k ≤ places.receive_bytes.val) {did : Bool} (run : settleWith mem memoryOf s at_ sizes = ok (did, next)) :
    RunHolds mem places next nm k := fun row slot own open_ => by
  obtain ⟨n, counted, _⟩ := id slot
  rcases settle_rows laws ⟨n, (settle_others laws run).count.symm.trans counted⟩ run with ⟨-, rfl, -⟩ | ⟨-, cleared, -⟩ | ⟨-, -, -, step⟩
  · exact holds row slot own open_
  · exact holds.of_but fits cleared.others cleared.front row slot own open_
  · exact holds.of_runs step.kept.fronts row slot own open_

#print axioms RunHolds.of_runs
#print axioms RunHolds.of_consume
#print axioms RunHolds.settle

end TcpTop
