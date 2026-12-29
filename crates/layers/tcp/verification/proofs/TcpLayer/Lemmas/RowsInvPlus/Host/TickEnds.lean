import StorageLaws
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Inv.TopInv.RowsInv

/-! # A row whose next tick may end its connection -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTickRowForTake

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {i : Usize}
  {row : conn.Conn Bf Rn} {now : U64}

/-- The row is in TIME-WAIT, or its next tick closes it. -/
def TickEnds (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (now : U64) : Prop :=
  row.state = .TimeWait ∨ ∃ row1, row1.state = .Closed ∧
    TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1

/-- The tick that a segment ran closed the row. -/
theorem tickEnds_of_closed (laws : TcpStorageLaws mem) (slot : SlotSome mem s i row)
    (tick : Tcp.tick_row_for_take mem s i now = ok (true, t)) : TickEnds mem row now := by
  generalize ends : true = closed at tick
  cases (tick_row_for_take_effect mem s i now _ _).mp tick with
  | vacant => cases ends
  | @live _ row1 _ read run =>
    obtain ⟨_, _, one, two⟩ := laws.rows.1 s.rows i
    obtain ⟨_, _, _, here⟩ := slot
    cases Library.ok_inj (read.symm.trans two)
    cases Library.ok_inj (here.symm.trans one)
    refine .inr ⟨row1, ?_, run⟩
    unfold stateClosed at ends
    split at ends
    · assumption
    · cases ends

end TcpLayerTopRowsInvPlusHost
