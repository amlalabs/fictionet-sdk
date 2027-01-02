import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Top.Wake.PutOff

/-! # What a row still has before the wake of the host, the layer below put off

At a time `t` before the row wakes every timer of an open row is ahead (`put_off_or_ahead`), and the row has no segment
to give (`owing_put_off`), unless the layer below put the connection off at the host's clock (`PutOff`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerLetGo TcpTop

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {w : U64}
  {t : Nat} {i : Usize} {row : conn.Conn Bf Rn}

theorem put_off_or_ahead (wakes : RowWakes mem s (slotRecordId i row) w) (later : t < w.val)
    (present : SlotSome mem s i row) (open_ : row.state ≠ .Closed) :
    PutOff mem s (slotRecordId i row) ∨ t < row.timers.wake.val := by
  by_cases put : RowPutOff s row
  · exact .inl ⟨put.2, i, row, present, rfl, open_, put.1⟩
  · exact .inr (later.trans_le (wakes present rfl open_ put).1)

/-- `plans`: a row that owes nothing it can plan may still be marked as owing, until the next `prepare`. -/
theorem owing_put_off (wakes : RowWakes mem s (slotRecordId i row) w) (later : t < w.val)
    (present : SlotSome mem s i row) (open_ : row.state ≠ .Closed) (owes : RowReadyOrDeferred row)
    (plans : Plans mem row) : PutOff mem s (slotRecordId i row) := by
  by_contra free
  have none_ := (wakes present rfl open_
    fun put => free ⟨put.2, i, row, present, rfl, open_, put.1⟩).2 (owes.imp_left (⟨plans, ·⟩))
  omega

end TcpLayerNothingLeft
