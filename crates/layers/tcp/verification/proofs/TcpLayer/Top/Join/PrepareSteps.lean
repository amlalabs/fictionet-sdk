import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Top.Join.RowSteps

/-! # The writes `prepare` makes to a row

`prepare` moves the clock, clears deferrals, ticks rows, plans a segment and takes a reset that a row owes. `PrepareSteps`
says that a relation of rows holds over each of these writes. Then it holds of every row over the whole call
(`PrepareSteps.prepare`). The rows are held as they were by `PrepareSteps.holders`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- How planning a segment or taking an owed reset changes a row. -/
structure OfferPlanSteps (mem : memory.Memory M Bf Rn Rw Ow) (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop
    extends RowSteps R where
  planned : ∀ {row out key micros built next now result}, plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now = ok (result, out, next) → R row out
  /-- The reset a row owes is taken from it. A CLOSED row then owes nothing. -/
  reset : ∀ row owes reset, (row.incarnation.state ≠ .Closed → owes = row.owes) → R row { row with owes, reset }

theorem OfferPlanSteps.markers : OfferPlanSteps mem (fun old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) where
  toRowSteps := ⟨fun _ => rfl, fun first second => second.trans first⟩
  planned := TcpEffect.plan_row_marker
  reset _ _ _ _ := rfl

/-- `R` also holds across the timer and deferral writes of `prepare`. -/
structure PrepareSteps (mem : memory.Memory M Bf Rn Rw Ow) (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop
    extends OfferPlanSteps mem R where
  walked : ∀ marked row, R row (TcpLayerTopTimersDeferred.walkRow marked row)
  ticked : ∀ {row out now}, output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok out → R row out

theorem PrepareSteps.holders : PrepareSteps mem SameHolder where
  toOfferPlanSteps :=
    { toRowSteps := .holder
      planned := fun run => .of_waiter (TcpEffect.plan_row_waiter run)
      reset := fun _ _ _ _ => .of_waiter (by keeps_row) }
  walked := .of_walk
  ticked run := .of_waiter (TcpEffect.tick_waiter run)

end TcpLayerTopJoin
