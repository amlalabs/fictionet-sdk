import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Effect.Tcp.TickIfNotDeferred
import TcpLayer.Top.Join.RowSteps

/-! # The writes `prepare` makes to a row

`prepare` moves the clock, clears deferrals, ticks rows, plans a segment and takes a reset that a row owes. `PrepareSteps`
says that a relation of rows holds over each of these writes, at the time `t` of the call. Then it holds of every row
over the whole call (`PrepareSteps.prepare`). The rows are held as they were by `PrepareSteps.holders`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The time of an offer: `now`, or the clock of the host if that is later. -/
def offerTime (s : Tcp M Bf Rn Rw Ow) (now : U64) : U64 := if now < s.clock then s.clock else now

theorem offerTime_val (s : Tcp M Bf Rn Rw Ow) (now : U64) : (offerTime s now).val = max s.clock.val now.val := by
  unfold offerTime
  split <;> scalar_tac

/-- How planning a segment at the time `t` or taking an owed reset changes a row. -/
structure OfferPlanSteps (mem : memory.Memory M Bf Rn Rw Ow) (t : U64)
    (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop extends RowSteps (fun _ => R) where
  /-- A segment is planned only for a row that owes one. -/
  planned : ∀ {row out key micros built next result}, row.owes = true → plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built t = ok (result, out, next) → R row out
  /-- The reset a row owes is taken from it. A CLOSED row then owes nothing. -/
  reset : ∀ row owes, (row.incarnation.state ≠ .Closed → owes = row.owes) → R row { row with owes, reset := .None }

theorem OfferPlanSteps.markers {t : U64} :
    OfferPlanSteps mem t (fun old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) where
  toRowSteps := ⟨fun _ _ => rfl, fun first second => second.trans first⟩
  planned _ := TcpEffect.plan_row_marker
  reset _ _ _ := rfl

/-- `R` also holds across the tick of an offer. -/
structure OfferRowSteps (mem : memory.Memory M Bf Rn Rw Ow) (t : U64)
    (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop extends OfferPlanSteps mem t R where
  /-- A row is ticked only when a timer of it is reached, and if it is put off, when that is its user timeout. -/
  ticked : ∀ {row out}, TcpEffect.TickRuns row t → row.incarnation.timers.wake.val ≤ t.val →
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row t = ok out → R row out

/-- `R` also holds across the deferral writes of `prepare`. -/
structure PrepareSteps (mem : memory.Memory M Bf Rn Rw Ow) (t : U64)
    (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop extends OfferRowSteps mem t R where
  walked : ∀ marked row, R row (TcpLayerTopTimersDeferred.walkRow marked row)

theorem PrepareSteps.holders {t : U64} : PrepareSteps mem t (SameHolder · ·) where
  toOfferPlanSteps :=
    { toRowSteps := .holder
      planned := fun _ run => .of_waiter (TcpEffect.plan_row_waiter run)
      reset := fun _ _ _ => .of_waiter (by keeps_row) }
  walked := .of_walk
  ticked _ _ run := .of_waiter (TcpEffect.tick_waiter run)

end TcpLayerTopJoin
