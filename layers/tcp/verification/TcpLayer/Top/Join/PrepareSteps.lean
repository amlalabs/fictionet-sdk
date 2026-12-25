import TcpLayer.Effect.Tcp.PlanRowWaiter
import TcpLayer.Top.Join.RowsKeptHost

/-! # The writes `prepare` makes to a row

`prepare` moves the clock, clears deferrals, ticks rows, plans a segment and takes a reset that a row owes. `PrepareSteps`
says that a relation of rows holds over each of these writes. Then it holds of every row over the whole call
(`PrepareSteps.prepare`), and the rows are held as they were by `PrepareSteps.holders`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `R` goes from step to step, and holds from a row to what a write of `prepare` makes of it. -/
structure PrepareSteps (mem : memory.Memory M Bf Rn Rw Ow) (R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop) : Prop where
  refl : ∀ row, R row row
  trans : ∀ {a b c}, R a b → R b c → R a c
  walked : ∀ marked row, R row (TcpLayerTopTimersDeferred.walkRow marked row)
  ticked : ∀ {row out now}, output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok out → R row out
  planned : ∀ {row out key built next now result}, plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (result, out, next) → R row out
  /-- The reset a row owes is taken from it. A CLOSED row then owes nothing. -/
  reset : ∀ row owes reset, (row.incarnation.state ≠ .Closed → owes = row.owes) → R row { row with owes, reset }

theorem PrepareSteps.holders : PrepareSteps mem SameHolder where
  refl := .refl
  trans := .trans
  walked marked row := by
    obtain ⟨_, _, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq marked row
    rw [shaped]
    exact ⟨⟨rfl, rfl, id, id, fun _ => id, id⟩, .inr rfl⟩
  ticked run := .of_waiter (TcpEffect.tick_waiter run)
  planned run := .of_waiter (TcpEffect.plan_row_waiter run)
  reset _ _ _ _ := .of_waiter (by keeps_row)

namespace PrepareSteps

variable {R : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} {origin before after : Tcp M Bf Rn Rw Ow}

theorem then_ (steps : PrepareSteps mem R) (held : RowsRel mem (fun _ => R) origin before)
    (step : RowsRel mem (fun _ => R) before after) : RowsRel mem (fun _ => R) origin after :=
  held.comp step fun _ _ _ _ => steps.trans

theorem rows (steps : PrepareSteps mem R) (held : RowsRel mem (fun _ => R) origin before)
    (same : after.rows = before.rows) : RowsRel mem (fun _ => R) origin after :=
  steps.then_ held (.of_rows (fun _ => steps.refl) same)

theorem write (steps : PrepareSteps mem R) (laws : TcpStorageLaws mem) {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (held : RowsRel mem (fun _ => R) origin before)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some old, back))
    (written : after.rows = back (some row)) (one : R old row) : RowsRel mem (fun _ => R) origin after :=
  steps.then_ held (.of_write laws select written (fun _ => steps.refl) one)

theorem step_clock (steps : PrepareSteps mem R) {asked now : U64} (held : RowsRel mem (fun _ => R) origin before)
    (run : Tcp.step_clock mem before asked = ok (now, after)) : RowsRel mem (fun _ => R) origin after := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run) <;> exact steps.rows held rfl

/-- Clearing deferrals changes scheduling fields only. -/
theorem clear_deferred (steps : PrepareSteps mem R) (laws : TcpStorageLaws mem) {count : Usize}
    (held : RowsRel mem (fun _ => R) origin before)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : Tcp.clear_deferred mem before = ok after) : RowsRel mem (fun _ => R) origin after := by
  obtain ⟨_, cleared, sameCount, slots⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows before
    (fun _ => ⟨count, countRead⟩)
  obtain rfl := Library.ok_inj (cleared.symm.trans run)
  refine steps.then_ held ⟨fun i row present => ?_, fun i old present => ?_, sameCount⟩
  · obtain ⟨prior, slot, rfl⟩ := (slots i row).mp present
    exact ⟨prior, slot, steps.walked _ prior⟩
  · exact ⟨_, (slots i _).mpr ⟨old, present, rfl⟩, steps.walked _ old⟩

end PrepareSteps

/-- Clearing deferrals keeps who holds each row. -/
theorem RowsKept.of_clear_deferred (laws : TcpStorageLaws mem) {origin before after : Tcp M Bf Rn Rw Ow} {count : Usize}
    (held : RowsKept mem origin before)
    (countRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok count)
    (run : Tcp.clear_deferred mem before = ok after) : RowsKept mem origin after :=
  PrepareSteps.holders.clear_deferred laws held countRead run

end TcpLayerTopJoin
