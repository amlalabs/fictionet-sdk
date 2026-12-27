import TcpWork.Calls.PlanRow
import TcpWork.Keeps.TcpOfferAfterTick
import TcpWork.Keeps.TickIfNotDeferred
import TcpWork.Keeps.PlanRow
import TcpWork.Explore.RowWorkClose

/-! # Work of `Tcp.offer_after_tick`

The row read, ticked unless it was put off (`tick_if_not_deferred`, a fixed
number of steps), read again, then planned at most twice (`plan_row`) or its
owed reset moved (`Tcp.offer_reset`). A row of a table with `RowWork` keeps
it through the tick, so each plan is within `planRowWorkOf`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- `Tcp.offer_after_tick` on a table whose rows have `RowWork R E F S`. -/
def offerAfterTickWorkOf (R E F S : Nat) : Nat := 163 + 2 * planRowWorkOf R E F S

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.offer_after_tick.work (self : Tcp M Bf Rn Rw Ow) («at» : Std.Usize)
    (now eff : Std.U64) {R E' F S : Nat} (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.offer_after_tick mem self «at» now eff) (offerAfterTickWorkOf R E' F S) := by
  have hpr : ∀ (row : conn.Conn Bf Rn) key micros built now, RowWork R E' F S row →
      Bounded (plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now) (planRowWorkOf R E' F S) :=
    fun row key _ built now h => plan_row.work _ _ _ _ row key built now h
  have hk : ∀ (row : conn.Conn Bf Rn) key micros built now p c, RowWork R E' F S row →
      (plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row key micros built now).run = ok (p, c) →
      RowWork R E' F S p.2.1 :=
    fun _ _ _ _ _ _ _ h hr => h.shrink (plan_row.keeps hr)
  -- What the walk's saturation reads off the runs: the tick keeps the row it
  -- ticks shrinking, and the table written back is the same in both arms of
  -- the flags' `if`.
  have htick : ∀ (r : conn.Conn Bf Rn) n p c,
      (tick_if_not_deferred mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst r n).run = ok (p, c) → Shrinks r p.2 :=
    fun _ _ _ _ h => tick_if_not_deferred.keeps h
  have htable : ∀ (rep : Bool) (x : Rw) (y : Bool) (v : Rw × Bool) (c : Nat),
      (if rep = true then _root_.Counted.C.pure (x, true)
        else _root_.Counted.C.pure (x, y)).run = ok (v, c) → v.1 = x := by
    intro rep x y v c h
    cases rep <;> (obtain ⟨rfl, -⟩ := _root_.Counted.run_pure_value_ok h; rfl)
  unfold Tcp.offer_after_tick offerAfterTickWorkOf
  generalize plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst = planRowF at hpr hk ⊢
  bound_walk
  bound_prep
  all_goals (try subst_vars)
  all_goals first
    | scalar_tac
    | row_work_close hRows hW hk

end fictionet_layer_tcp.Counted
