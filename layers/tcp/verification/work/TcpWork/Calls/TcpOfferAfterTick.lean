import TcpWork.Calls.PlanRow
import TcpWork.Keep.Offer
import TcpWork.Keep.RowWorkClose

/-! # Work of `Tcp.offer_after_tick`

The row read, ticked unless deferred (`tick_if_not_deferred`, a fixed
number of steps), read again, then planned at most twice (`plan_row`) or its
owed reset moved (`Tcp.offer_reset`). A row of a table with `RowWork` keeps
it through the tick, so each plan is within `planRowWorkOf`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- `Tcp.offer_after_tick` on a table whose rows have `RowWork R E F S`. -/
def offerAfterTickWorkOf (R E F S : Nat) : Nat := 135 + 2 * planRowWorkOf R E F S

variable {M Bf Rn Rw Ow : Type _} (mem : memory.Memory M Bf Rn Rw Ow)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.offer_after_tick.work (self : Tcp M Bf Rn Rw Ow) («at» : Std.Usize)
    (now eff : Std.U64) {R E' F S : Nat} (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.offer_after_tick mem self «at» now eff) (offerAfterTickWorkOf R E' F S) := by
  have hpr : ∀ (row : conn.Conn Bf Rn) key built now, RowWork R E' F S row →
      Bounded (plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now) (planRowWorkOf R E' F S) :=
    fun row key built now h => plan_row.work _ _ _ _ row key built now h
  have hk : ∀ (row : conn.Conn Bf Rn) key built now p c, RowWork R E' F S row →
      (plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now).run = ok (p, c) →
      RowWork R E' F S p.2.1 :=
    fun row key built now p c h hr => h.shrink (plan_row.keep hr)
  unfold Tcp.offer_after_tick offerAfterTickWorkOf
  generalize plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst = planRowF at hpr hk ⊢
  bound_walk
  bound_prep
  all_goals keep_walk_all
  all_goals keep_pairs
  all_goals keep_saturate
  all_goals first
    | scalar_tac
    | row_work_close hRows hW hk

end fictionet_layer_tcp.Counted
