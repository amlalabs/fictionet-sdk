import TcpWork.Calls.TcpOfferAfterTick
import TcpWork.Explore.ShrinkWalk

/-! # Work of `Tcp.offer`

The row read; a row due for a tick goes to `Tcp.offer_after_tick`, any other
row owing a segment is planned at most twice (`plan_row`) or its owed reset
moved (`Tcp.offer_reset`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- `Tcp.offer` on a table whose rows have `RowWork R E F S`. -/
def offerWorkOf (R E F S : Nat) : Nat := 245 + 2 * planRowWorkOf R E F S

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

include hRows in
theorem Tcp.offer.work (self : Tcp M Bf Rn Rw Ow) («at» : Std.Usize) (now : Std.U64)
    {R E' F S : Nat} (hW : RowsWork mem R E' F S self) :
    Bounded (Tcp.offer mem self «at» now) (offerWorkOf R E' F S) := by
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
  have hoat : ∀ (s : Tcp M Bf Rn Rw Ow) «at» now eff, RowsWork mem R E' F S s →
      Bounded (Tcp.offer_after_tick mem s «at» now eff) (offerAfterTickWorkOf R E' F S) :=
    fun s «at» now eff h => Tcp.offer_after_tick.work mem hRows s «at» now eff h
  unfold Tcp.offer offerWorkOf
  generalize plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst = planRowF at hpr hk ⊢
  unfold offerAfterTickWorkOf at hoat
  generalize Tcp.offer_after_tick mem = oatF at hoat ⊢
  bound_walk
  bound_prep
  all_goals (try subst_vars)
  all_goals (try keep_state_subst)
  all_goals first
    | scalar_tac
    | row_work_close hRows hW hk
    | exact TableWork.keeps hW (by table_chain hRows; all_goals (keep_unfold; omega))

end fictionet_layer_tcp.Counted
