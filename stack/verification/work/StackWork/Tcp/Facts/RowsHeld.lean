import TcpWork.Hosts.RowsHeld
import TcpLayer.Inv.TopInv.OfFrame

/-! # The rows of the host as a held table

A host whose rows count `n` and whose every slot's row satisfies `P` holds its
table (`RowsHeld`): over lawful rows there is no row from the count on, so a
row read at any place is a slot's. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

theorem rowsHeld_of_slots (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    {P : conn.Conn Bf Rn → Prop} (hP : ∀ i row, SlotSome mem s i row → P row) :
    Counted.RowsHeld mem P n s.rows := by
  refine ⟨hn, fun i row hr => hP i row ⟨n, hn, ?_, hr⟩⟩
  by_contra hlt
  have := hRows.2.2.1 s.rows n i hn (by omega)
  rw [this] at hr
  simp only [ok.injEq, reduceCtorEq] at hr

end StackWork.Tcp
