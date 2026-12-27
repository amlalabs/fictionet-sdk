import TcpLayer.Inv.TopInv.RowsInv

/-! # The row that `row_mut` selects, and the table once a row is put back -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataUserHelpers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem selected_row (laws : TcpStorageLaws mem) {rows : Rw} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (some row, back)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row) ∧
      ∀ next, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back (some next)) =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows ∧
        (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some next)) j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows j) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some next)) i = ok (some next) := by
  obtain ⟨found, _, seen, again⟩ := laws.rows.1 rows i
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj (again.symm.trans place)
  refine ⟨seen, fun next => ?_⟩
  obtain ⟨count, others⟩ := laws.rows.2.1 rows i row back place next
  exact ⟨count, fun j other => (others j).trans (ite_eq_right other), (others i).trans (ite_eq_left rfl)⟩

end TcpLayerTopDataUserHelpers
