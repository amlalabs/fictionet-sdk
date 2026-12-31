import UdpLayer.Top.NewWas
import StackProofs.Top.Glue.PollRowsReadInjectiveVec
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpCheckedBindFixed
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeRecv
import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Effect.Stack.SocketSetNew

/-! # The rows of a table on borrowed slices -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem borrow_rows_count (rows : Slice (Socket (Slice Meta) (Slice U8))) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok rows.len := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]

theorem borrow_rows_get (rows : Slice (Socket (Slice Meta) (Slice U8))) (at_ : Usize) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row rows at_ = ok rows.val[at_.val]? := by
  simp only [borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
    core.convert.AsRefMut, core.convert.AsRefMut.as_ref,
    Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    core.slice.Slice.get, core.slice.index.Usize.get, slice_getElem?_eq_val, Std.bind_ok]

theorem borrow_rows_count2 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count
      (mkSlice [rowA, rowB] (by simp)) = ok 2#usize :=
  (borrow_rows_count _).trans (congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, mkSlice_val])))

theorem borrow_rows_get0 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      (mkSlice [rowA, rowB] (by simp)) 0#usize = ok (some rowA) :=
  (borrow_rows_get _ _).trans (by rw [mkSlice_val]; rfl)

theorem borrow_rows_get1 (rowA rowB : Socket (Slice Meta) (Slice U8)) :
    (borrowUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.row
      (mkSlice [rowA, rowB] (by simp)) 1#usize = ok (some rowB) :=
  (borrow_rows_get _ _).trans (by rw [mkSlice_val]; rfl)

end StackGlue.Poll
