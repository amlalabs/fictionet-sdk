import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.StackStorageSliceVec
import TcpLayer.Top.Calls.NewRowPlaces
import TcpLayer.Top.Calls.PlaceOfRow

/-! # The memory of the TCP rows of a host on vectors -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec
open TcpProtoSpec.HostCalls (rowPlaces)

set_option autoImplicit false

namespace SameVec

/-- The octets of a buffer on a vector. -/
theorem vec_view (storage : alloc.vec.Vec U8) : (TcpLayerTopInv.bufLaw vecTcpStorageLaws).view storage = storage.slice :=
  Library.ok_inj ((TcpLayerTopInv.bufLaw vecTcpStorageLaws).as_ref _).symm

theorem vec_runs_view (storage : alloc.vec.Vec assemble.Run) :
    (TcpLayerTopInv.runsLaw vecTcpStorageLaws).view storage = storage.slice :=
  Library.ok_inj ((TcpLayerTopInv.runsLaw vecTcpStorageLaws).as_ref _).symm

/-- A row that a host was made on has the sizes of the new host's row. -/
theorem rows_buffers {config : memory.Config} {arenas} {key : Std.Array U8 32#usize} {made}
    (new : Tcp.new vecTcpMemory config arenas key = ok (some made)) {rows : Usize}
    (counted : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok rows) {at_ : Nat}
    (inside : at_ < rows.val) :
    ∃ i row, vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row made.rows i = ok (some row) ∧
      (rowPlaces vecTcpMemory arenas.rows at_).receive_bytes.val = row.recv_buffer.storage.val.length ∧
      (rowPlaces vecTcpMemory arenas.rows at_).send_bytes.val = row.send_buffer.storage.val.length ∧
      (rowPlaces vecTcpMemory arenas.rows at_).early_runs.val = row.early.rows.val.length := by
  have count := (TcpTop.new_is vecTcpStorageLaws.rows new).count
  obtain rfl := Library.ok_inj ((vec_count made.rows).symm.trans (count.trans counted))
  obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = at_ :=
    ⟨.ofNatCore at_ (inside.trans made.rows.slice.len.hmax), UScalar.ofNatCore_val_eq _⟩
  have inside : i.val < made.rows.slice.val.length := by rwa [Slice.len_val] at inside
  have here := (vec_row made.rows i).trans (congrArg ok (List.getElem?_eq_getElem inside))
  refine ⟨i, _, here, ?_⟩
  rw [← TcpTop.new_row_places vecTcpStorageLaws new, TcpTop.row_has_places vecTcpStorageLaws here
    (places := ⟨_, _, _, _⟩) ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩]
  exact ⟨Slice.len_val _, Slice.len_val _, Slice.len_val _⟩

end SameVec
