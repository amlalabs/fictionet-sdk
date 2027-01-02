import CoreProofs.Lemmas.StorageSliceVec
import FictionetNet
import StackProofs.Lemmas.SameVec

/-! # A table that grows, read and written as a slice

The one place the bodies of `Table` and of `OnHeap` are opened. -/

open Aeneas Aeneas.Std Result
open Machines.Storage SameVec
open fictionet_block.table (Table)
open fictionet_net.iface.heap (OnHeap)

set_option autoImplicit false

namespace NetCalls

variable {T A G : Type}

theorem table_as_ref (t : Table T A) : Table.Insts.CoreConvertAsRefSlice.as_ref t = ok t.written.slice := by
  unfold Table.Insts.CoreConvertAsRefSlice.as_ref
  rfl

theorem table_as_mut (t : Table T A) :
    Table.Insts.CoreConvertAsMutSlice.as_mut t = ok (t.written.slice, fun s => { t with written := ⟨s⟩ }) := by
  unfold Table.Insts.CoreConvertAsMutSlice.as_mut fictionet_block.room.Room.get_mut
  exact thenOk (thenOk rfl rfl) rfl

theorem table_lawful (T A : Type) :
    SliceLawful (Table.Insts.CoreConvertAsRefSlice T A) (Table.Insts.CoreConvertAsMutSlice T A) :=
  fun t => ⟨_, _, table_as_ref t, table_as_mut t, fun _ _ => table_as_ref _⟩

theorem on_heap_as_ref (t : OnHeap T A G) : OnHeap.Insts.CoreConvertAsRefSlice.as_ref t = ok t.table.written.slice := by
  unfold OnHeap.Insts.CoreConvertAsRefSlice.as_ref
  exact table_as_ref t.table

theorem on_heap_as_mut (t : OnHeap T A G) : OnHeap.Insts.CoreConvertAsMutSlice.as_mut t =
    ok (t.table.written.slice, fun s => { t with table := { t.table with written := ⟨s⟩ } }) := by
  unfold OnHeap.Insts.CoreConvertAsMutSlice.as_mut
  exact thenOk (table_as_mut t.table) rfl

theorem on_heap_lawful (T A G : Type) :
    SliceLawful (OnHeap.Insts.CoreConvertAsRefSlice T A G) (OnHeap.Insts.CoreConvertAsMutSlice T A G) :=
  fun t => ⟨_, _, on_heap_as_ref t, on_heap_as_mut t, fun _ _ => on_heap_as_ref _⟩

theorem on_heap_keeps (T A G : Type) : SliceKeeps (OnHeap.Insts.CoreConvertAsMutSlice T A G) := by
  intro t s back run
  cases Library.ok_inj ((on_heap_as_mut t).symm.trans run)
  rfl

/-- The rows of a table on a heap. -/
abbrev onHeapRows (T A G : Type) : fictionet_core.layer.Rows (OnHeap T A G) T :=
  fictionet_core.layer.Rows.Blanket (OnHeap.Insts.CoreConvertAsRefSlice T A G) (OnHeap.Insts.CoreConvertAsMutSlice T A G)

theorem on_heap_row (t : OnHeap T A G) (i : Usize) :
    (onHeapRows T A G).row t i = ok t.table.written.slice.val[i.val]? :=
  thenOk (on_heap_as_ref t) rfl

theorem on_heap_count (t : OnHeap T A G) : (onHeapRows T A G).count t = ok t.table.written.slice.len :=
  thenOk (on_heap_as_ref t) rfl

/-- A row written in its place leaves the heap that the table grows from. -/
theorem on_heap_write_heap {t : OnHeap T A G} {i : Usize} {old : Option T} {back : Option T → OnHeap T A G} (new : Option T)
    (run : (onHeapRows T A G).row_mut t i = ok (old, back)) : (back new).heap = t.heap := by
  obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj ((on_heap_as_mut t).symm.trans read)
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

/-- One more value, while there is a place. -/
theorem table_push {t : Table T A} (place : t.written.len < t.size) (value : T) :
    ∃ t', Table.push t value = ok (.Ok (), t') ∧ t'.written.slice.val = t.written.slice.val ++ [value] ∧ t'.size = t.size := by
  obtain ⟨written, run, is⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec t.written value (by scalar_tac))
  refine ⟨{ t with written }, ?_, is, rfl⟩
  unfold Table.push fictionet_block.room.Room.push
  exact thenOk ((ite_eq_left place).trans (thenOk run rfl)) rfl

/-- A block opened as a table: every place has a value. -/
theorem table_of_block (block : alloc.vec.Vec T) :
    Table.Insts.CoreConvertFromBlock.from (A := A) block = ok ⟨block, block.len⟩ := by
  unfold Table.Insts.CoreConvertFromBlock.from
  exact thenOk rfl rfl

end NetCalls
