import CoreProofs.Lemmas.StorageSliceVec
import TcpLayer.Top.Calls.New
import LayerTcpAcceptance.Discharged

/-! # Examples: the TCP layer on the heap

`heapMem` is the TCP layer's memory on `alloc::vec::Vec`: `net`'s `OwnedTcp`
(`crates/net/src/iface/owned.rs`), on an allocator that gives each larger table
of sent packets. `heap_laws`: it keeps every storage law the release theorem asks for;
`heap_counts`: its row table says how many places it has.
`heap_gives_host`: `TcpTop.startTcp` gives a host there, with the limits of `net`'s crate example
on a device of IP MTU 1500. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- A connection on buffers and run tables that are vectors. -/
abbrev HeapRow := conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)

/-- The TCP layer's memory on vectors: `net`'s `OwnedTcp`. -/
def heapMem :
    memory.Memory Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) (alloc.vec.Vec HeapRow)
      (alloc.vec.Vec Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_BufferSliceU8Inst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  coreconvertAsRefSelf_RunsSliceRunInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_RunsSliceRunInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  fictionet_corelayerPlacesSelf_RowsConnInst :=
    fictionet_core.layer.Places.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice _)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice _)
  coreconvertAsRefSelf_OwedSliceOwedInst := alloc.vec.Vec.Insts.CoreConvertAsRefSlice _
  coreconvertAsMutSelf_OwedSliceOwedInst := alloc.vec.Vec.Insts.CoreConvertAsMutSlice _
  more_sent rows runs :=
    ok (some { slice := Slice.from (List.replicate runs.val assemble.Run.EMPTY) (by simp; scalar_tac) }, rows)

theorem heap_laws : TcpLayerTopInv.TcpStorageLaws heapMem where
  buf := Machines.Storage.sliceLawful_vec _
  runs := Machines.Storage.sliceLawful_vec _
  rows := Machines.Storage.rowsLawful_vec _
  owed := Machines.Storage.sliceLawful_vec _
  more rows _ := ⟨_, rows, rfl, .refl _ rows⟩

theorem heap_counts : TcpTop.Counts heapMem := TcpTop.vecs_count

/-- A run table on four places of a vector. -/
def heapRuns : assemble.Runs (alloc.vec.Vec assemble.Run) :=
  { rows := { slice := noRuns.rows }, len := 0#usize, dropped := 0#u64 }

/-- `borrowRow` on vectors. -/
def heapRow : HeapRow :=
  { borrowRow with
    recv_buffer := { storage := { slice := buffer4096 }, size := 4096#usize, start := 0#usize, len := 0#usize }
    send_buffer := { storage := { slice := buffer4096 }, size := 4096#usize, start := 0#usize, len := 0#usize }
    early := heapRuns
    sacked := heapRuns
    flight := TcpEffect.flightNew none }

def heapArenas :
    memory.Arenas Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) (alloc.vec.Vec HeapRow)
      (alloc.vec.Vec Owed) :=
  { rows := { slice := Slice.from [heapRow] (by simp; scalar_tac) }, owed := { slice := owed4 } }

/-- Memory without an octet, whatever is asked for: for runs in which no settlement names a size. -/
def heapMemoryOf (_ : RowPlaces) : Option (memory.RowMemory (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)) :=
  some { receive := ⟨.new _⟩, send := ⟨.new _⟩, early := ⟨.new _⟩, scoreboard := ⟨.new _⟩, flights := ⟨.new _⟩ }

/-- A vector of rows counts its rows. -/
theorem heap_count (rows : alloc.vec.Vec HeapRow) :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok (Slice.len rows.slice) := by
  have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
    ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows >>= fun s => ok (Slice.len s)) := rfl
  rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows = ok rows.slice from rfl,
    bind_tc_ok]

/-- A place of a vector of rows holds the row there. -/
theorem heap_row (rows : alloc.vec.Vec HeapRow) (at_ : Usize) :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok rows.slice[at_]? := by
  have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ =
    ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows >>=
      fun s => core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s at_) := rfl
  rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows = ok rows.slice from rfl,
    bind_tc_ok]
  rfl

theorem heapArenas_count :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows = ok 1#usize := by
  refine (heap_count _).trans (congrArg ok (UScalar.eq_of_val_eq ?_))
  rw [Slice.len_val, Slice.length, heapArenas, Slice.from_val]
  rfl

theorem heapArenas_row :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows 0#usize = ok (some heapRow) :=
  (heap_row _ _).trans rfl

/-- What `net`'s crate example gives a new TCP host, on a device of IP MTU 1500. -/
def heapInit : TcpTop.TcpInit Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
    (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed) :=
  { config := borrowConfig, arenas := heapArenas, key := borrowKey
    cookieKey := none, deviceMtu := ⟨1500#u32, .inr ⟨by decide, by decide⟩⟩ }

theorem heapRow_fits : TcpTop.RowFits heapMem heapRow := by
  have fits (b : Slice U8) (read : ok buffer4096 = ok b) : b.length ≤ Usize.max / 2 := by
    rw [← Library.ok_inj read, Slice.length, buffer4096, Slice.from_val, List.length_replicate]
    scalar_tac
  exact { receive := fits, send := fits }

theorem heap_fits : TcpTop.Fits heapMem heapInit.config heapInit.arenas := by
  refine
    { places := fun n read => ?_
      owed := fun o read => ?_
      populated := fun n read i below => ?_
      rows := fun n read i below row found => ?_ }
  · obtain rfl := Library.ok_inj (heapArenas_count.symm.trans read)
    decide
  · obtain rfl : owed4 = o := Library.ok_inj read
    have four : owed4.length = 4 := by rw [Slice.length, owed4, Slice.from_val, List.length_replicate]
    rw [four]
    exact ⟨by decide, by decide, by scalar_tac⟩
  · obtain rfl := Library.ok_inj (heapArenas_count.symm.trans read)
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp below)
    exact ⟨heapRow, heapArenas_row⟩
  · obtain rfl := Library.ok_inj (heapArenas_count.symm.trans read)
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (Nat.lt_one_iff.mp below)
    obtain rfl := Option.some.inj (Library.ok_inj (heapArenas_row.symm.trans found))
    exact heapRow_fits

/-- The constructor gives a host on the heap. -/
theorem heap_gives_host : ∃ s, TcpTop.startTcp heapMem heapInit = ok (some s) := by
  obtain ⟨o, made, fits⟩ := TcpTop.startTcp_some_iff heapMem heap_laws heap_counts heapInit
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (fits.mpr heap_fits)
  exact ⟨s, made⟩

end TcpLayerAcceptance
