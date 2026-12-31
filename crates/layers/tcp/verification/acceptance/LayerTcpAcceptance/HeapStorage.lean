import CoreProofs.Lemmas.StorageSliceVec
import TcpLayer.Top.Calls.New
import LayerTcpAcceptance.Discharged

/-! # Examples: the TCP layer on the heap

`heapMem` is the TCP layer's memory on `alloc::vec::Vec`: `net`'s `OwnedTcp`
(`crates/net/src/iface/owned.rs`). `heap_laws`: it keeps every storage law the release theorem asks for;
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

theorem heap_laws : TcpLayerTopInv.TcpStorageLaws heapMem where
  buf := Machines.Storage.sliceLawful_vec _
  runs := Machines.Storage.sliceLawful_vec _
  rows := Machines.Storage.rowsLawful_vec _
  owed := Machines.Storage.sliceLawful_vec _

theorem heap_counts : TcpTop.Counts heapMem := TcpTop.vecs_count

/-- A run table on four places of a vector. -/
def heapRuns : assemble.Runs (alloc.vec.Vec assemble.Run) :=
  { rows := { slice := noRuns.rows }, len := 0#usize, dropped := 0#u64 }

/-- `borrowRow` on vectors. -/
def heapRow : HeapRow :=
  { borrowRow with
    recv_buffer := { storage := { slice := buffer4096 }, start := 0#usize, len := 0#usize }
    send_buffer := { storage := { slice := buffer4096 }, start := 0#usize, len := 0#usize }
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

/-- What `net`'s crate example gives a new TCP host, on a device of IP MTU 1500. -/
def heapInit : TcpTop.TcpInit Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
    (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed) :=
  { config := borrowConfig, arenas := heapArenas, key := borrowKey
    cookieKey := none, deviceMtu := ⟨1500#u32, .inr ⟨by decide, by decide⟩⟩ }

theorem heapRow_fits : TcpTop.RowFits heapMem borrowConfig heapRow := by
  have octets : buffer4096.length = 4096 := by
    rw [Slice.length, buffer4096, Slice.from_val, List.length_replicate]
  have places : noRuns.rows.length = 4 := by
    rw [Slice.length, noRuns, runRows, Slice.from_val, List.length_replicate]
  refine
    { receive := fun b read => ?_, send := fun b read => ?_
      early := fun r read => ?_, sacked := fun r read => ?_ }
  · obtain rfl : buffer4096 = b := Library.ok_inj read
    rw [octets]
    rfl
  · obtain rfl : buffer4096 = b := Library.ok_inj read
    rw [octets]
    rfl
  · obtain rfl : noRuns.rows = r := Library.ok_inj read
    rw [places]
    exact le_rfl
  · obtain rfl : noRuns.rows = r := Library.ok_inj read
    rw [places]
    exact le_rfl

theorem heap_fits : TcpTop.Fits heapMem heapInit.config heapInit.arenas := by
  have counted : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows =
      ok (Slice.len heapArenas.rows.slice) := by
    have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count heapArenas.rows =
      ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows >>=
        fun s => ok (Slice.len s)) := rfl
    rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows =
      ok heapArenas.rows.slice from rfl, bind_tc_ok]
  have one : (Slice.len heapArenas.rows.slice).val = 1 := by
    rw [Slice.len_val, Slice.length, heapArenas, Slice.from_val]; rfl
  have half : 4096 ≤ Usize.max / 2 := by scalar_tac
  have first : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows
      0#usize = ok (some heapRow) := by
    have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows
        0#usize = ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows >>=
          fun s => core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s 0#usize) := rfl
    rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows =
      ok heapArenas.rows.slice from rfl, bind_tc_ok]
    show ok heapArenas.rows.slice[0#usize]? = ok (some heapRow)
    rfl
  refine
    { receive_bytes := half
      send_bytes := half
      places := fun n read => ?_
      owed := fun o read => ?_
      populated := fun n read i below => ?_
      rows := fun n read i below row found => ?_ }
  · obtain rfl := Library.ok_inj (counted.symm.trans read)
    rw [one]; decide
  · obtain rfl : owed4 = o := Library.ok_inj read
    have four : owed4.length = 4 := by rw [Slice.length, owed4, Slice.from_val, List.length_replicate]
    rw [four]
    exact ⟨by decide, by decide, by omega⟩
  · obtain rfl := Library.ok_inj (counted.symm.trans read)
    rw [one] at below
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by
      have zero : (0#usize : Usize).val = 0 := rfl
      omega)
    exact ⟨heapRow, first⟩
  · obtain rfl := Library.ok_inj (counted.symm.trans read)
    rw [one] at below
    obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by
      have zero : (0#usize : Usize).val = 0 := rfl
      omega)
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans found))
    exact heapRow_fits

/-- The constructor gives a host on the heap. -/
theorem heap_gives_host : ∃ s, TcpTop.startTcp heapMem heapInit = ok (some s) := by
  obtain ⟨o, made, fits⟩ := TcpTop.startTcp_some_iff heapMem heap_laws heap_counts heapInit
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (fits.mpr heap_fits)
  exact ⟨s, made⟩

end TcpLayerAcceptance
