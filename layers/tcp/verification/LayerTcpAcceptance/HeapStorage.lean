import CoreProofs.Lemmas.StorageSliceVec
import TcpLayer.Top.Calls.New
import LayerTcpAcceptance.Discharged

/-! # Examples: the TCP layer on the heap

`heapMem` is the TCP layer's memory on `alloc::vec::Vec`: `net`'s `OwnedTcp`
(`net/src/iface/owned.rs`). `heap_laws`: it keeps every storage law the release theorem asks for;
`heap_counts`: its row table says how many places it has.
`heap_gives_host`: `TcpTop.startTcp` gives a host there, with the limits of `net`'s crate example
on a device of IP MTU 1500. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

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

/-- What `net`'s crate example gives a new TCP host, on a device of IP MTU 1500. -/
def heapInit : TcpTop.TcpInit Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
    (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed) :=
  { config := borrowConfig, arenas := heapArenas, key := borrowKey
    cookieKey := none, deviceMtu := ⟨1500#u32, .inr ⟨by decide, by decide⟩⟩ }

theorem heapRuns_capacity :
    assemble.Runs.capacity heapMem.coreconvertAsRefSelf_RunsSliceRunInst
      heapMem.coreconvertAsMutSelf_RunsSliceRunInst heapRuns = ok 4#usize := by
  have len : Slice.len noRuns.rows = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, Slice.length, noRuns, runRows, Slice.from_val, List.length_replicate]
    rfl
  rw [TcpEffect.runs_capacity_eq,
    show heapMem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref heapRuns.rows = ok noRuns.rows from rfl,
    bind_ok, len]

theorem heapRow_fits :
    memory.row_fits heapMem.coreconvertAsRefSelf_BufferSliceU8Inst
      heapMem.coreconvertAsMutSelf_BufferSliceU8Inst heapMem.coreconvertAsRefSelf_RunsSliceRunInst
      heapMem.coreconvertAsMutSelf_RunsSliceRunInst heapRow (TcpEffect.layoutOf borrowConfig) =
        ok true := by
  have cap : ∀ r : ring.Ring (alloc.vec.Vec U8), r.storage = { slice := buffer4096 } →
      ring.Ring.capacity heapMem.coreconvertAsRefSelf_BufferSliceU8Inst
        heapMem.coreconvertAsMutSelf_BufferSliceU8Inst r = ok 4096#usize := by
    intro r hr
    rw [TcpEffect.capacity_eq (s := buffer4096) (by rw [hr]; rfl), buffer4096_len]
  refine (TcpEffect.row_fits_effect _ _ _ _ _ _ _).mpr
    (.runs (rx := 4096#usize) (tx := 4096#usize) (scale := TcpEffect.shiftForValue 4096#usize)
      (early := 4#usize) (sacked := 4#usize)
      (capacities := { recv_read := cap _ rfl, send_read := cap _ rfl })
      (bounds := ?_)
      (shifts := { actual_read := TcpEffect.shift_for_eq _, requested_read := TcpEffect.shift_for_eq _ })
      (early_read := heapRuns_capacity) (sacked_read := heapRuns_capacity) (result := by decide))
  have most : 4096 ≤ TcpEffect.maxHalf.val := by rw [TcpEffect.maxHalf_val]; scalar_tac
  exact { recv_min := le_refl _, recv_max := most, send_min := le_refl _, send_max := most }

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
  refine
    { receive_bytes := half
      send_bytes := half
      places := fun n read => ?_
      owed := fun o read => ?_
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
    have first : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows
        0#usize = ok (some heapRow) := by
      have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row heapArenas.rows
          0#usize = ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows >>=
            fun s => core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s 0#usize) := rfl
      rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref heapArenas.rows =
        ok heapArenas.rows.slice from rfl, bind_tc_ok]
      show ok heapArenas.rows.slice[0#usize]? = ok (some heapRow)
      rfl
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans found))
    exact heapRow_fits

/-- The constructor gives a host on the heap. -/
theorem heap_gives_host : ∃ s, TcpTop.startTcp heapMem heapInit = ok (some s) := by
  obtain ⟨o, made, fits⟩ := TcpTop.startTcp_some_iff heapMem heap_laws heap_counts heapInit
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (fits.mpr heap_fits)
  exact ⟨s, made⟩

end TcpLayerAcceptance
