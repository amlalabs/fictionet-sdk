import CoreProofs.Lemmas.StorageSliceVec
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import FictionetLayerTcp.Groups.Owed
import FictionetLayerTcp.Groups.memory_Arenas

/-! # What `Tcp::new` asks of what it is given

`Fits` is what `Tcp::new` asks of a configuration and the arenas it is given. Each field names the
check of `Tcp::new` (`crates/layers/tcp/src/lib.rs`) that reads it. `Counts` is what it needs of the row
table beside the storage laws. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- What `Tcp::new` asks of a row it is given, which `memory::row_fits` checks: the lengths of its
buffers and run tables. -/
structure RowFits (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (row : conn.Conn Bf Rn) : Prop where
  /-- The receive buffer has the configured length: a longer one is refused too. -/
  receive : ∀ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.recv_buffer.storage = ok b →
    b.length = config.receive_bytes.val
  /-- The send buffer has the configured length: a longer one is refused too. -/
  send : ∀ b, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok b →
    b.length = config.send_bytes.val
  /-- The table of the data received early holds the configured runs. -/
  early : ∀ r, mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref row.early.rows = ok r →
    config.early_runs.val ≤ r.length
  /-- The table of the data the peer says it holds (SACK) holds the configured runs. -/
  sacked : ∀ r, mem.coreconvertAsRefSelf_RunsSliceRunInst.as_ref row.sacked.rows = ok r →
    config.runs.val ≤ r.length

/-- The configuration and arenas `Tcp::new` takes. -/
structure Fits (mem : memory.Memory M Bf Rn Rw Ow) (config : memory.Config)
    (arenas : memory.Arenas M Bf Rn Rw Ow) : Prop where
  /-- `config.receive_bytes > MAX_HALF` refuses. -/
  receive_bytes : config.receive_bytes.val ≤ Usize.max / 2
  /-- `config.send_bytes > MAX_HALF` refuses. -/
  send_bytes : config.send_bytes.val ≤ Usize.max / 2
  /-- `arenas.rows.count() < need.rows` refuses. -/
  places : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n →
    config.connections.val ≤ n.val
  /-- `owed < need.owed`, `owed == 0` and `owed > MAX_HALF` refuse. -/
  owed : ∀ o, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref arenas.owed = ok o →
    config.resets.val ≤ o.length ∧ 0 < o.length ∧ o.length ≤ Usize.max / 2
  /-- `!memory::buffers_fit(&arenas.rows, &need)` refuses: every place below the count holds a row. -/
  populated : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n →
    ∀ i : Usize, i.val < n.val →
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some row)
  /-- `!memory::buffers_fit(&arenas.rows, &need)` refuses: every row present fits. -/
  rows : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n →
    ∀ i : Usize, i.val < n.val → ∀ row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some row) →
      RowFits mem config row

/-- **The row table can say how many places it has**: `count` returns for every table. The storage
laws do not say it. `Tcp::new` counts the rows it is given before anything else reads them. -/
def Counts (mem : memory.Memory M Bf Rn Rw Ow) : Prop :=
  ∀ t, ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n

/-- Core's row tables over lawful slice storage say how many places they have: an array, a slice, a
borrowed slice or a `Vec` (`arrays_count`, `slices_count`, `borrowed_slices_count`, `vecs_count`). -/
theorem blanket_counts {S T : Type} (r : core.convert.AsRef S (Slice T))
    (m : core.convert.AsMut S (Slice T)) (lawful : Machines.Storage.SliceLawful r m) (t : S) :
    ∃ n, (fictionet_core.layer.Rows.Blanket r m).count t = ok n := by
  obtain ⟨s, _, read, _⟩ := lawful t
  exact ⟨Slice.len s, by
    simp only [fictionet_core.layer.Rows.Blanket.count, read, bind_ok]⟩

theorem arrays_count {T : Type} (n : Usize) (t : Std.Array T n) :
    ∃ k, (fictionet_core.layer.Rows.Blanket (Std.Array.Insts.CoreConvertAsRefSlice T n)
      (Std.Array.Insts.CoreConvertAsMutSlice T n)).count t = ok k :=
  blanket_counts _ _ (Machines.Storage.sliceLawful_array T n) t

theorem slices_count {T : Type} (t : Slice T) :
    ∃ k, (fictionet_core.layer.Rows.Blanket (Slice.Insts.CoreConvertAsRefSlice T)
      (Slice.Insts.CoreConvertAsMutSlice T)).count t = ok k :=
  blanket_counts _ _ (Machines.Storage.sliceLawful_slice T) t

theorem borrowed_slices_count {T : Type} (t : Slice T) :
    ∃ k, (fictionet_core.layer.Rows.Blanket
      (core.convert.AsRefMut (Slice.Insts.CoreConvertAsRefSlice T))
      (core.convert.AsMutMut (Slice.Insts.CoreConvertAsMutSlice T))).count t = ok k :=
  blanket_counts _ _ (Machines.Storage.sliceLawful_mutSlice T) t

theorem vecs_count {T : Type} (t : alloc.vec.Vec T) :
    ∃ k, (fictionet_core.layer.Rows.Blanket (alloc.vec.Vec.Insts.CoreConvertAsRefSlice T)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice T)).count t = ok k :=
  blanket_counts _ _ (Machines.Storage.sliceLawful_vec T) t

end TcpTop
