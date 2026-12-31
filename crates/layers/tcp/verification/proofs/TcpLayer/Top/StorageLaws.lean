import CoreProofs.Lemmas.RowsAgree
import FictionetLayerTcp
import StorageLaws

/-! # What TCP asks of the storage it is given

The laws of the buffers, runs, rows and owed resets behind a `memory.Memory`. The statements on
TCP's Top take them for the storage of their caller. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- The four `StorageLaws` for `memory.Memory M Bf Rn Rw Ow`, and what a request for more runs
keeps. -/
structure TcpStorageLaws (mem : memory.Memory M Bf Rn Rw Ow) : Prop where
  buf : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
  runs : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
  rows : Machines.Storage.RowsLawful
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  owed : Machines.Storage.SliceLawful
    mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst
  /-- More runs are given or refused at any request, and the rows read as before. -/
  more : ∀ rows runs, ∃ answer rows', mem.more_sent rows runs = ok (answer, rows') ∧
    Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' rows

/-- Both views of a row read the same optional value. -/
theorem TcpStorageLaws.read_row_mut {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (table : Rw) (at_ : Usize) :
    let rows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    ∃ value back, rows.row table at_ = ok value ∧ rows.row_mut table at_ = ok (value, back) :=
  laws.rows.1 table at_

/-- Replacing an occupied row keeps the count and the contents of the other rows. -/
theorem TcpStorageLaws.write_row_mut {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (table : Rw) (at_ : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table at_ = ok (some row, back))
    (replacement : conn.Conn Bf Rn) :
    let rows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
    rows.count (back (some replacement)) = rows.count table ∧
      ∀ other, rows.row (back (some replacement)) other =
        if other = at_ then ok (some replacement) else rows.row table other :=
  laws.rows.2.1 table at_ row back read replacement

/-- Writing an empty value back into a vacant row preserves the table. -/
theorem TcpStorageLaws.keep_vacant_row {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (table : Rw) (at_ : Usize) (back : Option (conn.Conn Bf Rn) → Rw)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut table at_ = ok (none, back)) :
    back none = table :=
  laws.rows.2.2.2 table at_ back read

end TcpLayerTopInv
