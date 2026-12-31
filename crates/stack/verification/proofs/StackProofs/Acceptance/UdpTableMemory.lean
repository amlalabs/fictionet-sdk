import CoreProofs.Lemmas.RowsAgree
import CoreProofs.Lemmas.RowsGrown
import FictionetStack
import UdpLayer.Top.UnboundRow

/-! # What the memory of the table of UDP sockets promises

A table may grow at a request, and gives a row queues of the size asked for, or refuses to. Neither changes a row that
is there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect.StorageSliceVec

variable {UM UE U P Rows Addr : Type}

/-- What `UdpMemory::grow` leaves of the rows and the entries: one more unbound row that has no memory and one more empty
entry when it answers `more`, and otherwise what there was. -/
structure UdpGrown (udp : sockets.UdpMemory UM UE U P Rows Addr) (rows : Rows) (entries : UE) (more : Bool)
    (rows' : Rows) (entries' : UE) : Prop where
  rows : ∃ added, added.length = more.toNat ∧
    RowsGrown udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst rows rows' added ∧
    ∀ row ∈ added, UdpLayerSim.UnboundRow udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst ⟨0#usize, 0#usize⟩ row
  entries : ∀ old, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries = ok old →
    ∃ new, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref entries' = ok new ∧
      new.val = old.val ++ List.replicate more.toNat sockets.UdpEntry.EMPTY

/-- What the memory of a table of UDP sockets keeps. -/
structure UdpMemoryLaws (udp : sockets.UdpMemory UM UE U P Rows Addr) : Prop where
  /-- Whether a row takes its queues at an open is one answer. -/
  atOpen : ∃ whether, udp.AT_OPEN = ok whether
  /-- The table may grow, or refuse to, at any request. -/
  grow : ∀ rows entries, ∃ more rows' entries', udp.grow rows entries = ok (more, rows', entries') ∧
    UdpGrown udp rows entries more rows' entries'
  /-- Queues for one row come with the sizes asked for, or are refused, and the rows read as before. Where a row takes
  its queues at an open, queues that have no place are there without a request. -/
  rowMemory : ∀ rows (sizes : QueueSizes), ∃ memory rows', udp.row_memory rows sizes = ok (memory, rows') ∧
    RowsAgree udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst rows' rows ∧
    (∀ given, memory = some given → UdpLayerSim.HasSizes
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst given sizes.entries.val
      sizes.payload_bytes.val) ∧
    (udp.AT_OPEN = ok true → sizes = QueueSizes.NONE → memory.isSome ∧ rows' = rows)

end StackEffect.StorageSliceVec
