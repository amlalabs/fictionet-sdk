import CoreProofs.Lemmas.RowsAgree
import CoreProofs.Lemmas.RowsGrown
import FictionetStack
import RfcFormTcpRowPlaces

/-! # What the memory of the table of TCP sockets promises

A table may grow at a request, and gives a row memory of the size asked for, or refuses to. Neither changes a row
that is there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpProtoSpec.HostCalls (MemoryHas RowPlaces)

set_option autoImplicit false

namespace StackEffect.StorageSliceVec

/-- What `TcpMemory::grow` leaves of the rows and the entries: one more CLOSED row that has no memory and one more empty
entry when it answers `more`, and otherwise what there was. -/
structure TcpGrown {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O) (rows : C) (entries : TE) (more : Bool)
    (rows' : C) (entries' : TE) : Prop where
  rows : ∃ added, added.length = more.toNat ∧
    RowsGrown tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows rows' added ∧
    ∀ row ∈ added, ∃ receive send early scoreboard flights,
      MemoryHas tcp.fictionet_layer_tcpmemoryMemoryInst receive send early scoreboard ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ ∧
      fictionet_layer_tcp.conn.Conn.closed_with_flight
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
        tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
        receive send early scoreboard flights = ok row
  entries : ∀ old, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref entries = ok old →
    ∃ new, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref entries' = ok new ∧
      new.val = old.val ++ List.replicate more.toNat sockets.TcpEntry.EMPTY

/-- The size of a connection's memory that has these places. -/
abbrev memoryPlaces (places : sockets.layout.TcpPlaces) : RowPlaces :=
  ⟨places.receive, places.send, places.early, places.scoreboard⟩

/-- What the memory of a table of TCP sockets keeps. -/
structure TcpMemoryLaws {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O) : Prop where
  /-- Whether a row takes its memory at an open is one answer. -/
  atOpen : ∃ whether, tcp.AT_OPEN = ok whether
  /-- The table may grow, or refuse to, at any request. -/
  grow : ∀ rows entries, ∃ more rows' entries', tcp.grow rows entries = ok (more, rows', entries') ∧
    TcpGrown tcp rows entries more rows' entries'
  /-- Memory for one row comes with the places asked for, or is refused, and the rows read as before. Where a row takes
  its memory at an open, memory that has no place is there without a request. -/
  rowMemory : ∀ rows (places : sockets.layout.TcpPlaces), ∃ memory rows', tcp.row_memory rows places = ok (memory, rows') ∧
    RowsAgree tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' rows ∧
    (∀ given, memory = some given → MemoryHas tcp.fictionet_layer_tcpmemoryMemoryInst given.receive given.send given.early
      given.scoreboard (memoryPlaces places)) ∧
    (tcp.AT_OPEN = ok true → places = sockets.layout.TcpPlaces.NONE → memory.isSome ∧ rows' = rows)

end StackEffect.StorageSliceVec
