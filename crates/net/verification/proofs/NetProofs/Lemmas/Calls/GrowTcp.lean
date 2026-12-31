import NetProofs.Lemmas.Calls.HeapOffers
import NetProofs.Lemmas.Calls.OwnedMemory
import NetProofs.Lemmas.Calls.RowMemory
import TcpLayer.Top.Clone

/-! # Memory for a TCP socket, and one more place for one

What `tcp_memory` and `tcp_row` give on a heap that keeps no log, and the laws of storage that follow for `row_memory`
and `grow`. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage NetAccept SameVec StackGlue.Poll StackEffect.StorageSliceVec
open TcpProtoSpec.HostCalls (MemoryHas)
open fictionet_block.table (Table)
open fictionet_net.iface.heap (OnHeap)
open sockets.layout (TcpPlaces)

set_option autoImplicit false

namespace NetCalls

variable {A G : Type} {heap : fictionet_net.iface.heap.Heap G A} {refusals : G → Nat}

/-- New memory has the places asked for. -/
theorem new_row_memory_has (places : TcpPlaces) :
    MemoryHas (ownedTcp heap).fictionet_layer_tcpmemoryMemoryInst (newRowMemory places).receive (newRowMemory places).send
      (newRowMemory places).early (newRowMemory places).scoreboard
      (memoryPlaces places) :=
  ⟨⟨_, rfl, same_len _ _⟩, ⟨_, rfl, same_len _ _⟩, ⟨_, rfl, same_len _ _⟩, _, rfl, same_len _ _⟩

private theorem no_places : memoryPlaces TcpPlaces.NONE = ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ := by
  rw [TcpPlaces.NONE]

/-- **`tcp_memory`**: new memory, or a refusal; none is refused that has no place. -/
theorem tcp_memory_offers (grows : Grows heap) (places : TcpPlaces) (g : G) :
    Offers heap refusals g (fictionet_net.iface.owned.tcp_memory heap g places) (· = newRowMemory places)
      (heap.LATER = ok true ∧ places = TcpPlaces.NONE) := by
  unfold fictionet_net.iface.owned.tcp_memory
  refine ((places_offers grows (fun _ => rfl) g _ _).unsure (.imp_right fun none_ => by rw [none_, TcpPlaces.NONE])).next (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows ((places_offers grows (fun _ => rfl) g _ _).unsure (.imp_right fun none_ => by rw [none_, TcpPlaces.NONE])) (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows ((places_offers grows TcpClone.run_copies g _ _).unsure (.imp_right fun none_ => by rw [none_, TcpPlaces.NONE])) (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows ((places_offers grows TcpClone.run_copies g _ _).unsure (.imp_right fun none_ => by rw [none_, TcpPlaces.NONE])) (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows ((places_offers grows TcpClone.run_copies g _ _).unsure (.imp_right fun none_ => by rw [none_, TcpPlaces.NONE])) (fun _ => rfl) ?_
  rintro _ g rfl
  exact ⟨_, g, rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **`tcp_row`**: a closed row on new memory, or a refusal. -/
theorem tcp_row_offers (grows : Grows heap) {places : TcpPlaces} {row : HeapTcpRow} (made : closedOn places = ok row)
    (g : G) : Offers heap refusals g (fictionet_net.iface.owned.tcp_row heap g places) (· = row)
      (heap.LATER = ok true ∧ places = TcpPlaces.NONE) := by
  unfold fictionet_net.iface.owned.tcp_row
  refine (tcp_memory_offers grows places g).next (fun _ => rfl) ?_
  rintro _ g rfl
  exact ⟨_, g, thenOk made rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **`grow_tcp`**: with `true` there is one more closed row, which has no memory, and one more empty entry, and with
`false` there is what there was: then the heap refused a request, or a table is as long as a `usize` counts. -/
theorem grow_tcp_run (grows : Grows heap) (rows : OnHeap HeapTcpRow A G) (entries : Table sockets.TcpEntry A) :
    ∃ row, closedOn TcpPlaces.NONE = ok row ∧ ∃ more rows' entries',
      fictionet_net.iface.owned.grow_tcp heap rows entries = ok (more, rows', entries') ∧
      rows'.table.written.slice.val = rows.table.written.slice.val ++ List.replicate more.toNat row ∧
      entries'.written.slice.val = entries.written.slice.val ++ List.replicate more.toNat sockets.TcpEntry.EMPTY ∧
      (CountsRefusals heap refusals → refusals rows.heap ≤ refusals rows'.heap ∧
        (more = false → Usize.max ≤ rows.table.written.len.val ∨
          Usize.max ≤ entries.written.len.val ∨ refusals rows.heap < refusals rows'.heap)) := by
  obtain ⟨row, made, -⟩ := closed_on TcpPlaces.NONE
  unfold fictionet_net.iface.owned.grow_tcp
  exact ⟨row, made, tables_grow grows (tcp_row_offers grows made) (fun _ _ _ => rfl)
    (fun _ row entry => by simp [row, entry, core.result.Result.is_ok]) rows entries⟩

/-- **The two tables of TCP grow, or stay as they were, and memory for one row comes as it was asked for, or is
refused.** -/
theorem owned_tcp_memory (grows : Grows heap) : TcpMemoryLaws (ownedTcp heap) where
  atOpen := owned_tcp_at_open heap ▸ grows.later
  grow rows entries := by
    obtain ⟨row, made, more, rows', entries', run, rowsAre, entriesAre, -⟩ :=
      grow_tcp_run (refusals := fun _ => 0) grows rows entries
    refine ⟨more, rows', entries', run, ⟨_, List.length_replicate, rows_grown (on_heap_as_ref rows) (on_heap_as_ref rows')
      rowsAre, fun row' mem => ?_⟩, fun old read => ?_⟩
    · obtain rfl := (List.mem_replicate.mp mem).2
      exact ⟨_, _, _, _, _, no_places ▸ new_row_memory_has TcpPlaces.NONE, made⟩
    · cases Library.ok_inj ((table_as_ref entries).symm.trans read)
      exact ⟨_, table_as_ref entries', entriesAre⟩
  rowMemory rows places := by
    obtain ⟨memory, g, run, is, -, sure⟩ := tcp_memory_offers (refusals := fun _ => 0) grows places rows.heap
    exact ⟨memory, { rows with heap := g }, thenOk run rfl, ⟨rfl, fun _ => rfl⟩,
      fun given some_ => is given some_ ▸ new_row_memory_has places, fun later none_ =>
        (sure ⟨(owned_tcp_at_open heap).symm.trans later, none_⟩).imp_right fun same => by rw [same]⟩

end NetCalls
