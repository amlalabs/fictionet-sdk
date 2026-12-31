import NetProofs.Lemmas.Calls.HeapOffers
import NetProofs.Lemmas.Calls.OwnedMemory
import NetProofs.Lemmas.Calls.QueueMemory
import UdpLayer.Top.Clone

/-! # One more place for a UDP socket, and queues for one

What `grow_udp` gives on a heap that keeps no log, and the laws of storage that follow for `row_memory` and `grow`. A new
socket has no memory: its queues come when it is opened. -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage NetAccept SameVec StackEffect StackEffect.StorageSliceVec StackGlue.Poll
open fictionet_block.table (Table)
open fictionet_layer_udp.memory (QueueSizes)
open fictionet_net.iface.heap (OnHeap)

set_option autoImplicit false

namespace NetCalls

variable {A G : Type} {heap : fictionet_net.iface.heap.Heap G A} {refusals : G → Nat}

/-- **`queue`**: an empty queue of the size asked for, or a refusal; none is refused that has no place. -/
private theorem queue_offers (grows : Grows heap) (sizes : QueueSizes) (g : G) :
    Offers heap refusals g (fictionet_net.iface.owned.queue heap g sizes) (· = emptyQueue sizes)
      (heap.LATER = ok true ∧ sizes = .NONE) := by
  unfold fictionet_net.iface.owned.queue
  refine ((places_offers grows UdpClone.meta_copies g _ _).unsure (.imp_right fun none_ => by rw [none_, QueueSizes.NONE])).next (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows ((places_offers grows (fun _ => rfl) g _ _).unsure (.imp_right fun none_ => by rw [none_, QueueSizes.NONE])) (fun _ => rfl) ?_
  rintro _ g rfl
  exact ⟨_, g, thenOk (new_queue sizes) rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl,
    fun _ => ⟨rfl, rfl⟩⟩

/-- **`udp_memory`**: two such queues. -/
theorem udp_memory_offers (grows : Grows heap) (sizes : QueueSizes) (g : G) :
    Offers heap refusals g (fictionet_net.iface.owned.udp_memory heap g sizes) (· = ⟨emptyQueue sizes, emptyQueue sizes⟩)
      (heap.LATER = ok true ∧ sizes = .NONE) := by
  unfold fictionet_net.iface.owned.udp_memory
  refine (queue_offers grows sizes g).next (fun _ => rfl) ?_
  rintro _ g rfl
  refine .join grows (queue_offers grows sizes g) (fun _ => rfl) ?_
  rintro _ g rfl
  exact ⟨_, g, rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem udp_row_offers (grows : Grows heap) (sizes : QueueSizes) (g : G) :
    Offers heap refusals g (fictionet_net.iface.owned.udp_row heap g sizes) (· = emptySocket sizes)
      (heap.LATER = ok true ∧ sizes = .NONE) := by
  unfold fictionet_net.iface.owned.udp_row
  refine (udp_memory_offers grows sizes g).next (fun _ => rfl) ?_
  rintro _ g rfl
  exact ⟨_, g, thenOk (unbound_empty sizes) rfl, fun _ is => (Option.some.inj is).symm, fun _ => le_rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **`grow_udp`**: with `true` there is one more unbound socket, with no memory, and one more empty entry, and with `false` there is what
there was: then the heap refused a request, or a table is as long as a `usize` counts. -/
theorem grow_udp_run (grows : Grows heap) (rows : OnHeap HeapUdpRow A G) (entries : Table sockets.UdpEntry A) :
    ∃ more rows' entries', fictionet_net.iface.owned.grow_udp heap rows entries = ok (more, rows', entries') ∧
      rows'.table.written.slice.val = rows.table.written.slice.val ++ List.replicate more.toNat (emptySocket .NONE) ∧
      entries'.written.slice.val = entries.written.slice.val ++ List.replicate more.toNat sockets.UdpEntry.EMPTY ∧
      (CountsRefusals heap refusals → refusals rows.heap ≤ refusals rows'.heap ∧
        (more = false → Usize.max ≤ rows.table.written.len.val ∨
          Usize.max ≤ entries.written.len.val ∨ refusals rows.heap < refusals rows'.heap)) := by
  unfold fictionet_net.iface.owned.grow_udp
  exact tables_grow grows (udp_row_offers grows .NONE) (fun _ _ _ => rfl)
    (fun _ row entry => by simp [row, entry, core.result.Result.is_ok]) rows entries

/-- **The two tables of UDP grow, or stay as they were, and queues for one row come as they were asked for, or are
refused.** -/
theorem owned_udp_memory (grows : Grows heap) (acquire : Bool) : UdpMemoryLaws (ownedUdp acquire heap) where
  atOpen := owned_udp_at_open acquire heap ▸ grows.later
  grow rows entries := by
    obtain ⟨more, rows', entries', run, rowsAre, entriesAre, -⟩ := grow_udp_run (refusals := fun _ => 0) grows rows entries
    refine ⟨more, rows', entries', run, ⟨_, List.length_replicate, rows_grown (on_heap_as_ref rows) (on_heap_as_ref rows')
      rowsAre, fun row mem => ?_⟩, fun old read => ?_⟩
    · obtain rfl := (List.mem_replicate.mp mem).2
      unfold fictionet_layer_udp.memory.QueueSizes.NONE
      exact ⟨rfl, _, _, empty_socket_fits ⟨0#usize, 0#usize⟩ (half := Usize.max) (by scalar_tac) (by scalar_tac)⟩
    · cases Library.ok_inj ((table_as_ref entries).symm.trans read)
      exact ⟨_, table_as_ref entries', entriesAre⟩
  rowMemory rows sizes := by
    obtain ⟨memory, g, run, is, -, sure⟩ := udp_memory_offers (refusals := fun _ => 0) grows sizes rows.heap
    refine ⟨memory, { rows with heap := g }, thenOk run rfl, ⟨rfl, fun _ => rfl⟩, ?_, fun later none_ =>
      (sure ⟨(owned_udp_at_open acquire heap).symm.trans later, none_⟩).imp_right fun same => by rw [same]⟩
    rintro _ rfl
    obtain rfl := is _ rfl
    constructor <;> simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, forall_eq]
    · exact ⟨_, rfl, same_length ..⟩
    · exact ⟨_, rfl, same_length ..⟩

end NetCalls
