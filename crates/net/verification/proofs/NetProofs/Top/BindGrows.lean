import NetProofs.Acceptance.BindGrows
import NetProofs.Top.BindRefuses
import StackProofs.Top.Accept.UdpFits
import StackProofs.Top.Accept.UdpFreeBare
import StackProofs.Top.Accept.UdpPlaceTaken
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth
import StackProofs.Top.Glue.PollPublicUdpAddRefused

/-! # The table of the UDP sockets grows until the heap refuses, and a free row has no queues -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {later : fictionet_net.iface.heap.Heap G A}
  {grows : Grows later} {refusals : G → Nat} {n left : NetOf (heapOf acquire driver grows)}

/-- The table has an entry for each row. -/
theorem entries_length {table : sockets.udp.UdpSockets _ _ _ _ _ _} {capacity : Usize}
    (occupied : UdpSocketOccupiedTable (ownedUdp acquire later) table capacity) :
    table.entries.written.len.val = capacity.val := by
  obtain ⟨_, read, length, -⟩ := occupied.backing
  cases Library.ok_inj ((table_as_ref table.entries).symm.trans read)
  exact length

/-- `add_udp` found no place where memory comes later. -/
private theorem no_place (gives : later.LATER = ok true) (counts : CountsRefusals later refusals) {buffers : UdpBuffers}
    {dev : D} {m} (reached : PublicReached _ (stateOf n dev) m) (fit : StackAccept.UdpBuffersFit buffers)
    (added : sockets.SocketSet.add_udp (ownedTcp later) (ownedUdp acquire later) n.sockets buffers = ok (.Err (), left.sockets)) :
    refusals n.sockets.udp.udp.rows.heap < refusals left.sockets.udp.udp.rows.heap ∨
      U32.max < left.sockets.udp.entries.written.len.val ∨ Usize.max ≤ left.sockets.udp.entries.written.len.val := by
  have laws := owned_udp_lawful acquire later
  have memory := owned_udp_memory grows acquire
  obtain ⟨add, -⟩ := socketSet_add_udp_native_exact laws (table_lawful _ _) memory (udp_table_of reached) added
  obtain ⟨swept, table, same, why⟩ := add.refused_by (part := (·.heap)) laws memory (table_lawful _ _)
    ((owned_udp_at_open acquire later).trans gives) (fun _ _ _ _ row => on_heap_write_heap (some row)) (udp_table_of reached)
    (StackAccept.udpBuffersFit_iff.mp fit)
  rw [show n.sockets.udp.udp.rows.heap = swept.udp.rows.heap from same.symm]
  have length := entries_length table
  have rows : swept.udp.rows.table.written.len.val = m.udpRows.val :=
    congrArg UScalar.val (Library.ok_inj ((on_heap_count _).symm.trans table.rowCount))
  obtain ⟨_, _, _, grew, -, entries, why_⟩ := grow_udp_run (refusals := refusals) grows swept.udp.rows swept.entries
  rcases why with ran | ⟨is, many⟩ | ⟨larger, places, ran⟩
  · cases Library.ok_inj (grew.symm.trans ran)
    have still : left.sockets.udp.entries.written.len.val = swept.entries.written.len.val :=
      congrArg List.length (entries.trans (List.append_nil _))
    rcases (why_ counts).2 rfl with many | many | more
    · exact .inr (.inr (many.trans (by omega)))
    · exact .inr (.inr (many.trans still.ge))
    · exact .inl more
  · exact .inr (.inl (is ▸ many.trans_eq length.symm))
  · obtain ⟨_, heap, asked, -, told, -⟩ :=
      udp_memory_offers (refusals := refusals) grows ⟨buffers.datagrams, buffers.bytes⟩ larger.heap
    have run : (ownedUdp acquire later).row_memory larger _ = _ := thenOk asked rfl
    obtain ⟨rfl, is⟩ := Library.ok_pair_inj (run.symm.trans ran)
    have refused := told counts
    rw [show heap = left.sockets.udp.udp.rows.heap from congrArg (·.heap) is] at refused
    refine .inl (Nat.lt_of_le_of_lt ?_ refused)
    rcases places with rfl | ⟨_, ran⟩
    · exact le_rfl
    · cases Library.ok_inj (grew.symm.trans ran)
      exact (why_ counts).1

/-- Where no memory comes later, `add_udp` makes no row and asks the heap for nothing. -/
theorem no_row (keeps : later.LATER = ok false) {buffers : UdpBuffers} {dev : D} {m}
    (reached : PublicReached _ (stateOf n dev) m)
    (added : sockets.SocketSet.add_udp (ownedTcp later) (ownedUdp acquire later) n.sockets buffers = ok (.Err (), left.sockets)) :
    left.sockets.udp.entries.written.len = n.sockets.udp.entries.written.len ∧
      left.sockets.udp.udp.rows.heap = n.sockets.udp.udp.rows.heap := by
  have laws := owned_udp_lawful acquire later
  have memory := owned_udp_memory grows acquire
  have table := udp_table_of reached
  obtain ⟨add, -⟩ := socketSet_add_udp_native_exact laws (table_lawful _ _) memory table added
  obtain ⟨_, again, _, _, swept, -⟩ := udpSockets_sweep_leaving_table laws (table_lawful _ _) memory table
  generalize left.sockets.udp = after at add
  cases add with
  | misfit => exact ⟨rfl, rfl⟩
  | full _ _ sweep _ _ why =>
    cases Library.ok_inj (sweep.symm.trans again)
    cases why with
    | kept =>
      exact ⟨UScalar.eq_of_val_eq ((entries_length swept).trans (entries_length table).symm),
        udpSockets_sweep_leaving_keeps laws (table_lawful _ _) memory (part := (·.heap))
          (fun _ _ _ _ row => on_heap_write_heap (some row)) table.rowCount sweep⟩
    | full gives | memory gives =>
      exact nomatch Library.ok_inj (((owned_udp_at_open acquire later).trans keeps).symm.trans gives)

theorem bind_udp_grows : BindGrows nativeOpens := by
  intro A G D T acquire driver later grows into n left at_ buffers options reached fromNew ran
  have room := (bind_udp_gives_back reached fromNew ran).2.2 rfl
  obtain ⟨dev, _, first, _⟩ := reached.live
  obtain ⟨_, _, made⟩ := bind_udp (dev := dev) fromNew ran
  split at made
  · cases made.1
  next fit =>
  obtain ⟨calls, made⟩ := made
  generalize after : stateOf left dev = last at calls made
  have same : last.sockets = left.sockets := by rw [← after]; rfl
  generalize full : (.Err .Full : SocketAnswer BoundSocket BindError) = answer at made
  cases made with
  | full next added =>
    obtain rfl : next = left.sockets := same
    exact ⟨fun gives _ counts => no_place gives counts first (not_not.mp fit) added,
      fun keeps => ⟨room, (no_row keeps first added).1⟩⟩
  | refusedOptions | noPort | taken => cases full
  | refused _ _ _ _ _ _ _ _ why => cases why <;> cases full

theorem queues_go_back : QueuesGoBack := by
  intro A G D acquire driver later grows n row entry gives ⟨_, _, ⟨start⟩, ⟨calls⟩⟩ here free
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have most := n.sockets.udp.entries.written.slice.property
  obtain ⟨i, rfl⟩ : ∃ i : Usize, i.val = row := ⟨.ofNatCore row (by scalar_tac), UScalar.ofNatCore_val_eq _⟩
  obtain ⟨m, reached, -⟩ := public_net_udp_rows_fit start calls
  obtain ⟨_, read, length, -⟩ := (udp_table_of reached).backing
  cases Library.ok_inj ((table_as_ref n.sockets.udp.entries).symm.trans read)
  obtain ⟨_, has, -⟩ := StackAccept.udp_row_sizes reached (inside.trans_eq length)
  obtain ⟨socket, there, -⟩ := udpQueueSizes_iff.mp has
  exact ⟨i, rfl, udpQueueSizes_iff.mpr ⟨socket, there, StackAccept.public_net_free_udp_rows_bare start calls
    ((owned_udp_at_open acquire later).trans gives) _ (table_as_ref _) i entry socket nofun ((slice_getElem?_eq_val _ _).trans here)
    free there⟩⟩

#print axioms bind_udp_grows

end NetAccept
