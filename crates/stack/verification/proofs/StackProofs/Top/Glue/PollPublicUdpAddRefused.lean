import StackProofs.Effect.Sockets.UdpSettle
import StackProofs.Top.Glue.PollPublicUdpAddFull

/-! # Why `add` found no place for a UDP socket, where a row takes its queues at an open

It asked the storage for one more row, or for the queues, and the storage refused. Or no handle can name one more row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect UdpLayerSim
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr α : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The storage was asked with the table `swept`, whose rows are those of `before` but for writes of sockets. -/
theorem UdpTableAdd.refused_by {part : Rows → α} (layer : UdpStorageLaws (udpMemOf udp)) (memory : UdpMemoryLaws udp)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (gives : udp.AT_OPEN = ok true)
    (kept : WritesKeep (udpRowsOf udp) part) {before after : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) {buffers : sockets.layout.UdpBuffers}
    (fit : buffers.datagrams ≠ 0#usize ∧ UdpLayerTop.SizesFit ⟨buffers.datagrams, buffers.bytes⟩)
    (add : UdpTableAdd udp before buffers (.Err ()) after) : ∃ swept : UdpSocks,
      UdpSocketOccupiedTable udp swept capacity ∧ part swept.udp.rows = part before.udp.rows ∧
      (udp.grow swept.udp.rows swept.entries = ok (false, after.udp.rows, after.entries) ∨
        after = swept ∧ U32.max < capacity.val ∨
        ∃ rows, (rows = swept.udp.rows ∨ ∃ entries, udp.grow swept.udp.rows swept.entries = ok (true, rows, entries)) ∧
          udp.row_memory rows ⟨buffers.datagrams, buffers.bytes⟩ = ok (none, after.udp.rows)) := by
  cases add with
  | misfit asked unfit =>
    cases Library.ok_inj asked
    exact absurd fit unfit
  | @full _ swept _ asked _ sweep _ _ why =>
    cases Library.ok_inj asked
    obtain ⟨_, again, _, _, occupied, -⟩ := udpSockets_sweep_leaving_table layer entriesLaw memory table
    cases Library.ok_inj (sweep.symm.trans again)
    refine ⟨swept, occupied, udpSockets_sweep_leaving_keeps layer entriesLaw memory kept table.rowCount sweep, ?_⟩
    cases why with
    | kept keeps => cases Library.ok_inj (keeps.symm.trans gives)
    | full _ _ grew =>
      rcases udpSockets_grow_refused grew with ran | ⟨same, _, counted, many⟩
      · exact .inl ran
      · cases Library.ok_inj (counted.symm.trans occupied.rowCount)
        exact .inr (.inl ⟨same, many⟩)
    | memory _ places refused => exact .inr (.inr ⟨_, places, refused⟩)

#print axioms UdpTableAdd.refused_by

end StackGlue.Poll
