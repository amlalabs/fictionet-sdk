import StackProofs.Top.Glue.PollPublicUdpLifecycleReclaimTable
import FictionetStack.Groups.sockets_udp_UdpSockets_remove
import UdpLayer.Effect.SocketClose

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Remove invalidates the handle and application reports before consulting
whether the retained send queue has any datagrams left. -/
def udpClosingEntry (entry : sockets.UdpEntry) : sockets.UdpEntry :=
  { entry with tag := 0#u64, state := .Leaving, error := none, pending := sockets.udp.Pending.NONE }

structure UdpMarkedClosing (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before mid : UdpSocks) (slot : Usize) (entries : Slice sockets.UdpEntry)
    (entry : sockets.UdpEntry) (oldRow : Option (Socket U P)) : Prop where
  priorRow : (udpRowsOf udp).row before.udp.rows slot = ok oldRow
  priorEntries : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries
  fields : mid = { before with udp := { before.udp with rows := mid.udp.rows }, entries := mid.entries }
  entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries =
    ok (entries.set_opt slot (some (udpClosingEntry entry)))
  rowCount : (udpRowsOf udp).count mid.udp.rows = (udpRowsOf udp).count before.udp.rows
  rows : ∀ i, (udpRowsOf udp).row mid.udp.rows i =
    if i = slot then ok (oldRow.map UdpQueue.closed) else (udpRowsOf udp).row before.udp.rows i

/-- Factor the actual remove into the exact native row close, the selected
entry's Leaving write, and native reclaim when already settled. Raw
Socket.close preserves the whole transmit ring and the wait token. -/
theorem udpSockets_remove_exact
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (entryRead : entries[slot]? = some entry)
    (run : sockets.udp.UdpSockets.remove udp before slot = ok after) :
    ∃ mid oldRow,
      UdpMarkedClosing udp before mid slot entries entry oldRow ∧
      sockets.udp.UdpSockets.free_if_settled udp mid slot = ok after ∧
      UdpReclaimBranch udp mid after slot (entries.set_opt slot (some (udpClosingEntry entry)))
        (udpClosingEntry entry) (oldRow.map UdpQueue.closed) := by
  obtain ⟨oldRow, rowBack, rowRead, rowMut⟩ := rows.1 before.udp.rows slot
  unfold sockets.udp.UdpSockets.remove at run
  rw [rowMut, Std.bind_ok] at run
  obtain ⟨writtenRows, closing, run⟩ := Library.bind_ok_inv run
  obtain ⟨seen, entriesBack, sameRead, readMut, entriesView⟩ := entriesLaw before.entries
  obtain rfl := Library.ok_inj (entriesRead.symm.trans sameRead)
  rw [readMut, Std.bind_ok] at run
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, entryRead] at run
  let mid : UdpSocks := { before with
    udp := { before.udp with rows := writtenRows }
    entries := entriesBack (entries.set_opt slot (some (udpClosingEntry entry))) }
  have midRun : sockets.udp.UdpSockets.free_if_settled udp mid slot = ok after := run
  have midEntries := entriesView (entries.set_opt slot (some (udpClosingEntry entry)))
    (by simp [Slice.length, Slice.set_opt_val_eq])
  have rowWrite : (udpRowsOf udp).count mid.udp.rows = (udpRowsOf udp).count before.udp.rows ∧
      ∀ i, (udpRowsOf udp).row mid.udp.rows i =
        if i = slot then ok (oldRow.map UdpQueue.closed) else (udpRowsOf udp).row before.udp.rows i := by
    cases oldRow with
    | none =>
        obtain rfl := Library.ok_inj closing
        simp only [mid]
        rw [rows.2.2.2 before.udp.rows slot rowBack rowMut]
        refine ⟨rfl, fun i => ?_⟩
        by_cases same : i = slot
        · simpa [same] using rowRead
        · simp [same]
    | some row =>
        simp only [UdpQueue.close_eq, Std.bind_ok] at closing
        obtain rfl := Library.ok_inj closing
        exact rows.2.1 before.udp.rows slot row rowBack rowMut (UdpQueue.closed row)
  have slotBound : slot.val < entries.val.length := by
    exact (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm ▸ entryRead)).1
  have midSlot := slice_set_opt_some_getElem?_self entries slot (udpClosingEntry entry) slotBound
  obtain ⟨reclaimRow, reclaimRead, returned⟩ :=
    udpSockets_reclaim_exact rows entriesLaw midEntries midSlot midRun
  have markedRow : (udpRowsOf udp).row mid.udp.rows slot = ok (oldRow.map UdpQueue.closed) := by
    rw [rowWrite.2, ite_eq_left rfl]
  obtain rfl := Library.ok_inj (reclaimRead.symm.trans markedRow)
  exact ⟨mid, oldRow, ⟨rowRead, entriesRead, rfl, midEntries, rowWrite.1, rowWrite.2⟩, midRun, returned⟩

theorem UdpMarkedClosing.preserves_occupancy
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before mid : UdpSocks} {capacity slot : Usize} {entries : Slice sockets.UdpEntry}
    {entry : sockets.UdpEntry} {oldRow : Option (Socket U P)}
    (table : UdpSocketOccupiedTable udp before capacity)
    (entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (entryRead : entries[slot]? = some entry) (isNamed : entry.state = .Named)
    (closed : UdpMarkedClosing udp before mid slot entries entry oldRow) :
    UdpSocketOccupiedTable udp mid capacity := by
  refine table.write_slot entriesRead entryRead closed.entriesRead closed.rowCount
    (fun i different => by rw [closed.rows, ite_eq_right different]) ?_ ?_ ⟨rfl, rfl, rfl⟩
  · have set := congrArg sockets.udp.UdpSockets.set closed.fields
    exact set
  · have same := congrArg sockets.udp.UdpSockets.count closed.fields
    rw [same]
    simp only [udpEntryOccupied, isNamed, udpClosingEntry, ite_true]
    have available : 0 < before.count.val := by
      obtain ⟨seen, seenRead, _, count, _⟩ := table.backing
      obtain rfl := Library.ok_inj (seenRead.symm.trans entriesRead)
      have member := List.mem_of_getElem? ((slice_getElem?_eq_val seen slot).symm ▸ entryRead)
      by_contra noCount
      have empty : udpOccupiedCount seen.val = 0 := by omega
      have free := (udpOccupiedCount_eq_zero seen.val).mp empty entry member
      rw [isNamed] at free
      cases free
    omega

#print axioms udpSockets_remove_exact
#print axioms UdpMarkedClosing.preserves_occupancy

end StackGlue.Poll
