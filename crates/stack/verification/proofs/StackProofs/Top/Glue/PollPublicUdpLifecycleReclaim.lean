import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy
import FictionetStack.Groups.sockets_udp_UdpSockets_leaving
import FictionetStack.Groups.sockets_udp_UdpSockets_free_if_settled

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Read the exact length used by the allocation scan, including an absent row. -/
def udpReclaimLength (row : Option (Socket U P)) : Usize :=
  (row.map (·.tx.len)).getD 0#usize

/-- The allocation scan can reclaim only a Leaving entry whose actual row is
empty. Reclaiming clears the selected deferral and changes that entry and
the occupied count. Even on this branch the queues are not written. -/
inductive UdpReclaimBranch (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (slot : Usize) (entries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry)
    (oldRow : Option (Socket U P)) : Prop where
  | kept (reason : entry.state ≠ .Leaving ∨ 0#usize < udpReclaimLength oldRow)
      (same : after = before)
  | freed (leaving : entry.state = .Leaving) (empty : udpReclaimLength oldRow = 0#usize)
      (fields : after = { before with
      udp := { before.udp with rows := after.udp.rows }
      entries := after.entries
      count := core.num.Usize.saturating_sub before.count 1#usize })
      (entries' : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries =
        ok (entries.set_opt slot (some { entry with state := .Free })))
      (rowCount : (udpRowsOf udp).count after.udp.rows = (udpRowsOf udp).count before.udp.rows)
      (rows : ∀ i, (udpRowsOf udp).row after.udp.rows i =
        if i = slot then ok (oldRow.map fun row => { row with waiting := 0#usize })
        else (udpRowsOf udp).row before.udp.rows i)

theorem udpSockets_leaving_of_entry
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok entries)
    (entryRead : entries[slot]? = some entry) :
    sockets.udp.UdpSockets.leaving udp us slot = ok (match entry.state with | .Leaving => true | _ => false) := by
  unfold sockets.udp.UdpSockets.leaving
  rw [entriesRead, Std.bind_ok]
  simp only [core.slice.Slice.get, Std.bind_ok, entryRead]
  cases entry.state <;> rfl

theorem udpSockets_reclaim_exact
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (entriesRead : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok entries)
    (entryRead : entries[slot]? = some entry)
    (run : sockets.udp.UdpSockets.free_if_settled udp us slot = ok us') :
    ∃ oldRow, (udpRowsOf udp).row us.udp.rows slot = ok oldRow ∧
      UdpReclaimBranch udp us us' slot entries entry oldRow := by
  obtain ⟨oldRow, rowBack, rowRead, rowMut⟩ := rows.1 us.udp.rows slot
  refine ⟨oldRow, rowRead, ?_⟩
  have leaving := udpSockets_leaving_of_entry entriesRead entryRead
  unfold sockets.udp.UdpSockets.free_if_settled at run
  rw [leaving, Std.bind_ok] at run
  cases state : entry.state with
  | Free =>
      simp only [state, Bool.false_eq_true, ite_false] at run
      exact .kept (.inl (by rw [state]; intro eq; cases eq)) (Library.ok_inj run).symm
  | Named =>
      simp only [state, Bool.false_eq_true, ite_false] at run
      exact .kept (.inl (by rw [state]; intro eq; cases eq)) (Library.ok_inj run).symm
  | Leaving =>
      have length : sockets.udp.UdpSockets.tx_len udp us slot = ok (udpReclaimLength oldRow) := by
        unfold sockets.udp.UdpSockets.tx_len
        rw [rowRead, Std.bind_ok]
        cases oldRow <;> rfl
      simp only [state, ite_true, length, Std.bind_ok] at run
      by_cases busy : 0#usize < udpReclaimLength oldRow
      · rw [ite_eq_left busy] at run
        exact .kept (.inr busy) (Library.ok_inj run).symm
      · rw [ite_eq_right busy] at run
        have empty : udpReclaimLength oldRow = 0#usize :=
          le_antisymm (le_of_not_gt busy) (by scalar_tac)
        rw [rowMut, Std.bind_ok] at run
        obtain ⟨writtenRows, changed, run⟩ := Library.bind_ok_inv run
        obtain ⟨seen, entriesBack, sameRead, readMut, entriesView⟩ := entriesLaw us.entries
        obtain rfl := Library.ok_inj (entriesRead.symm.trans sameRead)
        rw [readMut, Std.bind_ok] at run
        simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, entryRead, lift] at run
        obtain rfl := Library.ok_inj run
        have entries' := entriesView (entries.set_opt slot (some { entry with state := .Free }))
          (by simp [Slice.length, Slice.set_opt_val_eq])
        refine .freed state empty rfl entries' ?_ ?_
        · cases oldRow with
          | none =>
              obtain rfl := Library.ok_inj changed
              rw [rows.2.2.2 us.udp.rows slot rowBack rowMut]
          | some row =>
              obtain rfl := Library.ok_inj changed
              exact (rows.2.1 us.udp.rows slot row rowBack rowMut { row with waiting := 0#usize }).1
        · cases oldRow with
          | none =>
              obtain rfl := Library.ok_inj changed
              rw [rows.2.2.2 us.udp.rows slot rowBack rowMut]
              intro i
              by_cases same : i = slot
              · simpa [same] using rowRead
              · simp [same]
          | some row =>
              obtain rfl := Library.ok_inj changed
              exact (rows.2.1 us.udp.rows slot row rowBack rowMut { row with waiting := 0#usize }).2

#print axioms udpSockets_leaving_of_entry
#print axioms udpSockets_reclaim_exact

end StackGlue.Poll
