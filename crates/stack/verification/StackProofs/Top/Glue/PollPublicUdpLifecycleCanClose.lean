import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseNative

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem reclaim_at_entry_returns
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (picked : entries[slot]? = some entry) :
    ∃ after, sockets.udp.UdpSockets.free_if_settled udp before slot = ok after := by
  have leaving := udpSockets_leaving_of_entry read picked
  unfold sockets.udp.UdpSockets.free_if_settled
  rw [leaving, Std.bind_ok]
  cases state : entry.state with
  | Free | Named =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  | Leaving =>
      obtain ⟨oldRow, rowBack, rowRead, rowMut⟩ := rows.1 before.udp.rows slot
      have length : sockets.udp.UdpSockets.tx_len udp before slot = ok (udpReclaimLength oldRow) := by
        unfold sockets.udp.UdpSockets.tx_len
        rw [rowRead, Std.bind_ok]
        cases oldRow <;> rfl
      simp only [↓reduceIte, length, Std.bind_ok]
      by_cases busy : 0#usize < udpReclaimLength oldRow
      · rw [ite_eq_left busy]
        exact ⟨_, rfl⟩
      · rw [ite_eq_right busy, rowMut, Std.bind_ok]
        obtain ⟨seen, back, readSeen, mutate, _⟩ := entriesLaw before.entries
        have same := Library.ok_inj (readSeen.symm.trans read)
        subst seen
        cases oldRow <;>
          simp only [Std.bind_ok, mutate, core.slice.Slice.get_mut, uncurry_apply_pair, picked, lift] <;>
          exact ⟨_, rfl⟩

private theorem remove_at_entry_returns
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry}
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (picked : entries[slot]? = some entry) :
    ∃ after, sockets.udp.UdpSockets.remove udp before slot = ok after := by
  obtain ⟨oldRow, rowBack, _, rowMut⟩ := rows.1 before.udp.rows slot
  obtain ⟨seen, back, readSeen, mutate, lens⟩ := entriesLaw before.entries
  have same := Library.ok_inj (readSeen.symm.trans read)
  subst seen
  let markedEntries := entries.set_opt slot (some (udpClosingEntry entry))
  let mid : UdpSocks := { before with
    udp := { before.udp with rows := rowBack (oldRow.map UdpQueue.closed) }
    entries := back markedEntries }
  have midRead := lens markedEntries (by simp [markedEntries, Slice.length, Slice.set_opt_val_eq])
  have bound := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm ▸ picked)).1
  obtain ⟨after, reclaimed⟩ := reclaim_at_entry_returns rows entriesLaw (before := mid) midRead
    (slice_set_opt_some_getElem?_self entries slot (udpClosingEntry entry) bound)
  refine ⟨after, ?_⟩
  unfold sockets.udp.UdpSockets.remove
  rw [rowMut, Std.bind_ok]
  cases oldRow <;>
    simp only [UdpQueue.close_eq, Std.bind_ok, mutate, core.slice.Slice.get_mut, uncurry_apply_pair, picked] <;>
    exact reclaimed

/-- Closing an actual selected handle can take either native settlement
branch, and succeeds on lawful supported row and entry storage. -/
theorem udpSockets_close_selected_returns
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity slot : Usize} {before : UdpSocks} {h : sockets.UdpHandle}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : h.tag ≠ 0#u64)
    (selected : sockets.udp.UdpSockets.row_of udp before h = ok (.Ok slot)) :
    ∃ after, sockets.udp_calls.UdpSockets.close udp before h = ok (.Ok (), after) := by
  obtain ⟨entries, entry, read, _, _, picked, _, _⟩ := table.named_of_lookup minted selected
  obtain ⟨after, remove⟩ := remove_at_entry_returns rows entriesLaw read picked
  refine ⟨after, ?_⟩
  unfold sockets.udp_calls.UdpSockets.close
  simp only [selected, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, remove]

theorem socketSet_remove_udp_selected_returns
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity slot : Usize} {before : Sockets} {h : sockets.UdpHandle}
    (table : UdpSocketOccupiedTable udp before.udp capacity) (minted : h.tag ≠ 0#u64)
    (selected : sockets.udp.UdpSockets.row_of udp before.udp h = ok (.Ok slot)) :
    ∃ after, sockets.SocketSet.remove_udp tcp udp before h = ok (.Ok (), after) := by
  obtain ⟨after, close⟩ := udpSockets_close_selected_returns rows entriesLaw table minted selected
  refine ⟨{ before with udp := after }, ?_⟩
  unfold sockets.SocketSet.remove_udp
  rw [close, Std.bind_ok]
  rfl

#print axioms udpSockets_close_selected_returns
#print axioms socketSet_remove_udp_selected_returns

end StackGlue.Poll
