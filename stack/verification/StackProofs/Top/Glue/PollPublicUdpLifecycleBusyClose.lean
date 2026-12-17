import StackProofs.Top.Glue.PollPublicUdpLifecycleCanClose

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A reached busy transmit row constructs a successful native remove and
the same reached Leaving row. Its count, entire transmit queue, wait, and
deferral remain. The application handle and its pending/readable ICMP
state are already gone. -/
theorem socketSet_remove_udp_busy_leaving
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : Sockets} {capacity slot : Usize} {h : sockets.UdpHandle} {sock : Socket U P}
    (table : UdpSocketOccupiedTable udp before.udp capacity) (minted : h.tag ≠ 0#u64)
    (selected : sockets.udp.UdpSockets.row_of udp before.udp h = ok (.Ok slot))
    (rowRead : (udpRowsOf udp).row before.udp.udp.rows slot = ok (some sock))
    (busy : 0#usize < sock.tx.len) :
    ∃ (after : Sockets) (oldEntries newEntries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry),
      sockets.SocketSet.remove_udp tcp udp before h = ok (.Ok (), after) ∧
      UdpSocketOccupiedTable udp after.udp capacity ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.udp.entries = ok oldEntries ∧
      oldEntries[slot]? = some entry ∧
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.udp.entries = ok newEntries ∧
      newEntries[slot]? = some (udpClosingEntry entry) ∧
      after.udp.count = before.udp.count ∧
      (udpRowsOf udp).row after.udp.udp.rows slot = ok (some (UdpQueue.closed sock)) ∧
      sockets.udp.UdpSockets.row_of udp after.udp h = ok (.Err ()) := by
  obtain ⟨after, ran⟩ := socketSet_remove_udp_selected_returns (tcp := tcp) rows entriesLaw table minted selected
  obtain ⟨exact, occupancy, _⟩ := socketSet_remove_udp_native_exact rows entriesLaw table minted ran
  cases exact with
  | @closed mid i entries entry oldRow found _ _ oldEntry marked settled stale =>
      have sameSlot := core.result.Result.Ok.inj (Library.ok_inj (found.symm.trans selected))
      subst i
      have sameRow := Library.ok_inj (marked.priorRow.symm.trans rowRead)
      subst oldRow
      have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm ▸ oldEntry)).1
      cases settled with
      | kept _ unchanged =>
          have count := congrArg sockets.udp.UdpSockets.count marked.fields
          refine ⟨after, entries, entries.set_opt slot (some (udpClosingEntry entry)), entry, ran, occupancy,
            marked.priorEntries, oldEntry, ?_, slice_set_opt_some_getElem?_self _ _ _ inside, ?_, ?_, stale⟩
          · rw [unchanged]
            exact marked.entriesRead
          · rw [unchanged]
            exact count
          · rw [unchanged, marked.rows, ite_eq_left rfl]
            rfl
      | freed _ actual _ _ _ _ =>
          change sock.tx.len = 0#usize at actual
          rw [actual] at busy
          exact (lt_irrefl _ busy).elim

#print axioms socketSet_remove_udp_busy_leaving

end StackGlue.Poll
