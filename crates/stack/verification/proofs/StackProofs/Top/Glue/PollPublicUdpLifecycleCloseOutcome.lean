import FictionetStack.Groups.sockets_udp_calls_UdpSockets_close
import StackProofs.Effect.Sockets.UdpRemove
import StackProofs.Top.Glue.PollPublicUdpLifecycleNamed
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyWrite

/-! # The close of a UDP socket

A handle that names no socket is refused. Any other is removed: the row keeps what it has to send and its entry waits for
that to go, or there was nothing and the row is free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The close of the socket `h` on the row `slot`. -/
structure UdpCloseOutcome (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks)
    (h : sockets.UdpHandle) (slot : Usize) (entries : Slice sockets.UdpEntry) (entry : sockets.UdpEntry)
    (row : Option (Socket U P)) : Prop extends UdpRemoved udp before slot entries entry row after where
  lookup : sockets.udp.UdpSockets.row_of udp before h = ok (.Ok slot)
  priorEntries : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries
  selected : entries[slot]? = some entry
  named : entry.state = .Named
  priorRow : (udpRowsOf udp).row before.udp.rows slot = ok row

/-- The table keeps what is known of its entries. -/
theorem UdpCloseOutcome.occupied {before after : UdpSocks} {h : sockets.UdpHandle}
    {slot capacity : Usize} {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (closed : UdpCloseOutcome udp before after h slot entries entry row)
    (table : UdpSocketOccupiedTable udp before capacity) : UdpSocketOccupiedTable udp after capacity := by
  have reused (sock) (now : (udpRowsOf udp).row after.udp.rows slot = ok (some sock)) :
      ∃ old, row = some old ∧ UdpRowReused udp (UdpQueue.closed old) sock := by
    cases row with
    | none => cases Library.ok_inj ((closed.none_ rfl).symm.trans now)
    | some old =>
      obtain ⟨_, again, reused⟩ := closed.here old rfl
      cases Library.ok_inj (again.symm.trans now)
      exact ⟨old, rfl, reused⟩
  refine table.write_slot closed.priorEntries closed.selected closed.entriesAfter closed.rowCount closed.others
    (by rw [closed.fields]) ?_ ?_ (fun _ sock now => ?_) ?_
  · have available : 0 < before.count.val := by
      obtain ⟨_, again, _, count, _⟩ := table.backing
      cases Library.ok_inj (again.symm.trans closed.priorEntries)
      have := (udpOccupiedCount_eq_zero entries.val).mp.mt fun free => by
        cases closed.named.symm.trans (free entry (List.mem_of_getElem? closed.selected))
      omega
    rw [closed.count]
    by_cases idle : udpWaiting row = 0#usize
    · simp [udpEntryOccupied, closed.named, udpRemovedEntry, idle]
    · simp [udpEntryOccupied, closed.named, udpRemovedEntry, idle]; omega
  · rw [closed.leaving]
    by_cases idle : udpWaiting row = 0#usize <;> simp [udpEntryLeaving, closed.named, udpRemovedEntry, idle]
  · obtain ⟨_, _, reused⟩ := reused sock now
    exact reused.port
  · by_cases idle : udpWaiting row = 0#usize <;> simp only [udpRemovedEntry, idle, ↓reduceIte]
    · refine ⟨trivial, fun sock now => ?_⟩
      obtain ⟨_, rfl, is⟩ := reused sock now
      exact is.idle idle
    · obtain ⟨_, again, length, _, facts⟩ := table.backing
      cases Library.ok_inj (again.symm.trans closed.priorEntries)
      have fact := facts slot entry (length ▸ (List.getElem?_eq_some_iff.mp closed.selected).1) closed.selected
      rw [closed.named] at fact
      exact ⟨fact.1, trivial, trivial, trivial⟩

variable (layer : UdpStorageLaws (udpMemOf udp))
  (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)
include layer entriesLaw memory

/-- A socket that a handle names can be closed. -/
theorem udpSockets_close_selected {capacity slot : Usize} {before : UdpSocks} {h : sockets.UdpHandle}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : h.tag ≠ 0#u64)
    (lookup : sockets.udp.UdpSockets.row_of udp before h = ok (.Ok slot)) : ∃ after entries entry row,
      sockets.udp_calls.UdpSockets.close udp before h = ok (.Ok (), after) ∧
        UdpCloseOutcome udp before after h slot entries entry row := by
  obtain ⟨entries, entry, read, _, _, was, named, _⟩ := table.named_of_lookup minted lookup
  obtain ⟨row, _, readRow, -⟩ := layer.rows.1 before.udp.rows slot
  have room : before.leaving.val < Usize.max := by
    have fewer : entries.val.countP udpEntryLeaving < entries.val.length :=
      lt_of_le_of_ne List.countP_le_length fun all => by
        have := List.countP_eq_length.mp all entry (List.mem_of_getElem? was)
        simp [udpEntryLeaving, named] at this
    rw [table.leaving entries read]
    exact fewer.trans_le entries.property
  obtain ⟨after, ran, removed⟩ := udpSockets_remove_spec layer entriesLaw memory read was readRow room
  refine ⟨after, entries, entry, row, ?_, { removed with lookup, priorEntries := read, selected := was, named
                                                         priorRow := readRow }⟩
  unfold sockets.udp_calls.UdpSockets.close
  simp only [lookup, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, ran]

/-- What `close` answered, and did. -/
theorem udpSockets_close_outcome {before after : UdpSocks} {capacity : Usize} {h : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} (table : UdpSocketOccupiedTable udp before capacity)
    (minted : h.tag ≠ 0#u64) (run : sockets.udp_calls.UdpSockets.close udp before h = ok (answer, after)) :
    UdpSocketOccupiedTable udp after capacity ∧
      match answer with
      | .Err _ => sockets.udp.UdpSockets.row_of udp before h = ok (core.result.Result.Err ()) ∧ after = before
      | .Ok _ => ∃ slot entries entry row, UdpCloseOutcome udp before after h slot entries entry row := by
  obtain ⟨_ | ⟨⟨⟩⟩, lookup, refused⟩ := Library.bind_ok_inv (id run)
  · obtain ⟨_, entries, entry, row, ran, closed⟩ := udpSockets_close_selected layer entriesLaw memory table minted lookup
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    exact ⟨closed.occupied table, _, entries, entry, row, closed⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at refused
    obtain ⟨_, told, refused⟩ := Library.bind_ok_inv refused
    obtain ⟨_, same, told⟩ := Library.bind_ok_inv told
    cases Library.ok_inj same
    cases Library.ok_inj told
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj refused
    exact ⟨table, lookup, rfl⟩

#print axioms udpSockets_close_outcome

end StackGlue.Poll
