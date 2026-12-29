import StackProofs.Effect.AddUdpRow
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import StackProofs.Top.Glue.PollPublicUdpTableGrown

/-! # What `add` does to a UDP table

It looks for a free row. Only when there is none the table may grow, and the socket gets the new row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `add` on the table `before` of `capacity` rows left `after`, of as many rows as the first index says. -/
inductive UdpTableAdd (udp : sockets.UdpMemory UM UE U P Rows Addr) (capacity : Usize) (before : UdpSocks) :
    Usize → core.result.Result sockets.UdpHandle sockets.Full → UdpSocks → Prop where
  /-- A row was free. -/
  | free {h after} (scan : UdpAddScan udp capacity before 0#usize (.Ok h) after) :
      UdpTableAdd udp capacity before capacity (.Ok h) after
  /-- None was, and the storage gave no more. -/
  | full {searched after} (scan : UdpAddScan udp capacity before 0#usize (.Err ()) searched)
      (table : UdpSocketOccupiedTable udp searched capacity) (same : UdpTableGrown udp searched after false)
      (refused : sockets.udp.UdpSockets.grow udp searched = ok (false, after)) :
      UdpTableAdd udp capacity before capacity (.Err ()) after
  /-- None was, and the socket has the row the table grew by. -/
  | made {searched larger h after more} (scan : UdpAddScan udp capacity before 0#usize (.Err ()) searched)
      (table : UdpSocketOccupiedTable udp searched capacity) (grown : UdpTableGrown udp searched larger true)
      (one : more.val = capacity.val + 1) (room : UdpSocketOccupiedTable udp larger more)
      (last : UdpAddScan udp more larger capacity (.Ok h) after)
      (named : ∃ row, sockets.row_u32 capacity = ok (some row)) :
      UdpTableAdd udp capacity before more (.Ok h) after

/-- The row a table grew by is free, and a handle can name it, so a search from there finds it. -/
private theorem finds_made {before larger after : UdpSocks} {capacity more : Usize}
    {row : U32} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before capacity) (grown : UdpTableGrown udp before larger true)
    (one : more.val = capacity.val + 1) (named : sockets.row_u32 capacity = ok (some row))
    (scan : UdpAddScan udp more larger capacity answer after) : ∃ h, answer = .Ok h := by
  obtain ⟨old, read, size, -⟩ := table.backing
  obtain ⟨new, now, is⟩ := grown.storage.entries old read
  have empty : new[capacity]? = some sockets.UdpEntry.EMPTY := by
    rw [slice_getElem?_eq_val, is, ← size]
    simp [Slice.length]
  have settled : ∀ {mid}, sockets.udp.UdpSockets.free_if_settled udp larger capacity = ok mid → mid = larger := by
    intro mid ran
    unfold sockets.udp.UdpSockets.free_if_settled at ran
    rw [udpSockets_leaving_of_entry now empty, Std.bind_ok] at ran
    simpa [sockets.UdpEntry.EMPTY, eq_comm] using ran
  cases scan with
  | end_ finished => exact (finished (show capacity.val < more.val by omega)).elim
  | passed _ _ reclaim read =>
    obtain ⟨_, _, readMid, found, why, -⟩ := read
    rw [settled reclaim, now] at readMid
    cases Library.ok_inj readMid
    cases empty.symm.trans found
    simp only [sockets.UdpEntry.EMPTY] at why
    exact why.elim (fun used => (used rfl).elim) fun spent => (spent (by decide)).elim
  | unrepresentable _ _ _ width => cases Library.ok_inj (named.symm.trans width)
  | returned => exact ⟨_, rfl⟩

/-- `add`, on a table whose entries tell the truth. It leaves such a table. -/
theorem udpSockets_add_exact (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (law : UdpGrowLawful udp) {capacity : Usize}
    {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before capacity)
    (ran : sockets.udp.UdpSockets.add udp before = ok (answer, after)) :
    ∃ more, UdpTableAdd udp capacity before more answer after ∧ UdpSocketOccupiedTable udp after more := by
  cases udp_add_ran ran with
  | free search =>
    obtain ⟨scan, table⟩ := udpSockets_add_native_exact rows entriesLaw table search
    exact ⟨_, .free scan, table⟩
  | full search grew =>
    obtain ⟨scan, table⟩ := udpSockets_add_native_exact rows entriesLaw table search
    obtain ⟨_, _, ran, grown, -⟩ := udpSockets_grow_exact rows law table.rowCount
    cases Library.ok_inj (ran.symm.trans grew)
    obtain ⟨larger, counted, same⟩ := grown.count table.rowCount
    obtain rfl := UScalar.eq_of_val_eq same
    exact ⟨_, .full scan table grown grew, grown.occupied table counted⟩
  | made counted search grew last =>
    cases Library.ok_inj (counted.symm.trans table.rowCount)
    obtain ⟨scan, table⟩ := udpSockets_add_native_exact rows entriesLaw table search
    obtain ⟨_, _, ran, grown, named⟩ := udpSockets_grow_exact rows law table.rowCount
    cases Library.ok_inj (ran.symm.trans grew)
    obtain ⟨_, named⟩ := named rfl
    obtain ⟨more, counted, one⟩ := grown.count table.rowCount
    have room := grown.occupied table counted
    obtain ⟨last, done⟩ := udpSockets_add_native_exact rows entriesLaw room last
    obtain ⟨_, rfl⟩ := finds_made table grown one named last
    exact ⟨more, .made scan table grown one room last ⟨_, named⟩, done⟩

#print axioms udpSockets_add_exact

end StackGlue.Poll
