import StackProofs.Top.Glue.PollPublicUdpSplitSendCommit
import StackProofs.Top.Glue.PollPublicUdpLifecycleCloseOutcome
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A literal rejected handle names neither a reservable nor a committable
row. Executing the continuation of a rejected room request keeps the table. -/
structure UdpSplitStaleHandle (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (table : UdpSocks) (handle : sockets.UdpHandle) : Prop where
  lookup : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())
  room : ∀ {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) len to_, ∃ back, sockets.udp_calls.UdpSockets.send_room udp table st handle len to_ =
    ok (.Err .InvalidHandle, back) ∧ ∀ returned, back returned = table
  written : ∀ {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS), sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidHandle, table)

theorem UdpSplitStaleHandle.of_lookup {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {table : UdpSocks} {handle : sockets.UdpHandle}
    (lookup : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())) :
    UdpSplitStaleHandle udp table handle := by
  have native := lookup
  unfold sockets.udp.UdpSockets.row_of at native
  simp only [lift, Std.bind_ok] at native
  obtain ⟨entries, read, _⟩ := Library.bind_ok_inv native
  have other : ∀ entry, entries.val[handle.row.val]? = some entry → entry.tag ≠ handle.tag := by
    intro entry present same
    have contradictory := lookup
    rw [udpRow_of_eq read, present] at contradictory
    dsimp only at contradictory
    rw [ite_eq_left same] at contradictory
    cases Library.ok_inj contradictory
  obtain ⟨room, written⟩ := udpSplit_invalidHandle read other
  exact ⟨lookup, room, written⟩

/-- Close immediately refuses both split-send calls made with the old handle,
including an accepted close that leaves queued packets in a Leaving row. -/
theorem udpSplit_close_refuses_stale {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {capacity : Usize} {handle : sockets.UdpHandle}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (run : sockets.udp_calls.UdpSockets.close udp before handle = ok (.Ok (), after)) :
    UdpSocketOccupiedTable udp after capacity ∧
    (∃ slot entries entry row, UdpCloseOutcome udp before after handle slot entries entry row) ∧
    UdpSplitStaleHandle udp after handle := by
  obtain ⟨occupied, ⟨slot, entries, entry, row, closed⟩⟩ := udpSockets_close_outcome rows entriesLaw table minted run
  exact ⟨occupied, ⟨slot, entries, entry, row, closed⟩, UdpSplitStaleHandle.of_lookup closed.stale⟩

/-- The same handle is refused both before and after the actual native
same-slot reallocation, while the fresh generation names that returned row. -/
theorem udpSplit_occupied_reuse_refuses_stale
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before closed added : Sockets} {old fresh : sockets.UdpHandle} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before.udp capacity) (minted : old.tag ≠ 0#u64)
    (release : sockets.SocketSet.remove_udp tcp udp before old = ok (.Ok (), closed))
    (allocate : sockets.SocketSet.add_udp tcp udp closed = ok (.Ok fresh, added)) (row : fresh.row = old.row) :
    UdpSplitStaleHandle udp closed.udp old ∧ UdpSplitStaleHandle udp added.udp old ∧
    fresh.tag ≠ 0#u64 ∧ fresh.tag ≠ old.tag ∧
    sockets.udp.UdpSockets.row_of udp added.udp fresh = ok (.Ok (UScalar.cast .Usize fresh.row)) := by
  obtain ⟨live, distinct, rejectedClose, rejectedReuse, nowNamed⟩ :=
    socketSet_occupied_reuse_generation_rejects_stale rows entriesLaw table minted release allocate row
  exact ⟨UdpSplitStaleHandle.of_lookup rejectedClose, UdpSplitStaleHandle.of_lookup rejectedReuse,
    live, distinct, nowNamed⟩

/-- The split-send stale generation receipt for the legacy table invariant. -/
theorem udpSplit_reuse_refuses_stale
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before closed added : Sockets} {old fresh : sockets.UdpHandle}
    (table : UdpSocketTableInv udp before.udp) (minted : old.tag ≠ 0#u64)
    (release : sockets.SocketSet.remove_udp tcp udp before old = ok (.Ok (), closed))
    (allocate : sockets.SocketSet.add_udp tcp udp closed = ok (.Ok fresh, added)) (row : fresh.row = old.row) :
    UdpSplitStaleHandle udp closed.udp old ∧ UdpSplitStaleHandle udp added.udp old ∧
    fresh.tag ≠ 0#u64 ∧ fresh.tag ≠ old.tag ∧
    sockets.udp.UdpSockets.row_of udp added.udp fresh = ok (.Ok (UScalar.cast .Usize fresh.row)) := by
  obtain ⟨_, occupied⟩ := table.to_occupied
  exact udpSplit_occupied_reuse_refuses_stale rows entriesLaw occupied minted release allocate row

#print axioms UdpSplitStaleHandle.of_lookup
#print axioms udpSplit_close_refuses_stale
#print axioms udpSplit_occupied_reuse_refuses_stale
#print axioms udpSplit_reuse_refuses_stale

end StackGlue.Poll
