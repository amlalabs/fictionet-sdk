import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Effect.Sockets.TcpShown
import StackProofs.Lemmas.StackStorageSliceVec
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_name
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice

/-! # The count of shown octets in a table of vectors

`peek_slice` writes it into the server's entry and `consume` takes it back to zero: the entries are
then the ones before the peek. Handles and names are the same all along. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "VecEntries" => alloc.vec.Vec sockets.TcpEntry
local notation "VecTable" =>
  sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)
    (alloc.vec.Vec (conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run))) (alloc.vec.Vec Owed)

/-- No socket was shown octets that are not taken yet. -/
def LoopbackNoneShown (table : VecTable) : Prop := ∀ entry ∈ table.entries.val, entry.shown = 0#usize

/-- The entries once the socket in slot 0 was shown `count` octets. -/
def loopbackShownEntries (entries : VecEntries) (count : Usize) : VecEntries :=
  alloc.vec.Vec.mk (entries.slice.set_opt 0#usize
    (entries.slice[(0#usize : Usize)]?.map ({ · with shown := count })))

/-- The table once the socket in slot 0 was shown `count` octets. -/
def loopbackShown (table : VecTable) (count : Usize) : VecTable :=
  { table with entries := loopbackShownEntries table.entries count }

theorem loopbackShown_written (table : VecTable) (count : Usize) :
    StackEffect.TcpShownWritten vecTcpSocketsMemory 0#usize count table (loopbackShown table count) :=
  ⟨table.entries.slice, alloc.vec.Vec.mk, rfl, rfl⟩

private theorem set_opt_map {entries : Slice sockets.TcpEntry} {slot count : Usize} {entry : sockets.TcpEntry}
    (at_ : entries.val[slot.val]? = some entry) :
    (entries.set_opt slot (entries[slot]?.map ({ · with shown := count }))).val =
      entries.val.set slot.val { entry with shown := count } := by
  rw [slice_getElem?_eq_val, at_, Slice.set_opt_val_eq]
  exact list_set_opt_some _ _ _

theorem loopbackShownEntries_val {entries : VecEntries} {entry : sockets.TcpEntry} (count : Usize)
    (at_ : entries.val[0]? = some entry) :
    (loopbackShownEntries entries count).val = entries.val.set 0 { entry with shown := count } :=
  set_opt_map (slot := 0#usize) at_

/-- A read writes the count of its own entry and nothing else. -/
theorem loopback_shown_moved {table after : VecTable} {slot : Usize} {entry : sockets.TcpEntry}
    (moved : StackEffect.TcpShownMoved vecTcpSocketsMemory slot table after)
    (at_ : table.entries.val[slot.val]? = some entry) :
    ∃ shown, after.entries.val = table.entries.val.set slot.val { entry with shown := shown } := by
  obtain rfl | ⟨count, entries, back, lent, rfl⟩ := moved
  · obtain ⟨_, held⟩ := List.getElem?_eq_some_iff.mp at_
    refine ⟨entry.shown, ?_⟩
    subst held
    exact (List.set_getElem_self _).symm
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (show ok (table.entries.slice, alloc.vec.Vec.mk) = _ from lent)
    exact ⟨count, set_opt_map at_⟩

theorem LoopbackNoneShown.of_same {table after : VecTable} (fresh : LoopbackNoneShown table)
    (same : after.entries = table.entries) : LoopbackNoneShown after := by
  unfold LoopbackNoneShown; rw [same]; exact fresh

private theorem entries_read (entries : VecEntries) :
    vecTcpSocketsMemory.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref entries = ok entries.slice := rfl

private theorem entry_get (entries : VecEntries) (slot : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) entries.slice slot =
      ok entries.val[slot.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice; rfl

theorem LoopbackNoneShown.shown_at {table : VecTable} (fresh : LoopbackNoneShown table) (slot : Usize) :
    sockets.tcp_data.TcpSockets.shown_at vecTcpSocketsMemory table slot = ok 0#usize := by
  rw [StackEffect.tcpSockets_shown_at_eq (entries_read _), slice_getElem?_eq_val,
    show table.entries.slice.val = table.entries.val from rfl]
  cases at_ : table.entries.val[slot.val]? with
  | none => rfl
  | some entry => exact congrArg ok (fresh entry (List.mem_of_getElem? at_))

/-- The server's socket has an entry, for it has a name to receive under. -/
private theorem entry_of_named {table : VecTable} {nm : fictionet_interface_streams.tcp.TcpName}
    (named : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory table 0#usize = ok (.Ok nm)) :
    ∃ entry, table.entries.val[0]? = some entry := by
  cases at_ : table.entries.val[0]? with
  | some entry => exact ⟨entry, rfl⟩
  | none =>
    unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at named
    simp only [entries_read, entry_get, Std.bind_ok, show ((0#usize : Usize).val) = 0 from rfl, at_] at named
    cases Library.ok_inj named

section

variable {table : VecTable} {nm : fictionet_interface_streams.tcp.TcpName}
  (named : sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory table 0#usize = ok (.Ok nm)) (count : Usize)

include named

theorem loopbackShown_shown_at :
    sockets.tcp_data.TcpSockets.shown_at vecTcpSocketsMemory (loopbackShown table count) 0#usize = ok count := by
  obtain ⟨entry, at_⟩ := entry_of_named named
  have now : (loopbackShown table count).entries.val[0]? = some { entry with shown := count } := by
    change (loopbackShownEntries table.entries count).val[0]? = _
    rw [loopbackShownEntries_val count at_]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  rw [StackEffect.tcpSockets_shown_at_eq (entries_read _), slice_getElem?_eq_val]
  exact congrArg (fun e : Option sockets.TcpEntry => ok ((e.map (·.shown)).getD 0#usize)) now

theorem loopbackShown_recv_name :
    sockets.tcp_data.TcpSockets.recv_name vecTcpSocketsMemory (loopbackShown table count) 0#usize = ok (.Ok nm) := by
  obtain ⟨entry, at_⟩ := entry_of_named named
  have now : (loopbackShown table count).entries.val[0]? = some { entry with shown := count } := by
    change (loopbackShownEntries table.entries count).val[0]? = _
    rw [loopbackShownEntries_val count at_]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
  unfold sockets.tcp_data.TcpSockets.recv_name sockets.tcp.TcpSockets.name_at at named ⊢
  simp only [entries_read, entry_get, Std.bind_ok, show ((0#usize : Usize).val) = 0 from rfl, at_] at named
  simp only [entries_read, entry_get, Std.bind_ok, show ((0#usize : Usize).val) = 0 from rfl, now]
  exact named

theorem loopbackShown_row_of (handle : sockets.TcpHandle) :
    sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory (loopbackShown table count) handle =
      sockets.tcp.TcpSockets.row_of vecTcpSocketsMemory table handle := by
  obtain ⟨entry, at_⟩ := entry_of_named named
  unfold sockets.tcp.TcpSockets.row_of
  simp only [lift, entries_read, entry_get, Std.bind_ok, show (loopbackShown table count).entries = loopbackShownEntries table.entries count from rfl]
  rw [loopbackShownEntries_val count at_]
  by_cases zero : (UScalar.cast .Usize handle.row : Usize).val = 0
  · rw [zero, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1, at_]
  · rw [List.getElem?_set_ne (Ne.symm zero)]

/-- Taking what was shown leaves the entries as they were before the peek. -/
theorem loopbackShownEntries_taken (fresh : LoopbackNoneShown table) :
    loopbackShownEntries (loopbackShownEntries table.entries count) 0#usize = table.entries := by
  obtain ⟨entry, at_⟩ := entry_of_named named
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have zero := fresh entry (List.mem_of_getElem? at_)
  apply alloc.vec.Vec.ext
  have now : (loopbackShownEntries table.entries count).val[0]? = some { entry with shown := count } := by
    rw [loopbackShownEntries_val count at_]
    exact List.getElem?_set_self inside
  rw [loopbackShownEntries_val 0#usize now, loopbackShownEntries_val count at_, List.set_set]
  have same : ({ entry with shown := 0#usize } : sockets.TcpEntry) = entry := by rw [← zero]
  obtain ⟨_, held⟩ := List.getElem?_eq_some_iff.mp at_
  change table.entries.val.set 0 ({ entry with shown := 0#usize } : sockets.TcpEntry) = _
  rw [same, ← held]
  exact List.set_getElem_self _

/-- `consume` of all that was shown writes the entries back as they were before the peek. -/
theorem loopbackShown_taken (fresh : LoopbackNoneShown table) {sent : VecTable}
    (same : sent.entries = loopbackShownEntries table.entries count) :
    StackEffect.TcpShownWritten vecTcpSocketsMemory 0#usize (core.num.Usize.saturating_sub count count) sent
      { sent with entries := table.entries } := by
  have none_ : core.num.Usize.saturating_sub count count = 0#usize :=
    UScalar.eq_of_val_eq ((Library.usize_saturating_sub_val _ _).trans (Nat.sub_self _))
  have wrote := loopbackShown_written sent 0#usize
  rw [none_]
  rwa [loopbackShown, same, loopbackShownEntries_taken named count fresh] at wrote

end

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

/-- The entries only say which row a send goes to. -/
theorem tcpSockets_send_slice_entries {table after : sockets.tcp.TcpSockets TM TE B G C O} {entries : TE}
    {handle : sockets.TcpHandle} {slot : Usize} {data : Slice U8}
    {answer : core.result.Result Usize sockets.tcp.SendError}
    (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
    (row' : sockets.tcp.TcpSockets.row_of tcp { table with entries := entries } handle = ok (.Ok slot))
    (room : table.room_given = false)
    (run : sockets.tcp_data.TcpSockets.send_slice tcp table handle data = ok (answer, after)) :
    sockets.tcp_data.TcpSockets.send_slice tcp { table with entries := entries } handle data =
      ok (answer, { after with entries := entries }) ∧ after.entries = table.entries := by
  unfold sockets.tcp_data.TcpSockets.send_slice at run ⊢
  rw [row, Std.bind_ok] at run
  rw [row', Std.bind_ok]
  simp only [room, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, StackEffect.tcpSockets_mark_input_eq] at run ⊢
  obtain ⟨⟨said, host⟩, wrote, run⟩ := Library.bind_ok_inv run
  rw [wrote, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  cases said with
  | Err _ => cases Library.ok_inj run; exact ⟨rfl, rfl⟩
  | Ok count =>
    dsimp only at run ⊢
    by_cases some_ : count > 0#usize
    · rw [ite_eq_left some_] at run ⊢; cases Library.ok_inj run; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right some_] at run ⊢; cases Library.ok_inj run; exact ⟨rfl, rfl⟩

#print axioms loopback_shown_moved
#print axioms loopbackShown_taken
#print axioms tcpSockets_send_slice_entries

end StackGlue.Poll
