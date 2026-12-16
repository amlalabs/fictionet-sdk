import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeQueue

/-! # What `send_written` answers while a room stands, and without one -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- The queue would put the datagram elsewhere now: the count is refused. -/
theorem udpSockets_send_written_moved {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {now : Option Usize} (stands : UdpRoomStands udp table handle slot row pending written)
    (placed : udpSplitPlace udp row pending.len = ok now) (elsewhere : now ≠ some pending.place) :
    ∃ after, sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Err .InvalidCount, after) := by
  obtain ⟨entry, selected, rfl⟩ := stands.entry
  obtain ⟨es, back, readEs, mutEs, keepEs⟩ := entriesLaw table.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es[slot]? = some entry := at_
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 table.udp.rows slot
  obtain rfl := Library.ok_inj (stands.read.symm.trans readRow)
  obtain ⟨old, new, _, readNew, at0, isNew⟩ :=
    udpSplitEntryWritten_of_back readEs keepEs at_ { entry with pending := sockets.udp.Pending.NONE }
  have now_ : new[slot]? = some { entry with pending := sockets.udp.Pending.NONE } := by
    show new.val[slot.val]? = _
    rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1
  have out : ∃ queued, sockets.udp_calls.UdpSockets.outbound udp
      { table with entries := back (es.set_opt slot (some { entry with pending := sockets.udp.Pending.NONE })) }
      slot entry.pending.source = ok queued := by
    unfold sockets.udp_calls.UdpSockets.outbound
    dsimp only
    rw [readRow, Std.bind_ok, readNew, Std.bind_ok]
    simp only [core.slice.Slice.get, Std.bind_ok, now_]
    exact ⟨_, rfl⟩
  obtain ⟨queued, out⟩ := out
  unfold sockets.udp_calls.UdpSockets.send_written
  simp only [selected.selected, Std.bind_ok, mutEs, core.slice.Slice.get_mut, uncurry_apply_pair, here, stands.active,
    ↓reduceIte, out, mutRow, placed]
  cases now with
  | none =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  | some p =>
    have apart : p ≠ entry.pending.place := fun h => elsewhere (congrArg some h)
    simp only [apart, ↓reduceIte, Std.bind_ok, Bool.false_eq_true]
    exact ⟨_, rfl⟩

/-- What `send_written` answers while the room stands. It is taken unless the queue was
emptied since and the room does not start at octet 0. What is queued is the caller's
datagram, with the source check made at `send_room`, whatever the host has now. -/
theorem UdpRoomLive.commit {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} (live : UdpRoomLive udp table handle slot row pending written) :
    ∃ after, if row.tx.len = 0#usize ∧ pending.place ≠ 0#usize then
        sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Err .InvalidCount, after) ∧
        UdpSplitRowsSame udp table.udp.rows after.udp.rows
      else
        sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Ok (), after) ∧
        ∃ entry tx octets, UdpSplitEntryAt udp table handle slot entry ∧ entry.pending = pending ∧
          UdpSplitRowWritten udp table.udp.rows after.udp.rows slot row { row with tx := tx } ∧
          UdpQueueAppended (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst row.tx tx (udpSplitMeta row entry) ∧
          (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref tx.payload = ok octets ∧
          UdpQueue.octetsOf octets.val (udpSplitMeta row entry) = written.val := by
  obtain ⟨q, es, met, pay, view, found, aged⟩ := live.home
  obtain ⟨_, es', met', now, _, _⟩ := aged.view view
  have placed := aged.place view found
  split
  · rename_i emptied
    rw [ite_eq_left emptied.1] at placed
    obtain ⟨after, ran⟩ := udpSockets_send_written_moved storage entriesLaw live.stands placed
      (fun h => emptied.2 (Option.some.inj h).symm)
    refine ⟨after, ran, ?_⟩
    rcases live.stands.written_call storage entriesLaw ran with ⟨h, _⟩ | ⟨_, rows, _⟩
    · cases h
    · exact rows
  · rename_i stays
    have there : udpSplitPlace udp row pending.len = ok (some pending.place) := by
      refine placed.trans (congrArg (fun p => ok (some p)) ?_)
      split
      · rename_i zero
        by_contra h
        exact stays ⟨zero, fun p => h p.symm⟩
      · rfl
    obtain ⟨after, ran⟩ := live.stands.commits storage entriesLaw now there
    refine ⟨after, ran, ?_⟩
    rcases live.stands.written_call storage entriesLaw ran with ⟨_, rest⟩ | ⟨h, _⟩
    · exact rest
    · cases h

/-- What `send_written` answers when there is no room: the handle is refused, or the
count is. No row changes. -/
theorem UdpRoomOver.written {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} (over : UdpRoomOver udp table handle) :
    ∃ after, after.udp = table.udp ∧
      (sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) ∧ after = table ∧
          sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Err .InvalidHandle, after) ∨
        sockets.udp_calls.UdpSockets.send_written udp table handle = ok (.Err .InvalidCount, after)) := by
  cases over with
  | refused row =>
    refine ⟨table, rfl, .inl ⟨row, rfl, ?_⟩⟩
    unfold sockets.udp_calls.UdpSockets.send_written
    simp only [row, Std.bind_ok]
  | noRoom selected none_ =>
    obtain ⟨after, ran⟩ := udpSockets_send_written_of_none entriesLaw selected none_
    refine ⟨after, ?_, .inr ran⟩
    cases udpSockets_send_written_call storage entriesLaw ran with
    | noRoom _ _ _ frame => rw [frame]
    | moved other active =>
      obtain ⟨rfl, rfl⟩ := selected.unique other
      exact absurd none_ active

end StackGlue.Poll
