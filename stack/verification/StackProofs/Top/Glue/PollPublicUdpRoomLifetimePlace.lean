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

/-- What `send_written` answers while the room stands. When the queue was emptied since and
the room does not start at octet 0, the count is refused. Else the datagram is judged as a
`send_slice` to the same place would be now: a refusal is the answer and no row changes,
and a datagram that may go is queued with the caller's octets, from the source found now. -/
def UdpRoomCommits (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) {RS MS : Std.Usize}
    (st : fictionet_stack.Stack RS MS) (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P)
    (entry : sockets.UdpEntry) (written : Slice U8) : Prop :=
  if row.tx.len = 0#usize ∧ entry.pending.place ≠ 0#usize then
    ∃ after, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidCount, after) ∧
      UdpSplitRowsSame udp table.udp.rows after.udp.rows
  else
    (∀ why, UdpEndsNow udp table st slot entry.df_mode entry.pending.to entry.pending.len (.Err why) →
      ∃ after, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err why, after) ∧
        UdpSplitRowsSame udp table.udp.rows after.udp.rows) ∧
    ∀ loc rem check,
      UdpEndsNow udp table st slot entry.df_mode entry.pending.to entry.pending.len (.Ok (loc, rem, check)) →
      ∃ after tx octets, sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Ok (), after) ∧
        UdpSplitRowWritten udp table.udp.rows after.udp.rows slot row { row with tx := tx } ∧
        UdpQueueAppended (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx (udpSplitMeta row entry loc check) ∧
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok octets ∧
        UdpQueue.octetsOf octets.val (udpSplitMeta row entry loc check) = written.val

theorem UdpRoomLive.commit {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} (live : UdpRoomLive udp table handle slot row pending written) {RS MS : Std.Usize}
    (st : fictionet_stack.Stack RS MS) :
    ∃ entry, UdpSplitEntryAt udp table handle slot entry ∧ entry.pending = pending ∧
      UdpRoomCommits udp table st handle slot row entry written := by
  obtain ⟨entry, selected, rfl⟩ := live.stands.entry
  obtain ⟨q, es, met, pay, view, found, aged⟩ := live.home
  obtain ⟨_, es', met', now, _, _⟩ := aged.view view
  have placed := aged.place view found
  refine ⟨entry, selected, rfl, ?_⟩
  unfold UdpRoomCommits
  split
  · rename_i emptied
    rw [ite_eq_left emptied.1] at placed
    have elsewhere : some 0#usize ≠ some entry.pending.place := fun h => emptied.2 (Option.some.inj h).symm
    obtain ⟨after, ran⟩ := udpSockets_send_written_of_moved (st := st) entriesLaw selected live.stands.active
      live.stands.read placed elsewhere
    refine ⟨after, ran, ?_⟩
    rcases live.stands.written_call storage entriesLaw ran with ⟨h, _⟩ | ⟨rows, _⟩ | ⟨_, rows, _⟩
    · cases h
    · exact rows
    · exact rows
  · rename_i stays
    have there : udpSplitPlace udp row entry.pending.len = ok (some entry.pending.place) := by
      refine placed.trans (congrArg (fun p => ok (some p)) ?_)
      split
      · rename_i zero
        by_contra h
        exact stays ⟨zero, fun p => h p.symm⟩
      · rfl
    refine ⟨fun why judged => ?_, fun loc rem check judged => ?_⟩
    · obtain ⟨_, ran⟩ := udpSockets_send_written_of_refused entriesLaw selected live.stands.active
        live.stands.read there judged
      exact ⟨_, ran, rfl, fun _ => rfl⟩
    · obtain ⟨after, ran⟩ := live.stands.commits storage entriesLaw now there selected judged
      rcases live.stands.written_call storage entriesLaw ran with
        ⟨_, entry', tx, octets, loc', check', sel, _, rows, appended, read, bytes, found', _⟩ |
        ⟨_, _, _, _, _, h, _⟩ | ⟨h, _⟩
      · obtain ⟨-, rfl⟩ := selected.unique sel
        cases judged with
        | taken read' found'' =>
          obtain rfl := Option.some.inj (Library.ok_inj (live.stands.read.symm.trans read'))
          obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj (found'.symm.trans found'')))
          exact ⟨after, tx, octets, ran, rows, appended, read, bytes⟩
      · cases h
      · cases h

/-- What `send_written` answers when there is no room: the handle is refused, or the
count is. No row changes. -/
theorem UdpRoomOver.written {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {table : UdpSocks}
    {handle : sockets.UdpHandle} (over : UdpRoomOver udp table handle) {RS MS : Std.Usize}
    (st : fictionet_stack.Stack RS MS) :
    ∃ after, after.udp = table.udp ∧
      (sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) ∧ after = table ∧
          sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidHandle, after) ∨
        sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidCount, after)) := by
  cases over with
  | refused row =>
    exact ⟨table, rfl, .inl ⟨row, rfl, udpSockets_send_written_of_stale row⟩⟩
  | noRoom selected none_ =>
    obtain ⟨after, ran⟩ := udpSockets_send_written_of_none (st := st) entriesLaw selected none_
    refine ⟨after, ?_, .inr ran⟩
    cases udpSockets_send_written_call storage entriesLaw ran with
    | noRoom _ _ _ frame => rw [frame]
    | moved other active | refused other active =>
      obtain ⟨rfl, rfl⟩ := selected.unique other
      exact absurd none_ active

end StackGlue.Poll
