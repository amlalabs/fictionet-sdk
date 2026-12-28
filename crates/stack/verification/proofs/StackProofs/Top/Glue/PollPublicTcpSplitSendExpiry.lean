import StackProofs.Top.Glue.PollPublicTcpSplitSendWritten
import StackProofs.Top.Glue.PollPublicTcpSplitSendSettle
import StackProofs.Top.Glue.PollPublicNetListenerHandles
import StackProofs.Effect.Sockets.FinishPoll
import StackProofs.Effect.Sockets.Close
import StackProofs.Effect.Sockets.RoomsEnded

/-! # How a room ends

A room ends when a later `send_room` on its socket is given another, when its socket
is closed, aborted, opened again, removed or released, and when a poll that came after
it finishes. The poll count then differs from the room's. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- The poll count after a finished poll: one more, wrapping, when a room was given
since the last one, and the same when none was. -/
def tcpEpochAfterPoll (table : TcpSocks) : U64 :=
  if table.touched && table.room_given then core.num.U64.wrapping_add table.epoch 1#u64 else table.epoch

/-- What a finished poll leaves of a room: all of it, or none where the poll count starts again at zero. -/
def tcpRoomAfterPoll (table : TcpSocks) (room : Usize) : Usize :=
  if (table.touched && table.room_given) = true ∧ tcpEpochAfterPoll table = 0#u64 then 0#usize else room

/-- The closing sweep of a poll, over a table with or without sockets that are leaving. -/
theorem socketSet_finish_egress_poll_rooms (law : SliceLawful EntriesRef EntriesMut) {before after : Sockets}
    {changed : Bool} (ran : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (changed, after)) :
    after.tcp.epoch = tcpEpochAfterPoll before.tcp ∧
      TcpEntriesRooms tcp (tcpRoomAfterPoll before.tcp) before.tcp after.tcp ∧
      (before.tcp.touched = true → after.tcp.room_given = false) := by
  unfold sockets.upper.SocketSet.finish_egress_poll at ran
  cases touched : before.tcp.touched with
  | false =>
    simp only [touched, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    have same : tcpRoomAfterPoll before.tcp = id := by funext; simp [tcpRoomAfterPoll, touched]
    exact ⟨by simp [tcpEpochAfterPoll, touched], same ▸ .of_same rfl, fun no => by cases no⟩
  | true =>
    simp only [touched, ↓reduceIte] at ran
    obtain ⟨⟨entries, epoch, given⟩, counted, ran⟩ := Library.bind_ok_inv ran
    have ended := StackEffect.rooms_ended counted
    obtain rfl := ended.cleared
    have count : epoch = tcpEpochAfterPoll before.tcp := by
      simpa only [tcpEpochAfterPoll, touched, Bool.true_and] using ended.counted
    have rooms : TcpEntriesRooms tcp (tcpRoomAfterPoll before.tcp) before.tcp { before.tcp with entries } := by
      have left := ended.left
      split at left
      · rename_i zero
        obtain ⟨old, new, read, read', length, forgot⟩ := left.read law
        intro es reads
        obtain rfl := Library.ok_inj (read.symm.trans reads)
        refine ⟨new, read', length, fun i entry entry' here here' => ?_⟩
        obtain ⟨was, at_, rfl⟩ := forgot i.val entry' here'
        obtain rfl := Option.some.inj (at_.symm.trans here)
        exact ⟨(ite_eq_left ⟨by simp [touched, zero.1], count ▸ zero.2⟩).symm, rfl, rfl⟩
      · rename_i more
        have same : tcpRoomAfterPoll before.tcp = id := by
          funext room
          exact ite_eq_right fun zero => more ⟨by simpa [touched] using zero.1, count.trans zero.2⟩
        exact same ▸ .of_same left
    simp only [uncurry_apply_pair] at ran
    split at ran
    · obtain ⟨⟨_, settled⟩, sweep, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      have kept := tcpSockets_settle_pending_rooms law sweep
      exact ⟨kept.epoch.trans count, rooms.trans kept.entries, fun _ => kept.given⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨count, rooms, fun _ => rfl⟩

/-- A poll count and the next one differ, also when the count wraps. -/
theorem u64_next_ne (epoch : U64) : core.num.U64.wrapping_add epoch 1#u64 ≠ epoch := by
  intro same
  have value := congrArg UScalar.val same
  rw [core.num.U64.wrapping_add_val_eq] at value
  have bound := epoch.hBounds
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  have one : (1#u64 : U64).val = 1 := rfl
  have bound' : epoch.val < 2 ^ 64 := bound
  rw [size, one] at value
  omega

/-- Where no room is newer than the poll count, and a room of the count has set both marks, every room
is older than the count after a finished poll. -/
theorem tcpRoomAfterPoll_old {table : TcpSocks} {room : Usize} {epoch : U64}
    (dated : room ≠ 0#usize → epoch.val ≤ table.epoch.val)
    (marked : room ≠ 0#usize → epoch = table.epoch → table.touched = true ∧ table.room_given = true)
    (left : tcpRoomAfterPoll table room ≠ 0#usize) : epoch.val < (tcpEpochAfterPoll table).val := by
  unfold tcpRoomAfterPoll at left
  split at left
  · exact absurd rfl left
  rename_i more
  unfold tcpEpochAfterPoll at more ⊢
  cases both : table.touched && table.room_given with
  | false =>
    refine Nat.lt_of_le_of_ne (dated left) fun same => ?_
    obtain ⟨touched, given⟩ := marked left (UScalar.eq_of_val_eq same)
    simp [touched, given] at both
  | true =>
    simp only [both, true_and, ↓reduceIte] at more ⊢
    have old := dated left
    have bound : table.epoch.val < 2 ^ 64 := table.epoch.hBounds
    have zero : (core.num.U64.wrapping_add table.epoch 1#u64).val ≠ 0 := fun none => more (UScalar.eq_of_val_eq none)
    have size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
    rw [core.num.U64.wrapping_add_val_eq, size, show (1#u64 : U64).val = 1 from rfl] at zero ⊢
    omega

/-- The entry a handle selects in a table whose rooms are what `left` made of them. -/
theorem TcpEntriesRooms.selects {left : Usize → Usize} {before after : TcpSocks}
    (kept : TcpEntriesRooms tcp left before after)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp before handle slot entry) :
    ∃ entry', TcpEntryAt tcp after handle slot entry' ∧ entry'.room = left entry.room ∧
      entry'.room_epoch = entry.room_epoch := by
  obtain ⟨entries, read, at_⟩ := selected.read
  obtain ⟨entries', read', length, same⟩ := kept entries read
  have inside : slot.val < entries'.val.length := by
    have := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm.trans at_)).1
    have l : entries'.val.length = entries.val.length := length
    omega
  have at' : entries'[slot]? = some (entries'.val[slot.val]'inside) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem inside
  obtain ⟨room, epoch, tag⟩ := same slot entry _ at_ at'
  have place : slot = UScalar.cast .Usize handle.row :=
    UScalar.eq_of_val_eq (selected.row.trans (u32_cast_usize_val _).symm)
  exact ⟨_, ⟨tcpSockets_row_of_ok_iff.mpr ⟨entries', _, read', place, at', tag.trans selected.tag⟩,
    selected.row, ⟨entries', read', at'⟩, tag.trans selected.tag⟩, room, epoch⟩

/-- The entry a handle selects is the same where the entries are. -/
theorem TcpEntryAt.of_entries {before after : TcpSocks} (same : after.entries = before.entries)
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    (selected : TcpEntryAt tcp before handle slot entry) : TcpEntryAt tcp after handle slot entry := by
  refine ⟨?_, selected.row, by rw [same]; exact selected.read, selected.tag⟩
  have ran := selected.selected
  unfold sockets.tcp.TcpSockets.row_of at ran ⊢
  rw [same]
  exact ran

/-- A room given before the poll finished is refused after it. `send_room` sets both
marks, and no call but the end of a poll takes `room_given` back. -/
theorem tcpSockets_room_expired_by_poll (law : SliceLawful EntriesRef EntriesMut) {before after : Sockets}
    {moment : U64} {changed : Bool} {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    {count : Usize} (positive : count ≠ 0#usize)
    (selected : TcpEntryAt tcp before.tcp handle slot entry) (current : entry.room_epoch = before.tcp.epoch)
    (touched : before.tcp.touched = true) (given : before.tcp.room_given = true)
    (ran : sockets.upper.SocketSet.finish_poll tcp udp before moment = ok (changed, after)) :
    ∃ last, sockets.tcp_data.TcpSockets.send_written tcp after.tcp handle count =
      ok (.Err .InvalidCount, last) := by
  obtain ⟨_, _, sweep⟩ := StackEffect.socketSet_finish_poll_iff.mp ran
  obtain ⟨epoch, rooms, _⟩ := socketSet_finish_egress_poll_rooms law sweep
  obtain ⟨entry', selected', _, same⟩ := rooms.selects (.of_entries (by rfl) selected)
  obtain ⟨last, refused, _⟩ := tcpSockets_send_written_invalid_count law selected' positive
    (.inl (by
      rw [same, current, epoch]
      unfold tcpEpochAfterPoll
      simp only [touched, given, Bool.and_self, ↓reduceIte]
      exact (u64_next_ne _).symm))
  exact ⟨last, refused⟩

/-- A closed socket has no room, whatever CLOSE did to the connection. -/
theorem tcpSockets_room_ended_by_close (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} (positive : count ≠ 0#usize)
    (ran : sockets.tcp_calls.TcpSockets.close tcp before handle = ok (.Ok (), after)) :
    ∃ last, sockets.tcp_data.TcpSockets.send_written tcp after handle count = ok (.Err .InvalidCount, last) := by
  cases StackEffect.close_to_run ran with
  | taken row drop =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of row
    obtain ⟨dropped, drop', cleared⟩ := tcpSockets_drop_room_at law selected
    obtain rfl := Library.ok_inj (drop.symm.trans drop')
    refine tcpSockets_send_written_no_room law
      (TcpEntryAt.of_entries ?_ (cleared.selects selected rfl)) positive rfl
    rfl

/-- An aborted socket has no room. -/
theorem tcpSockets_room_ended_by_abort (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {count : Usize} (positive : count ≠ 0#usize)
    (ran : sockets.tcp_calls.TcpSockets.abort tcp before handle = ok (.Ok (), after)) :
    ∃ last, sockets.tcp_data.TcpSockets.send_written tcp after handle count = ok (.Err .InvalidCount, last) := by
  unfold sockets.tcp_calls.TcpSockets.abort at ran
  obtain ⟨found, lookup, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ran
  | Ok slot =>
    obtain ⟨entry, selected⟩ := TcpEntryAt.of_row_of lookup
    obtain ⟨dropped, drop, cleared⟩ := tcpSockets_drop_room_at law selected
    simp only [core.result.Result.Insts.CoreOpsTry.branch, drop, Std.bind_ok] at ran
    have ended : after.entries = dropped.entries →
        ∃ last, sockets.tcp_data.TcpSockets.send_written tcp after handle count = ok (.Err .InvalidCount, last) :=
      fun same => tcpSockets_send_written_no_room law ((cleared.selects selected rfl).of_entries same) positive rfl
    obtain ⟨⟨outcome, host⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    obtain ⟨⟨host', reset⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    split at ran
    · simp only [sockets.tcp.TcpSockets.mark_input, Std.bind_ok] at ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact ended rfl
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact ended rfl

/-- A socket opened again has no room: the step every accepted `listen` and `connect` ends with. -/
theorem tcpSockets_room_ended_by_open (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {handle : sockets.TcpHandle} {slot : Usize} {entry : sockets.TcpEntry}
    {connection : fictionet_interface_streams.tcp.TcpName} {endpoint : sockets.ListenEndpoint}
    {count : Usize} (positive : count ≠ 0#usize) (selected : TcpEntryAt tcp before handle slot entry)
    (ran : sockets.tcp.TcpSockets.finish_open tcp before slot connection endpoint = ok after) :
    ∃ last, sockets.tcp_data.TcpSockets.send_written tcp after handle count = ok (.Err .InvalidCount, last) := by
  unfold sockets.tcp.TcpSockets.finish_open at ran
  obtain ⟨settings, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨entries, back, write, at_, written⟩ := tcpEntry_write law selected
    { entry with opened := some connection.generation, listen := endpoint, icmp := none, abandoned := 0#u64,
                 room := 0#usize, shown := 0#usize }
  simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut, at_,
    sockets.tcp.TcpSockets.mark_input] at ran
  obtain ⟨_, _, same⟩ := tcpSockets_give_changed_keeps_meta ran
  have now := TcpEntryAt.of_entries (after := after) (by exact same) (written.selects selected rfl)
  exact tcpSockets_send_written_no_room law now positive rfl

/-- A refused handle lends nothing, and the table goes back as it was. -/
theorem tcpSockets_send_room_invalid_handle {table : TcpSocks} {handle : sockets.TcpHandle}
    (refused : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
    sockets.tcp_data.TcpSockets.send_room tcp table handle = ok (.Err .InvalidHandle, fun _ => table) := by
  unfold sockets.tcp_data.TcpSockets.send_room
  simp only [refused, Std.bind_ok]

/-- The handle of a removed socket is refused by both calls, for every count. -/
theorem tcpSockets_room_ended_by_remove (law : SliceLawful EntriesRef EntriesMut) {before after : Sockets}
    {handle : sockets.TcpHandle} (count : Usize) (named : handle.tag ≠ 0#u64)
    (ran : sockets.SocketSet.remove_tcp tcp udp before handle = ok (.Ok (), after)) :
    sockets.tcp_data.TcpSockets.send_written tcp after.tcp handle count =
      ok (.Err .InvalidHandle, after.tcp) ∧
    sockets.tcp_data.TcpSockets.send_room tcp after.tcp handle =
      ok (.Err .InvalidHandle, fun _ => after.tcp) := by
  have refused := (socketSet_remove_tcp_invalidates_handle law named ran).2.2.2.1
  exact ⟨tcpSockets_send_written_invalid_handle count refused, tcpSockets_send_room_invalid_handle refused⟩

/-- The handle of a released socket is refused by both calls, for every count. -/
theorem tcpSockets_room_ended_by_release (law : SliceLawful EntriesRef EntriesMut) {before after : Sockets}
    {handle : sockets.TcpHandle} (count : Usize) (named : handle.tag ≠ 0#u64)
    (ran : sockets.SocketSet.release_tcp tcp udp before handle = ok (.Ok (), after)) :
    sockets.tcp_data.TcpSockets.send_written tcp after.tcp handle count =
      ok (.Err .InvalidHandle, after.tcp) ∧
    sockets.tcp_data.TcpSockets.send_room tcp after.tcp handle =
      ok (.Err .InvalidHandle, fun _ => after.tcp) := by
  have refused := (socketSet_release_tcp_invalidates_handle law named ran).2.2.2.1
  exact ⟨tcpSockets_send_written_invalid_handle count refused, tcpSockets_send_room_invalid_handle refused⟩

/-- The row that `add` names holds an empty entry with the new tag. -/
private theorem add_loop_names (law : SliceLawful EntriesRef EntriesMut) (set : U32) (rows : Usize) :
    ∀ (table : TE) (held slot : Usize) (out : core.result.Result sockets.TcpHandle sockets.Full × TE × Usize),
      sockets.tcp.TcpSockets.add_loop tcp table held set rows slot = ok out →
      ∀ handle, out.1 = .Ok handle → ∃ entries entry, (EntriesRef).as_ref out.2.1 = ok entries ∧
        entries[(UScalar.cast .Usize handle.row : Usize)]? = some entry ∧ entry.tag = handle.tag ∧
        entry.room = 0#usize := by
  apply sockets.tcp.TcpSockets.add_loop.fixpoint_induct tcp set rows
    (motive := fun loop => ∀ table held slot out, loop table held slot = ok out →
      ∀ handle, out.1 = .Ok handle → ∃ entries entry, (EntriesRef).as_ref out.2.1 = ok entries ∧
        entries[(UScalar.cast .Usize handle.row : Usize)]? = some entry ∧ entry.tag = handle.tag ∧
        entry.room = 0#usize)
  · exact Loop.answers_admissible3 _
  · intro loop ih table held slot out run handle named
    dsimp only at run
    split at run
    · obtain ⟨entries, back, read, write, kept⟩ := law table
      simp only [write, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut] at run
      cases at_ : entries[slot]? with
      | none =>
        rw [at_] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact ih _ _ _ _ run handle named
      | some entry =>
        rw [at_] at run
        obtain ⟨free, _, run⟩ := Library.bind_ok_inv run
        have skip : ∀ {next : TE}, (do let at1 ← slot + 1#usize; loop next held at1) = ok out →
            ∃ entries entry, (EntriesRef).as_ref out.2.1 = ok entries ∧
              entries[(UScalar.cast .Usize handle.row : Usize)]? = some entry ∧ entry.tag = handle.tag ∧
              entry.room = 0#usize :=
          fun {next} run => by
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact ih next _ _ _ run handle named
        cases free with
        | false => exact skip run
        | true =>
          simp only [↓reduceIte] at run
          split at run
          · obtain ⟨generation, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨tag, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨row, place, run⟩ := Library.bind_ok_inv run
            cases row with
            | none =>
              obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              exact ih _ _ _ _ run handle named
            | some row =>
              obtain rfl := Library.ok_inj run
              obtain rfl := core.result.Result.Ok.inj named
              have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm.trans at_)).1
              have here : (UScalar.cast .Usize row : Usize) = slot := by
                unfold sockets.row_u32 at place
                simp only [lift, Std.bind_ok] at place
                split at place
                · cases Library.ok_inj place
                · rename_i small
                  obtain rfl := Option.some.inj (Library.ok_inj place)
                  apply UScalar.eq_of_val_eq
                  have top : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = core.num.U32.MAX.val :=
                    u32_cast_usize_val _
                  have small' : slot.val ≤ core.num.U32.MAX.val := by
                    rw [← top]; exact Nat.not_lt.mp small
                  have max : core.num.U32.MAX.val < 2 ^ 32 := core.num.U32.MAX.hBounds
                  rw [u32_cast_usize_val, UScalar.cast_val_eq]
                  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small' max)
              refine ⟨_, { sockets.TcpEntry.EMPTY with tag := tag, generation := generation, state := .Named },
                kept _ (by simp [Slice.length]), ?_, rfl, ?_⟩
              · change (entries.set_opt slot _)[(UScalar.cast .Usize row : Usize)]? = _
                rw [here]
                exact slice_set_opt_some_getElem?_self entries slot _ inside
              · simp [sockets.TcpEntry.EMPTY]
          · exact skip run
    · obtain rfl := Library.ok_inj run
      cases named

/-- A row named again starts with no room, and an old handle of the row is refused. -/
theorem tcpSockets_room_after_add (law : SliceLawful EntriesRef EntriesMut) {before after : TcpSocks}
    {handle old : sockets.TcpHandle} {count : Usize} (positive : count ≠ 0#usize)
    (ran : sockets.tcp.TcpSockets.add tcp before = ok (.Ok handle, after)) :
    (∃ last, sockets.tcp_data.TcpSockets.send_written tcp after handle count = ok (.Err .InvalidCount, last)) ∧
    (old.row = handle.row → old.tag ≠ handle.tag →
      sockets.tcp_data.TcpSockets.send_written tcp after old count = ok (.Err .InvalidHandle, after)) := by
  unfold sockets.tcp.TcpSockets.add at ran
  obtain ⟨rows, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨answer, entries', held⟩, loop, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨entries, entry, read, at_, tag, room⟩ := add_loop_names law _ _ _ _ _ _ loop handle rfl
  have selected : TcpEntryAt tcp { before with entries := entries', count := held } handle
      (UScalar.cast .Usize handle.row) entry :=
    ⟨tcpSockets_row_of_ok_iff.mpr ⟨entries, entry, read, rfl, at_, tag⟩, u32_cast_usize_val _,
      ⟨entries, read, at_⟩, tag⟩
  refine ⟨tcpSockets_send_written_no_room law selected positive room, fun row other => ?_⟩
  refine tcpSockets_send_written_invalid_handle count (tcpSockets_row_of_err_of_ne read fun found here same => ?_)
  rw [row] at here
  obtain rfl := Option.some.inj (at_.symm.trans here)
  exact other (same.symm.trans tag)

end StackGlue.Poll
