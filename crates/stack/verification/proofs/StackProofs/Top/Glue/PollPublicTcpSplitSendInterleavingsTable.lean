import StackProofs.Effect.CountedUserTimeout
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsStream
import StackProofs.Top.Glue.PollPublicTcpSplitSendSettle
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_hop_limit_setting
import FictionetStack.Groups.sockets_tcp_icmp_message
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_changed
import FictionetStack.Groups.sockets_tcp_TcpSockets_give_each
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_report
import FictionetStack.Groups.sockets_tcp_TcpSockets_keep_reports_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_one
import FictionetStack.Groups.sockets_tcp_TcpSockets_pull_reports

/-! # The frame of a room in the socket table

`TcpSlotMarks` is what a call keeps of one entry and of the marks a room rests on.
`TcpSlotFrame` adds the row, as SEND reads it. A room that stands stands after every
call with that frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The entry at `slot`: its room, the room's poll count, its tag and the connection it
opened are the same. -/
def TcpEntryRoomKept (tcp : sockets.TcpMemory TM TE B G C O) (slot : Usize) (before after : TcpSocks) : Prop :=
  ∀ entries entry, (tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst).as_ref before.entries = ok entries →
    entries[slot]? = some entry →
    ∃ entries' entry', (tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst).as_ref after.entries = ok entries' ∧
      entries'[slot]? = some entry' ∧ entry'.room = entry.room ∧ entry'.room_epoch = entry.room_epoch ∧
      entry'.tag = entry.tag ∧ entry'.opened = entry.opened

/-- The entry at `slot`, the poll count and the two marks a room rests on. -/
structure TcpSlotMarks (tcp : sockets.TcpMemory TM TE B G C O) (slot : Usize) (before after : TcpSocks) : Prop where
  entry : TcpEntryRoomKept tcp slot before after
  epoch : after.epoch = before.epoch
  given : before.room_given = true → after.room_given = true
  touched : before.touched = true → after.touched = true

/-- The marks and the row at `slot`. `dialed`: an active OPEN of another row was taken. -/
structure TcpSlotFrame (tcp : sockets.TcpMemory TM TE B G C O) (slot : Usize) (before after : TcpSocks)
    (dialed : Bool := false) : Prop extends TcpSlotMarks tcp slot before after where
  row : TcpRowSendKept tcp.fictionet_layer_tcpmemoryMemoryInst slot before.host after.host dialed

variable {dialed : Bool}

theorem TcpEntryRoomKept.of_same {slot : Usize} {before after : TcpSocks} (same : after.entries = before.entries) :
    TcpEntryRoomKept tcp slot before after :=
  fun entries entry read at_ => ⟨entries, entry, same ▸ read, at_, rfl, rfl, rfl, rfl⟩

theorem TcpEntryRoomKept.trans {slot : Usize} {a b c : TcpSocks} (first : TcpEntryRoomKept tcp slot a b)
    (second : TcpEntryRoomKept tcp slot b c) : TcpEntryRoomKept tcp slot a c := by
  intro entries entry read at_
  obtain ⟨_, _, read, at_, room, epoch, tag, opened⟩ := first entries entry read at_
  obtain ⟨_, _, read, at_, room', epoch', tag', opened'⟩ := second _ _ read at_
  exact ⟨_, _, read, at_, room'.trans room, epoch'.trans epoch, tag'.trans tag, opened'.trans opened⟩

theorem TcpSlotMarks.refl (slot : Usize) (table : TcpSocks) : TcpSlotMarks tcp slot table table :=
  ⟨.of_same rfl, rfl, id, id⟩

theorem TcpSlotMarks.trans {slot : Usize} {a b c : TcpSocks} (first : TcpSlotMarks tcp slot a b)
    (second : TcpSlotMarks tcp slot b c) : TcpSlotMarks tcp slot a c :=
  ⟨first.entry.trans second.entry, second.epoch.trans first.epoch, fun was => second.given (first.given was),
    fun was => second.touched (first.touched was)⟩

theorem TcpSlotFrame.refl (slot : Usize) (table : TcpSocks) : TcpSlotFrame tcp slot table table dialed :=
  ⟨.refl slot table, .refl slot table.host⟩

theorem TcpSlotFrame.trans {slot : Usize} {a b c : TcpSocks} (first : TcpSlotFrame tcp slot a b dialed)
    (second : TcpSlotFrame tcp slot b c dialed) : TcpSlotFrame tcp slot a c dialed :=
  ⟨first.toTcpSlotMarks.trans second.toTcpSlotMarks, first.row.trans second.row⟩

theorem TcpSlotFrame.any {slot : Usize} {a b : TcpSocks} (frame : TcpSlotFrame tcp slot a b) :
    TcpSlotFrame tcp slot a b dialed := ⟨frame.toTcpSlotMarks, frame.row.any⟩

/-- A room that stands stands after every call with the frame of its row. -/
theorem TcpRoomStands.of_frame {laws : TcpStorageLaws TcpMem} {loan : TcpRoomLoan} {before after : TcpSocks}
    (stands : TcpRoomStands tcp laws loan before) (frame : TcpSlotFrame tcp loan.slot before after dialed) :
    TcpRoomStands tcp laws loan after := by
  obtain ⟨⟨entry, selected, opened, length, count⟩, epoch, touched, given, conn, read, generation, owned, sending,
    run⟩ := stands
  obtain ⟨entries, readEntries, at_⟩ := selected.read
  obtain ⟨entries', entry', read', at', room, count', tag, opened'⟩ := frame.entry entries entry readEntries at_
  obtain ⟨conn', readRow, kept⟩ := frame.row conn read
  have place : loan.slot = UScalar.cast .Usize loan.handle.row :=
    UScalar.eq_of_val_eq (selected.row.trans (u32_cast_usize_val _).symm)
  refine ⟨⟨entry', ⟨tcpSockets_row_of_ok_iff.mpr ⟨entries', entry', read', place, at', tag.trans selected.tag⟩,
    selected.row, ⟨entries', read', at'⟩, tag.trans selected.tag⟩, opened'.trans opened, by rw [room]; exact length,
    count'.trans count⟩, frame.epoch.trans epoch, frame.touched touched, frame.given given, conn', readRow,
    kept.generation.trans generation, kept.orphaned.trans owned, ?_, ?_⟩
  · exact ⟨by rw [kept.state]; exact sending.state, kept.fin.trans sending.fin,
      by rw [kept.una, kept.buffer]; exact sending.sequence⟩
  · rw [kept.buffer]
    exact run

/-- One entry written back. On another entry nothing is asked of what was written. -/
theorem TcpEntryRoomKept.of_update (law : SliceLawful EntriesRef EntriesMut) {slot at_ : Usize}
    {before after : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    {f : sockets.TcpEntry → sockets.TcpEntry}
    (write : (EntriesMut).as_mut before.entries = ok (entries, back))
    (stored : after.entries = back (entriesUpdated entries at_ f))
    (keep : slot = at_ → ∀ e, (f e).room = e.room ∧ (f e).room_epoch = e.room_epoch ∧ (f e).tag = e.tag ∧
      (f e).opened = e.opened) : TcpEntryRoomKept tcp slot before after := by
  obtain ⟨_, _, read, write', kept⟩ := law before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write.symm.trans write')
  intro entries' entry read' at_'
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have length : (entriesUpdated entries at_ f).length = entries.length := by
    unfold entriesUpdated
    cases entries[at_]? <;> simp [Slice.length]
  have readAfter := kept _ length
  rw [← stored] at readAfter
  have inside : slot.val < entries.val.length :=
    (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries slot).symm.trans at_')).1
  cases held : entries[at_]? with
  | none =>
    refine ⟨_, entry, readAfter, ?_, rfl, rfl, rfl, rfl⟩
    unfold entriesUpdated
    rw [held, slice_set_opt_none_getElem?]
    exact at_'
  | some old =>
    by_cases here : slot = at_
    · subst here
      obtain rfl := Option.some.inj (held.symm.trans at_')
      refine ⟨_, f old, readAfter, ?_, keep rfl old⟩
      unfold entriesUpdated
      rw [held]
      exact slice_set_opt_some_getElem?_self entries slot (f old) inside
    · refine ⟨_, entry, readAfter, ?_, rfl, rfl, rfl, rfl⟩
      unfold entriesUpdated
      rw [held]
      exact (slice_set_opt_some_getElem?_ne entries at_ slot (f old) (Ne.symm here)).trans at_'

/-- The frame of a step that writes the host alone. -/
theorem TcpSlotFrame.of_host {slot : Usize} {before after : TcpSocks}
    (row : TcpRowSendKept TcpMem slot before.host after.host dialed) (entries : after.entries = before.entries)
    (epoch : after.epoch = before.epoch) (given : before.room_given = true → after.room_given = true)
    (touched : before.touched = true → after.touched = true) : TcpSlotFrame tcp slot before after dialed :=
  ⟨⟨.of_same entries, epoch, given, touched⟩, row⟩

/-! ### Reports -/

theorem tcpSockets_keep_report_frame (law : SliceLawful EntriesRef EntriesMut) (slot : Usize)
    {table after : TcpSocks} {connection} {report}
    (ran : sockets.tcp.TcpSockets.keep_report tcp table connection report = ok after) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.keep_report at ran
  obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
  have done : ∀ f : sockets.TcpEntry → sockets.TcpEntry,
      (∀ e, (f e).room = e.room ∧ (f e).room_epoch = e.room_epoch ∧ (f e).tag = e.tag ∧ (f e).opened = e.opened) →
      { table with entries := back (entriesUpdated entries connection.row f) } = after →
      TcpSlotFrame tcp slot table after := by
    rintro f keep rfl
    exact ⟨⟨.of_update law write rfl (fun _ => keep), rfl, id, id⟩, .of_rows rfl⟩
  have plain : ∀ {slice}, slice = entriesUpdated entries connection.row id →
      { table with entries := back slice } = after → TcpSlotFrame tcp slot table after := by
    rintro _ rfl same
    exact done id (fun _ => ⟨rfl, rfl, rfl, rfl⟩) same
  cases at_ : entries[connection.row]? with
  | none =>
    rw [at_] at ran
    exact plain (by unfold entriesUpdated; rw [at_]) (Library.ok_inj ran)
  | some entry =>
    rw [at_] at ran
    obtain ⟨own, _, ran⟩ := Library.bind_ok_inv ran
    have same : entries.set_opt connection.row (some entry) = entriesUpdated entries connection.row id := by
      unfold entriesUpdated; rw [at_]; rfl
    cases own with
    | false => exact plain same (Library.ok_inj ran)
    | true =>
      cases report with
      | Icmp _ _ _ =>
        obtain ⟨message, _, ran⟩ := Library.bind_ok_inv ran
        exact done (fun e => { e with icmp := some message }) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
          (by unfold entriesUpdated; rw [at_]; exact Library.ok_inj ran)
      | Abandoned _ =>
        obtain ⟨octets, _, ran⟩ := Library.bind_ok_inv ran
        exact done (fun e => { e with abandoned := octets }) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
          (by unfold entriesUpdated; rw [at_]; exact Library.ok_inj ran)
      | ClosedNormally | Aborted | Refused | UserTimeout | Closing | ExcessiveRetransmission | Urgent _ =>
        exact plain same (Library.ok_inj ran)

theorem tcpSockets_pull_one_frame (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {table after : TcpSocks} {now : U64} {more : Bool}
    (ran : sockets.tcp.TcpSockets.pull_one tcp table now = ok (more, after)) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.pull_one at ran
  obtain ⟨⟨pulled, host⟩, pull, ran⟩ := Library.bind_ok_inv ran
  have first : TcpSlotFrame tcp slot table { table with host := host } :=
    .of_host (tcpPull_kept laws slot pull) rfl rfl id id
  cases pulled with
  | Taken | Nothing => exact (Library.ok_pair_inj ran).2 ▸ first
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ => exact (Library.ok_pair_inj ran).2 ▸ first
    | Report _ =>
      obtain ⟨_, keep, ran⟩ := Library.bind_ok_inv ran
      exact (Library.ok_pair_inj ran).2 ▸ first.trans (tcpSockets_keep_report_frame law slot keep)

theorem tcpSockets_pull_reports_frame (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {table after : TcpSocks} {now : U64} {more : Bool}
    (ran : sockets.tcp.TcpSockets.pull_reports tcp table now = ok (more, after)) :
    TcpSlotFrame tcp slot table after := by
  have loop : ∀ a c : TcpSocks, sockets.tcp.TcpSockets.keep_reports_loop tcp a now = ok c →
      TcpSlotFrame tcp slot a c := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ a c, loop a = ok c → TcpSlotFrame tcp slot a c)
    · exact Loop.answers_admissible1 _
    · intro loop ih a c run
      obtain ⟨⟨more, middle⟩, one, run⟩ := Library.bind_ok_inv run
      have kept := tcpSockets_pull_one_frame laws law slot one
      cases more with
      | false => exact Library.ok_inj run ▸ kept
      | true => exact kept.trans (ih middle c run)
  unfold sockets.tcp.TcpSockets.pull_reports at ran
  obtain ⟨⟨more', middle⟩, one, ran⟩ := Library.bind_ok_inv ran
  have kept := tcpSockets_pull_one_frame laws law slot one
  cases more' with
  | false => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact kept
  | true =>
    obtain ⟨_, rest, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    exact kept.trans (loop _ _ rest)

/-! ### Settings -/

theorem tcpSockets_give_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {table after : TcpSocks} {connection}
    {setting} (ran : sockets.tcp.TcpSockets.give tcp table connection setting = ok after) :
    TcpSlotFrame tcp slot table after := by
  unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input at ran
  simp only [Std.bind_ok] at ran
  obtain ⟨⟨_, _⟩, called, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  exact .of_host (tcpHostCall_set laws slot called) rfl rfl id (fun _ => rfl)

theorem tcpSockets_give_changed_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {table after : TcpSocks}
    {connection} {old new} (ran : sockets.tcp.TcpSockets.give_changed tcp table connection old new = ok after) :
    TcpSlotFrame tcp slot table after := by
  have maybe : ∀ {a b : TcpSocks} {asked : Bool} {setting},
      (if asked then sockets.tcp.TcpSockets.give tcp a connection setting else ok a) = ok b →
      TcpSlotFrame tcp slot a b := by
    intro a b asked setting run
    cases asked with
    | true => exact tcpSockets_give_frame laws slot run
    | false => exact Library.ok_inj run ▸ .refl slot a
  unfold sockets.tcp.TcpSockets.give_changed at ran
  obtain ⟨same, _, ran⟩ := Library.bind_ok_inv ran
  cases same with
  | true => exact Library.ok_inj ran ▸ .refl slot table
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    unfold sockets.tcp.TcpSockets.give_each at ran
    obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
    simp only [counted, Std.bind_ok] at ran
    obtain ⟨_, one, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, two, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, three, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨hop, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, four, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, five, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨algorithm, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, six, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, seven, ran⟩ := Library.bind_ok_inv ran
    refine (maybe one).trans ((maybe two).trans ((maybe three).trans (TcpSlotFrame.trans ?_ ((maybe five).trans
      (TcpSlotFrame.trans ?_ ((maybe seven).trans ?_))))))
    · cases hop with
      | true => exact Library.ok_inj four ▸ .refl slot _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at four
        obtain ⟨_, _, four⟩ := Library.bind_ok_inv four
        exact tcpSockets_give_frame laws slot four
    · cases algorithm with
      | true => exact Library.ok_inj six ▸ .refl slot _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at six
        obtain ⟨_, _, six⟩ := Library.bind_ok_inv six
        exact tcpSockets_give_frame laws slot six
    · split at ran
      · obtain ⟨_, eight, ran⟩ := Library.bind_ok_inv ran
        exact (tcpSockets_give_frame laws slot eight).trans (tcpSockets_give_frame laws slot ran)
      · exact Library.ok_inj ran ▸ .refl slot _

end StackGlue.Poll
