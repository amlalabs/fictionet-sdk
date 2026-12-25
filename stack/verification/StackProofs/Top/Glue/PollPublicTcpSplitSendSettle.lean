import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicTcpReportReads
import CoreProofs.Lemmas.Loop.Admissible
import StackProofs.Effect.Sockets.TcpSweepLeaving

/-! # The sweep at the end of a poll leaves every room as it was

It keeps reports in the entries and frees the rows of sockets that left. The room,
its poll count and the tag are other fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- The room of every entry is what `left` makes of it, its poll count and the tag are the same. -/
def TcpEntriesRooms (tcp : sockets.TcpMemory TM TE B G C O) (left : Usize → Usize) (before after : TcpSocks) :
    Prop :=
  ∀ entries, (tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst).as_ref before.entries = ok entries →
    ∃ entries', (tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst).as_ref after.entries = ok entries' ∧
      entries'.length = entries.length ∧
      ∀ (i : Usize) (entry entry' : sockets.TcpEntry), entries[i]? = some entry → entries'[i]? = some entry' →
        entry'.room = left entry.room ∧ entry'.room_epoch = entry.room_epoch ∧ entry'.tag = entry.tag

/-- The room of every entry is the same in both tables, and so is the tag. -/
abbrev TcpEntriesRoomEq (tcp : sockets.TcpMemory TM TE B G C O) : TcpSocks → TcpSocks → Prop :=
  TcpEntriesRooms tcp id

/-- The entries' rooms, the poll count and the mark of a room given. -/
structure TcpRoomsKept (tcp : sockets.TcpMemory TM TE B G C O) (before after : TcpSocks) : Prop where
  epoch : after.epoch = before.epoch
  given : after.room_given = before.room_given
  entries : TcpEntriesRoomEq tcp before after

theorem TcpEntriesRooms.of_same {before after : TcpSocks} (same : after.entries = before.entries) :
    TcpEntriesRoomEq tcp before after := by
  intro entries read
  refine ⟨entries, same ▸ read, rfl, fun _ _ _ was now => ?_⟩
  obtain rfl := Option.some.inj (was.symm.trans now)
  exact ⟨rfl, rfl, rfl⟩

theorem TcpEntriesRooms.trans {left : Usize → Usize} {first second third : TcpSocks}
    (one : TcpEntriesRooms tcp left first second) (two : TcpEntriesRoomEq tcp second third) :
    TcpEntriesRooms tcp left first third := by
  intro entries read
  obtain ⟨middle, readMiddle, length, same⟩ := one entries read
  obtain ⟨last, readLast, length', same'⟩ := two middle readMiddle
  refine ⟨last, readLast, length'.trans length, fun i entry entry' was now => ?_⟩
  have inside : i.val < middle.val.length := by
    have := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries i).symm.trans was)).1
    have l : middle.val.length = entries.val.length := length
    omega
  have at_ : middle[i]? = some (middle.val[i.val]'inside) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem inside
  obtain ⟨a, b, c⟩ := same i entry _ was at_
  obtain ⟨a', b', c'⟩ := same' i _ entry' at_ now
  exact ⟨a'.trans a, b'.trans b, c'.trans c⟩

theorem TcpRoomsKept.trans {first second third : TcpSocks} (one : TcpRoomsKept tcp first second)
    (two : TcpRoomsKept tcp second third) : TcpRoomsKept tcp first third :=
  ⟨two.epoch.trans one.epoch, two.given.trans one.given, one.entries.trans two.entries⟩

/-- The slice an entry update writes back. -/
def entriesUpdated (entries : Slice sockets.TcpEntry) (slot : Usize)
    (f : sockets.TcpEntry → sockets.TcpEntry) : Slice sockets.TcpEntry :=
  match entries[slot]? with
  | none => entries.set_opt slot none
  | some entry => entries.set_opt slot (some (f entry))

/-- An update of one entry that keeps its room keeps every room. -/
theorem tcpEntries_update_rooms (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {f : sockets.TcpEntry → sockets.TcpEntry}
    (write : (EntriesMut).as_mut table.entries = ok (entries, back))
    (keep : ∀ e, (f e).room = e.room ∧ (f e).room_epoch = e.room_epoch ∧ (f e).tag = e.tag)
    (stored : after.entries = back (entriesUpdated entries slot f)) :
    TcpEntriesRoomEq tcp table after := by
  obtain ⟨_, _, read, write', kept⟩ := law table.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (write.symm.trans write')
  intro entries' read'
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have length : (entriesUpdated entries slot f).length = entries.length := by
    unfold entriesUpdated
    cases entries[slot]? <;> simp [Slice.length]
  refine ⟨_, by rw [stored]; exact kept _ length, length, fun i entry entry' was now => ?_⟩
  cases at_ : entries[slot]? with
  | none =>
    unfold entriesUpdated at now
    rw [at_, slice_set_opt_none_getElem?] at now
    obtain rfl := Option.some.inj (was.symm.trans now)
    exact ⟨rfl, rfl, rfl⟩
  | some held =>
    unfold entriesUpdated at now
    rw [at_] at now
    by_cases here : i = slot
    · subst here
      have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val entries i).symm.trans was)).1
      obtain rfl := Option.some.inj (at_.symm.trans was)
      obtain rfl := Option.some.inj ((slice_set_opt_some_getElem?_self entries i (f held) inside).symm.trans now)
      exact keep held
    · have other := slice_set_opt_some_getElem?_ne entries slot i (f held) (Ne.symm here)
      obtain rfl := Option.some.inj (was.symm.trans (other.symm.trans now))
      exact ⟨rfl, rfl, rfl⟩

theorem tcpSockets_keep_report_rooms (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {connection} {report} (ran : sockets.tcp.TcpSockets.keep_report tcp table connection report = ok after) :
    TcpRoomsKept tcp table after := by
  unfold sockets.tcp.TcpSockets.keep_report at ran
  obtain ⟨⟨entries, back⟩, write, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at ran
  have done : ∀ f : sockets.TcpEntry → sockets.TcpEntry,
      (∀ e, (f e).room = e.room ∧ (f e).room_epoch = e.room_epoch ∧ (f e).tag = e.tag) →
      { table with entries := back (entriesUpdated entries connection.row f) } = after →
      TcpRoomsKept tcp table after := by
    rintro f keep rfl
    exact ⟨rfl, rfl, tcpEntries_update_rooms law write keep rfl⟩
  have plain : ∀ {slice}, slice = entriesUpdated entries connection.row id →
      { table with entries := back slice } = after → TcpRoomsKept tcp table after := by
    rintro _ rfl same
    exact done id (fun _ => ⟨rfl, rfl, rfl⟩) same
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
      simp only [↓reduceIte] at ran
      cases report with
      | Icmp _ _ _ =>
        obtain ⟨message, _, ran⟩ := Library.bind_ok_inv ran
        refine done (fun e => { e with icmp := some message }) (fun _ => ⟨rfl, rfl, rfl⟩) ?_
        rw [← Library.ok_inj ran]
        unfold entriesUpdated
        rw [at_]
      | Abandoned _ =>
        obtain ⟨octets, _, ran⟩ := Library.bind_ok_inv ran
        refine done (fun e => { e with abandoned := octets }) (fun _ => ⟨rfl, rfl, rfl⟩) ?_
        rw [← Library.ok_inj ran]
        unfold entriesUpdated
        rw [at_]
      | ClosedNormally | Aborted | Refused | UserTimeout | Closing | ExcessiveRetransmission | Urgent _ =>
        exact plain same (Library.ok_inj ran)

theorem tcpSockets_pull_one_rooms (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {now : U64} {more : Bool} (ran : sockets.tcp.TcpSockets.pull_one tcp table now = ok (more, after)) :
    TcpRoomsKept tcp table after := by
  unfold sockets.tcp.TcpSockets.pull_one at ran
  obtain ⟨⟨pulled, host⟩, _, ran⟩ := Library.bind_ok_inv ran
  have same : ∀ {t : TcpSocks}, { table with host := host } = t → TcpRoomsKept tcp table t := by
    rintro _ rfl
    exact ⟨rfl, rfl, .of_same rfl⟩
  cases pulled with
  | Taken | Nothing => exact same (Library.ok_pair_inj ran).2
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ => exact same (Library.ok_pair_inj ran).2
    | Report _ =>
      obtain ⟨_, kept, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
      exact (same rfl).trans (tcpSockets_keep_report_rooms law kept)

theorem tcpSockets_pull_reports_rooms (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {now : U64} {more : Bool} (ran : sockets.tcp.TcpSockets.pull_reports tcp table now = ok (more, after)) :
    TcpRoomsKept tcp table after := by
  have loop : ∀ a c : TcpSocks, sockets.tcp.TcpSockets.keep_reports_loop tcp a now = ok c →
      TcpRoomsKept tcp a c := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ a c, loop a = ok c → TcpRoomsKept tcp a c)
    · exact Loop.answers_admissible1 _
    · intro loop ih a c run
      obtain ⟨⟨more, middle⟩, one, run⟩ := Library.bind_ok_inv run
      have kept := tcpSockets_pull_one_rooms law one
      cases more with
      | false => obtain rfl := Library.ok_inj run; exact kept
      | true => exact kept.trans (ih middle c run)
  unfold sockets.tcp.TcpSockets.pull_reports at ran
  obtain ⟨⟨more', middle⟩, one, ran⟩ := Library.bind_ok_inv ran
  have kept := tcpSockets_pull_one_rooms law one
  cases more' with
  | false => obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran; exact kept
  | true =>
    obtain ⟨_, rest, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    exact kept.trans (loop _ _ rest)

/-- The walk over the places keeps every room. -/
theorem tcpSwept_rooms (law : SliceLawful EntriesRef EntriesMut) {rows at_ : Usize} {table after : TcpSocks}
    (walk : StackEffect.Swept tcp rows at_ table after) : TcpRoomsKept tcp table after := by
  induction walk with
  | over _ => exact ⟨rfl, rfl, .of_same rfl⟩
  | stays _ _ _ _ ih => exact ih
  | owes _ _ _ _ _ ih =>
    refine TcpRoomsKept.trans ?_ ih
    exact ⟨rfl, rfl, .of_same rfl⟩
  | @frees slot _ _ es _ _ _ _ _ _ _ lent _ ih =>
    refine TcpRoomsKept.trans ?_ ih
    refine ⟨rfl, rfl, ?_⟩
    refine tcpEntries_update_rooms law lent (slot := slot)
      (f := fun e => { e with state := .Free }) (fun _ => ⟨rfl, rfl, rfl⟩) ?_
    unfold entriesUpdated
    cases es[slot]? <;> rfl

/-- The sweep of the sockets that are leaving keeps every room. -/
theorem tcpSockets_settle_pending_rooms (law : SliceLawful EntriesRef EntriesMut) {table after : TcpSocks}
    {told : Bool} (ran : sockets.tcp.TcpSockets.settle_pending tcp table = ok (told, after)) :
    TcpRoomsKept tcp table after := by
  obtain ⟨_, _, sweep, _, ends⟩ := StackEffect.tcpSockets_settle_pending_iff.mp ran
  obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  have kept := (tcpSockets_pull_reports_rooms law pull).trans (tcpSwept_rooms law walk)
  rcases ends with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨kept.epoch, kept.given, fun entries read => kept.entries entries read⟩

end StackGlue.Poll
