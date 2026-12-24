import StackProofs.Top.Glue.PollPublicUdpSplitSendSlice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # The split calls among others, in any order

A datagram `send_written` queues is the one the last accepted `send_room` of that
socket reserved, with the octets its caller left, whatever calls came before, between
or after. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- At place `slot` the entry with the tag `tag` has the reservation `pending`. -/
def UdpReservedAt (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (slot : Usize) (tag : U64)
    (pending : sockets.udp.Pending) : Prop :=
  pending.len ≠ core.num.Usize.MAX ∧ ∃ entries entry, (entriesOf udp).as_ref table.entries = ok entries ∧
    entries.val[slot.val]? = some entry ∧ entry.tag = tag ∧ entry.pending = pending

/-- Wherever the row's octets are read, the run of `pending` holds `octets`. -/
def UdpRunHolds (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (slot : Usize)
    (pending : sockets.udp.Pending) (octets : List U8) : Prop :=
  ∀ row pay, (rowsOf udp).row table.udp.rows slot = ok (some row) →
    (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok pay →
    udpRunAt pay.val pending.place.val pending.len.val = octets

/-- A step that makes no reservation: each one after it was there before it, under the
same tag, and its run holds the same octets. A poll, a read, a bind, a change of
options, a close and an added socket are such steps. -/
def UdpReservationsKept (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop :=
  ∀ slot tag pending, UdpReservedAt udp after slot tag pending →
    UdpReservedAt udp before slot tag pending ∧
      ∀ octets, UdpRunHolds udp before slot pending octets → UdpRunHolds udp after slot pending octets

/-- One literal call on the sockets, or a step that makes no reservation. -/
inductive UdpSplitStep (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop
  | room (handle : sockets.UdpHandle) (len : Usize) (to_ : sockets.udp.UdpTo)
      (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError)
      (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks) (written : Slice U8)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (answer, back))
      (length : ∀ first, answer = .Ok first → written.length = first.length)
      (returned : after = back (udpRoomReturned answer written))
  | written (handle : sockets.UdpHandle) (answer : core.result.Result Unit sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after))
  | slice (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo)
      (answer : core.result.Result Unit sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (answer, after))
  | other (kept : UdpReservationsKept udp before after)

inductive UdpSplitRun (udp : sockets.UdpMemory UM UE U P Rows Addr) (start : UdpSocks) : UdpSocks → Prop
  | nil : UdpSplitRun udp start start
  | step {mid after : UdpSocks} (run : UdpSplitRun udp start mid) (next : UdpSplitStep udp mid after) :
      UdpSplitRun udp start after

/-- The accepted call in the run from `start` to `table` that made the reservation
`pending`: its socket, its arguments, what native code found for them then, and the
octets left in its run. -/
structure UdpReservedBy (udp : sockets.UdpMemory UM UE U P Rows Addr) (start table : UdpSocks) (slot : Usize)
    (tag : U64) (pending : sockets.udp.Pending) (written : Slice U8) : Prop where
  call : ∃ (before after : UdpSocks) (handle : sockets.UdpHandle) (row : Socket U P) (loc : addresses.Address)
      (check : SourceCheck) (first : Slice U8) (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks)
      (RS MS : Std.Usize) (st : fictionet_stack.Stack RS MS),
    UdpSplitRun udp start before ∧
    sockets.udp_calls.UdpSockets.send_room udp before st handle pending.len pending.to = ok (.Ok first, back) ∧
    after = back (.Ok written) ∧ UdpSplitRun udp after table ∧ handle.tag = tag ∧ handle.row.val = slot.val ∧
    (rowsOf udp).row before.udp.rows slot = ok (some row) ∧
    udpSplitEnds udp before st row pending.to pending.len =
      ok (.Ok (loc, pending.to.remote.address, check)) ∧
    udpSplitPlace udp row pending.len = ok (some pending.place)
  length : written.length = pending.len.val
  holds : UdpRunHolds udp table slot pending written.val

theorem UdpReservationsKept.refl (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) :
    UdpReservationsKept udp table table := fun _ _ _ here => ⟨here, fun _ h => h⟩

/-- The same entries and rows that read the same. -/
theorem UdpRoomRefused.kept {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    (refused : UdpRoomRefused udp before after) : UdpReservationsKept udp before after := by
  have same_ : after.entries = before.entries := by rw [refused.frame]
  intro slot tag pending here
  refine ⟨⟨here.1, by rw [← same_]; exact here.2⟩, fun octets holds row pay read => ?_⟩
  exact holds row pay ((refused.rows.rows slot).symm.trans read)

/-- A write that leaves no reservation on its place, and no other row changed. -/
theorem UdpSplitEntryWritten.kept {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {slot : Usize} {entry next : sockets.UdpEntry}
    (written : UdpSplitEntryWritten udp before.entries after.entries slot entry next)
    (none_ : next.pending.len = core.num.Usize.MAX)
    (rows : ∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j) :
    UdpReservationsKept udp before after := by
  obtain ⟨old, new, readOld, readNew, at0, isNew⟩ := written
  intro s tag pending ⟨active, entries, e, read, at_, isTag, isPending⟩
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  have other : s ≠ slot := by
    rintro rfl
    rw [isNew, List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1] at at_
    obtain rfl := Option.some.inj at_
    exact active (isPending ▸ none_)
  rw [isNew, List.getElem?_set_ne (fun h => other (UScalar.eq_of_val_eq h.symm))] at at_
  exact ⟨⟨active, old, e, readOld, at_, isTag, isPending⟩,
    fun octets holds row pay here => holds row pay ((rows s other).symm.trans here)⟩

/-- Neither `send_written` nor `send_slice` makes a reservation. -/
theorem UdpSendWrittenCall.kept {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (call : UdpSendWrittenCall udp before st handle answer after) : UdpReservationsKept udp before after := by
  have none_ : ∀ entry, (udpEntryReserved entry sockets.udp.Pending.NONE).pending.len = core.num.Usize.MAX := by
    intro entry; simp only [udpEntryReserved, sockets.udp.Pending.NONE]
  cases call with
  | invalidHandle => exact .refl udp _
  | noRoom _ _ entries frame | noRow _ _ _ entries frame =>
    exact entries.kept (none_ _) fun _ _ => by rw [frame]
  | moved _ _ _ _ _ rows entries | refused _ _ _ _ _ rows entries => exact entries.kept (none_ _) fun j _ => rows.rows j
  | queued _ _ _ _ _ rows entries => exact entries.kept (none_ _) rows.other

theorem UdpSendSliceGivesUp.kept {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} (call : UdpSendSliceGivesUp udp before handle after) :
    UdpReservationsKept udp before after := by
  cases call with
  | invalidHandle _ same_ => rw [same_]; exact .refl udp _
  | named _ entries rows => exact entries.kept rfl rows

/-- After an accepted `send_room` each reservation is the call's own, or was there. -/
theorem udpSockets_send_room_reserved {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {first written : Slice U8}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Ok first, back))
    (length : written.length = first.length) (returned : after = back (.Ok written)) {slot : Usize} {tag : U64}
    {pending : sockets.udp.Pending} (here : UdpReservedAt udp after slot tag pending) :
    UdpReservedBy udp before after slot tag pending written ∨ UdpReservedAt udp before slot tag pending ∧
      ∀ octets, UdpRunHolds udp before slot pending octets → UdpRunHolds udp after slot pending octets := by
  have call : UdpSendRoomCall udp before st handle len to_ written (.Ok first) after := by
    rw [returned]
    exact udpSockets_send_room_call storage entriesLaw ran written (fun _ h => by cases h; exact length)
  cases call with
  | @room _ at_ entry row tx loc check place _ old selected found placed readOld shown filled rows entries =>
    obtain ⟨active, es, e, read, atE, isTag, isPending⟩ := here
    obtain ⟨old', new, readEs, readNew, at0, isNew⟩ := entries
    obtain rfl := Library.ok_inj (readNew.symm.trans read)
    by_cases same_ : slot = at_
    · subst same_
      rw [isNew, List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1] at atE
      obtain rfl := Option.some.inj atE
      subst isPending
      have size : written.length = len.val := length.trans shown.2
      refine .inl ⟨⟨before, after, handle, row, loc, check, first, back, _, _, st, .nil, ran, returned, .nil,
        selected.tag.symm.trans isTag, selected.row.symm, rows.read, udpSendEnds_taken found, placed⟩,
        size, ?_⟩
      intro row' pay readRow readPay
      obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans readRow))
      have inside := (filled.inside readPay).2
      rw [size] at inside
      exact inside
    · rw [isNew, List.getElem?_set_ne (fun h => same_ (UScalar.eq_of_val_eq h.symm))] at atE
      exact .inr ⟨⟨active, old', e, readEs, atE, isTag, isPending⟩, fun octets holds row' pay readRow =>
        holds row' pay ((rows.other slot same_).symm.trans readRow)⟩

theorem UdpSplitRun.trans {udp : sockets.UdpMemory UM UE U P Rows Addr} {a b c : UdpSocks}
    (first : UdpSplitRun udp a b) (second : UdpSplitRun udp b c) : UdpSplitRun udp a c := by
  induction second with
  | nil => exact first
  | step _ next ih => exact .step ih next

/-- Every reservation there is was there at the start, with the octets its run holds, or
an accepted `send_room` of the run made it. -/
theorem UdpSplitRun.reserved {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start table : UdpSocks}
    (run : UdpSplitRun udp start table) {slot : Usize} {tag : U64} {pending : sockets.udp.Pending}
    (reserved : UdpReservedAt udp table slot tag pending) :
    (UdpReservedAt udp start slot tag pending ∧
      ∀ octets, UdpRunHolds udp start slot pending octets → UdpRunHolds udp table slot pending octets) ∨
    ∃ written, UdpReservedBy udp start table slot tag pending written := by
  induction run with
  | nil => exact .inl ⟨reserved, fun _ h => h⟩
  | @step mid after run next ih =>
    have lift_ : (UdpReservedAt udp mid slot tag pending ∧
        ∀ octets, UdpRunHolds udp mid slot pending octets → UdpRunHolds udp after slot pending octets) →
        (UdpReservedAt udp start slot tag pending ∧
          ∀ octets, UdpRunHolds udp start slot pending octets → UdpRunHolds udp after slot pending octets) ∨
        ∃ written, UdpReservedBy udp start after slot tag pending written := by
      rintro ⟨there, keeps⟩
      rcases ih there with ⟨began, holds⟩ | ⟨written, made⟩
      · exact .inl ⟨began, fun octets h => keeps _ (holds _ h)⟩
      · obtain ⟨before, after', handle, row, loc, check, first, back, RS', MS', st', r1, ran, returned, r2, rest⟩ := made.call
        exact .inr ⟨written, ⟨before, after', handle, row, loc, check, first, back, RS', MS', st', r1, ran, returned,
          r2.step next, rest⟩,
          made.length, keeps _ made.holds⟩
    cases next with
    | written handle answer ran =>
      exact lift_ ((udpSockets_send_written_call storage entriesLaw ran).kept _ _ _ reserved)
    | slice handle data to_ answer ran =>
      exact lift_ ((udpSockets_send_slice_gives_up storage entriesLaw ran).kept _ _ _ reserved)
    | other kept => exact lift_ (kept _ _ _ reserved)
    | room handle len to_ answer back written ran length returned =>
      cases answer with
      | Err why =>
        have call := udpSockets_send_room_call storage entriesLaw ran written length
        rw [← returned] at call
        exact lift_ (call.refused.kept _ _ _ reserved)
      | Ok first =>
        rcases udpSockets_send_room_reserved storage entriesLaw ran (length _ rfl) returned reserved with made | there
        · obtain ⟨before, after', handle', row, loc, check, first', back', RS', MS', st', r1, ran', returned', r2, rest⟩ :=
            made.call
          exact .inr ⟨written, ⟨before, after', handle', row, loc, check, first', back', RS', MS', st', run.trans r1, ran',
            returned', r2, rest⟩, made.length, made.holds⟩
        · exact lift_ there

/-- A run that starts with no reservation, as a new table does: what `send_written`
queues is the datagram of an accepted `send_room` in the run, with the octets left in
its run, behind every datagram of its row. Its source and its check are the ones native
code finds then, and the host holds that source then unless the interface is to pick it. -/
theorem UdpSplitRun.queued {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start table after : UdpSocks}
    (run : UdpSplitRun udp start table) (none_ : ∀ slot tag pending, ¬ UdpReservedAt udp start slot tag pending)
    {handle : sockets.UdpHandle}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Ok (), after)) :
    ∃ slot entry row tx written octets loc check, UdpSplitEntryAt udp table handle slot entry ∧
      UdpReservedBy udp start table slot handle.tag entry.pending written ∧
      UdpSplitRowWritten udp table.udp.rows after.udp.rows slot row { row with tx := tx } ∧
      UdpQueueAppended (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx (udpSplitMeta row entry loc check) ∧
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok octets ∧
      UdpQueue.octetsOf octets.val (udpSplitMeta row entry loc check) = written.val ∧
      udpSendEnds udp table st entry.df_mode row entry.pending.to entry.pending.len =
        ok (.Ok (loc, entry.pending.to.remote.address, check)) ∧
      (check = .Unspecified ∨ udpStackHolds st loc = true) := by
  cases udpSockets_send_written_call storage entriesLaw ran with
  | @queued _ slot entry row tx loc check selected active _ _ appended rows _ _ found held =>
    obtain ⟨es, read, at_⟩ := selected.read
    rcases run.reserved storage entriesLaw ⟨active, es, entry, read, at_, selected.tag, rfl⟩ with ⟨began, _⟩ | ⟨written, made⟩
    · exact absurd began (none_ _ _ _)
    · obtain ⟨octets, _, readOctets, _⟩ := storage.payload row.tx.payload
      exact ⟨slot, entry, row, tx, written, octets, loc, check, selected, made, rows, appended,
        readOctets, made.holds row octets rows.read readOctets, found, held⟩

end StackGlue.Poll
