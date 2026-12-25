import StackProofs.Top.Glue.PollPublicUdpSplitSendRoom
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten

/-! # From a reservation to its datagram

`UdpRoomStands` is what one accepted `send_room` leaves for a later `send_written`,
whatever calls come between the two, as long as they keep it. -/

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

/-- `handle` has the reservation `pending` on its row `row`, and the run holds
`written`. -/
structure UdpRoomStands (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks)
    (handle : sockets.UdpHandle) (slot : Usize) (row : Socket U P) (pending : sockets.udp.Pending)
    (written : Slice U8) : Prop where
  entry : ∃ entry, UdpSplitEntryAt udp table handle slot entry ∧ entry.pending = pending
  active : pending.len ≠ core.num.Usize.MAX
  length : written.length = pending.len.val
  read : (rowsOf udp).row table.udp.rows slot = ok (some row)
  bytes : ∃ octets, (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok octets ∧
    pending.place.val + pending.len.val ≤ octets.length ∧
    udpRunAt octets.val pending.place.val pending.len.val = written.val

/-- An accepted `send_room`, its run filled with `written`, leaves the reservation. Only
a length of `usize::MAX` is not one: it is the mark for none. -/
theorem UdpSendRoomCall.stands {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {len : Usize} {to_ : sockets.udp.UdpTo} {written first : Slice U8}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (call : UdpSendRoomCall udp before st handle len to_ written (.Ok first) after)
    (length : written.length = first.length) (count : len ≠ core.num.Usize.MAX) :
    ∃ slot row loc check place, udpSplitEnds udp before st row to_ len = ok (.Ok (loc, to_.remote.address, check)) ∧
      UdpRoomStands udp after handle slot row ⟨to_, place, len, udpFromZero check⟩ written := by
  cases call with
  | room selected found _ _ shown filled rows entries =>
    obtain ⟨old, new, _, readNew, _, _⟩ := filled.bytes
    obtain ⟨fits, inside⟩ := filled.inside readNew
    have size : written.length = len.val := length.trans shown.2
    rw [size] at fits inside
    exact ⟨_, _, _, _, _, (udpSplitEnds_tx _).trans (udpSendEnds_taken found), ⟨⟨_, entries.selects selected rfl, rfl⟩, count, size, rows.wrote,
      ⟨new, readNew, fits, inside⟩⟩⟩

/-- A refused `send_room` of any socket keeps it. -/
theorem UdpRoomStands.after_refused {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} (stands : UdpRoomStands udp before handle slot row pending written)
    (refused : UdpRoomRefused udp before after) : UdpRoomStands udp after handle slot row pending written := by
  obtain ⟨entry, selected, isPending⟩ := stands.entry
  obtain ⟨es, read, at_⟩ := selected.read
  have same_ : after.entries = before.entries := by rw [refused.frame]
  have named : sockets.udp.UdpSockets.row_of udp after handle = ok (.Ok slot) := by
    have ran := selected.selected
    rw [udpRow_of_eq read] at ran
    rw [udpRow_of_eq (by rw [same_]; exact read)]
    exact ran
  exact ⟨⟨entry, ⟨named, selected.row, ⟨es, by rw [same_]; exact read, at_⟩, selected.tag⟩, isPending⟩,
    stands.active, stands.length, (refused.rows.rows slot).trans stands.read, stands.bytes⟩

/-- Writes to another place of the entries and to another row keep it. -/
theorem UdpRoomStands.after_other {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot at_ : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {entry next : sockets.UdpEntry}
    (stands : UdpRoomStands udp before handle slot row pending written) (other : slot ≠ at_)
    (entries : UdpSplitEntryWritten udp before.entries after.entries at_ entry next)
    (rows : (rowsOf udp).row after.udp.rows slot = (rowsOf udp).row before.udp.rows slot) :
    UdpRoomStands udp after handle slot row pending written := by
  obtain ⟨e, selected, isPending⟩ := stands.entry
  exact ⟨⟨e, entries.selects_other selected other, isPending⟩, stands.active, stands.length,
    rows.trans stands.read, stands.bytes⟩

/-- What `send_written` does with it: the datagram is queued last in its row, with the
octets `written` and the source found now; or native code refuses it now, as it would a
`send_slice` to the same place; or the queue would put it elsewhere now. It is lost then. -/
theorem UdpRoomStands.written_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (stands : UdpRoomStands udp before handle slot row pending written)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (answer, after)) :
    (answer = .Ok () ∧ ∃ entry tx octets loc check, UdpSplitEntryAt udp before handle slot entry ∧ entry.pending = pending ∧
      UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx } ∧
      UdpQueueAppended (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx tx (udpSplitMeta row entry loc check) ∧
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref row.tx.payload = ok octets ∧
      UdpQueue.octetsOf octets.val (udpSplitMeta row entry loc check) = written.val ∧
      udpSendEnds udp before st entry.df_mode row pending.to pending.len =
        ok (.Ok (loc, pending.to.remote.address, check)) ∧
      udpSourceRefused st row.bootstrap (loc, pending.to.remote.address, check) = ok false) ∨
    (UdpSplitRowsSame udp before.udp.rows after.udp.rows ∧
      udpSplitPlace udp row pending.len = ok (some pending.place) ∧
      ∃ entry why, UdpSplitEntryAt udp before handle slot entry ∧ answer = .Err why ∧
        UdpEndsNow udp before st slot entry.df_mode pending.to pending.len (.Err why)) ∨
    (answer = .Err .InvalidCount ∧ UdpSplitRowsSame udp before.udp.rows after.udp.rows ∧
      ∃ now, udpSplitPlace udp row pending.len = ok now ∧ now ≠ some pending.place) := by
  obtain ⟨entry, selected, isPending⟩ := stands.entry
  cases udpSockets_send_written_call storage entriesLaw ran with
  | invalidHandle refused => rw [selected.selected] at refused; cases Library.ok_inj refused
  | noRoom sel none_ =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    exact absurd (isPending ▸ none_) stands.active
  | noRow sel _ missing =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    rw [stands.read] at missing; cases Library.ok_inj missing
  | moved sel _ read placed elsewhere rows =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (stands.read.symm.trans read))
    rw [isPending] at placed elsewhere
    exact .inr (.inr ⟨rfl, rows, _, placed, elsewhere⟩)
  | refused sel _ read placed now rows =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (stands.read.symm.trans read))
    rw [isPending] at placed now
    exact .inr (.inl ⟨rows, placed, _, _, selected, rfl, now⟩)
  | queued sel _ _ _ appended rows _ _ found goes =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (stands.read.symm.trans rows.read))
    obtain ⟨octets, read, _, bytes⟩ := stands.bytes
    refine .inl ⟨rfl, _, _, octets, _, _, selected, isPending, rows, appended, read, ?_, isPending ▸ found, isPending ▸ goes⟩
    rw [← bytes, ← isPending]; rfl

/-- While the queue still puts a datagram of that length there and native code judges the
datagram good, `send_written` takes it. -/
theorem UdpRoomStands.commits {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {es : List Meta} {met : Slice Meta} {octets : Slice U8}
    (stands : UdpRoomStands udp before handle slot row pending written)
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met octets)
    (placed : udpSplitPlace udp row pending.len = ok (some pending.place))
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    {ends : addresses.Address × addresses.Address × SourceCheck}
    (now : UdpEndsNow udp before st slot entry.df_mode pending.to pending.len (.Ok ends)) :
    ∃ after, sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (.Ok (), after) := by
  obtain ⟨_, held, rfl⟩ := stands.entry
  obtain ⟨-, rfl⟩ := held.unique selected
  obtain ⟨loc, rem, check⟩ := ends
  obtain ⟨tx, reserved⟩ := udpQueue_reserve_of_view storage.metas storage.payload view placed loc rem entry.pending.to.remote.port
    (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)
  exact udpSockets_send_written_of_reserve storage entriesLaw selected stands.active stands.read placed now reserved

/-- A handle whose row is past the table, or whose tag the entry there does not have,
as after a close or when the row was named again: both calls answer `InvalidHandle`
and leave the same table. -/
theorem udpSplit_invalidHandle {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {handle : sockets.UdpHandle} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref table.entries = ok entries)
    (other : ∀ entry, entries.val[handle.row.val]? = some entry → entry.tag ≠ handle.tag) :
    (∀ {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS) len to_, ∃ back, sockets.udp_calls.UdpSockets.send_room udp table st handle len to_ =
      ok (.Err .InvalidHandle, back) ∧ ∀ returned, back returned = table) ∧
    ∀ {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS),
      sockets.udp_calls.UdpSockets.send_written udp table st handle = ok (.Err .InvalidHandle, table) := by
  have refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) := by
    rw [udpRow_of_eq read]
    cases h : entries.val[handle.row.val]? with
    | none => rfl
    | some entry => dsimp only; rw [ite_eq_right (other entry h)]
  exact ⟨fun _ _ _ => udpSockets_send_room_of_stale refused, fun _ => udpSockets_send_written_of_stale refused⟩

/-- The two calls with nothing between them. The row held `es` and holds `es` and then
the caller's datagram. Every earlier datagram keeps its octets. -/
theorem udpSockets_send_room_then_written {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot len : Usize} {row : Socket U P} {to_ : sockets.udp.UdpTo}
    {es : List Meta} {met : Slice Meta} {octets first written : Slice U8}
    {back : core.result.Result (Slice U8) sockets.udp.UdpSendError → UdpSocks}
    (named : sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot))
    (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met octets)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Ok first, back))
    (length : written.length = first.length) (count : len ≠ core.num.Usize.MAX) :
    ∃ after tx entry loc check place waited met' octets',
      sockets.udp_calls.UdpSockets.send_written udp (back (.Ok written)) st handle = ok (.Ok (), after) ∧
      udpSplitEnds udp before st row to_ len = ok (.Ok (loc, to_.remote.address, check)) ∧
      UdpSplitEntryAt udp before handle slot entry ∧
      (rowsOf udp).row after.udp.rows slot = ok (some { row with tx := tx }) ∧
      (∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j) ∧
      UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx
        (waited ++ [UdpBuild.queueMeta loc to_.remote.address to_.remote.port place len
          (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)]) met' octets' ∧
      waited.map (UdpLayerTop.waitingOf octets'.val) = es.map (UdpLayerTop.waitingOf octets.val) ∧
      udpRunAt octets'.val place.val len.val = written.val := by
  have call := udpSockets_send_room_call storage entriesLaw ran written (fun _ h => by cases h; exact length)
  change UdpSendRoomCall udp before st handle len to_ written (.Ok first) (back (.Ok written)) at call
  obtain ⟨_, _, _, _, _, _, stands⟩ := call.stands length count
  generalize back (.Ok written) = mid at call stands ⊢
  cases call with
  | @room _ slot' entry row' tx loc check place _ old selected found placed readOld shown filled rows entries frame goes =>
    obtain rfl : slot' = slot :=
      core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans named))
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans rows.read))
    have now := entries.selects selected rfl
    obtain ⟨e, sel, isPending⟩ := stands.entry
    obtain ⟨hslot, rfl⟩ := now.unique sel
    obtain rfl := hslot.symm
    obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans stands.read))
    have size : written.length = len.val := length.trans shown.2
    obtain ⟨pay', view', keeps⟩ := filled.keeps size view placed
    have placed' : udpSplitPlace udp { row with tx := tx } len = ok (some place) :=
      (filled.place len).trans placed
    obtain ⟨tx', reserved⟩ := udpQueue_reserve_of_view storage.metas storage.payload view' placed' loc to_.remote.address
      to_.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)
    have judged : UdpEndsNow udp mid st slot' entry.df_mode to_ len (.Ok (loc, to_.remote.address, check)) :=
      .taken rows.wrote (by rw [frame]; exact (udpSendEnds_tx before _ _ st _ row tx to_ len).trans found) goes
    obtain ⟨after, ran'⟩ :=
      udpSockets_send_written_of_reserve storage entriesLaw now count rows.wrote placed' judged reserved
    have appended := udpQueue_reserve_appended storage.metas storage.payload reserved
    obtain ⟨waited, met', pay₂, view'', _, kept, same_⟩ := appended.view view'
    cases udpSockets_send_written_call storage entriesLaw ran' with
    | queued sel' _ _ ran'' _ rows' _ _ found' =>
      obtain ⟨rfl, rfl⟩ := now.unique sel'
      obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans rows'.read))
      cases judged with
      | taken read' found'' =>
        obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans read'))
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj (Library.ok_inj (found'.symm.trans found'')))
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (reserved.symm.trans ran''))
        refine ⟨after, _, entry, _, _, place, waited, met', pay₂, ran', udpSendEnds_taken found, selected, rows'.wrote,
          fun j h => (rows'.other j h).trans (rows.other j h), view'',
          kept.trans (UdpLayerTop.waiting_same keeps), ?_⟩
        have := (filled.inside view'.hpay).2
        rw [size] at this
        exact same_.trans this

end StackGlue.Poll
