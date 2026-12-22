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
    ∃ slot row loc check place, udpSplitEnds udp before row to_ len = ok (.Ok (loc, to_.remote.address, check)) ∧
      UdpRoomStands udp after handle slot row
        ⟨loc, to_.remote.address, to_.remote.port, check, place, len⟩ written := by
  cases call with
  | room selected found _ _ shown filled rows entries frame =>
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
octets `written`, or the queue would put it elsewhere now and it is lost. -/
theorem UdpRoomStands.written_call {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (stands : UdpRoomStands udp before handle slot row pending written)
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (answer, after)) :
    (answer = .Ok () ∧ ∃ entry tx octets, UdpSplitEntryAt udp before handle slot entry ∧ entry.pending = pending ∧
      UdpSplitRowWritten udp before.udp.rows after.udp.rows slot row { row with tx := tx } ∧
      UdpQueueAppended (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst row.tx tx (udpSplitMeta row entry) ∧
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref tx.payload = ok octets ∧
      UdpQueue.octetsOf octets.val (udpSplitMeta row entry) = written.val) ∨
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
    exact .inr ⟨rfl, rows, _, placed, elsewhere⟩
  | queued sel _ _ _ appended rows =>
    obtain ⟨rfl, rfl⟩ := selected.unique sel
    obtain rfl := Option.some.inj (Library.ok_inj (stands.read.symm.trans rows.read))
    obtain ⟨octets, read, _, bytes⟩ := stands.bytes
    refine .inl ⟨rfl, _, _, octets, selected, isPending, rows, appended, ?_, ?_⟩
    · rw [appended.queue]; exact read
    · rw [← bytes, ← isPending]; rfl

/-- While the queue still puts a datagram of that length there, `send_written` takes it. -/
theorem UdpRoomStands.commits {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending}
    {written : Slice U8} {es : List Meta} {met : Slice Meta} {octets : Slice U8}
    (stands : UdpRoomStands udp before handle slot row pending written)
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met octets)
    (placed : udpSplitPlace udp row pending.len = ok (some pending.place)) :
    ∃ after, sockets.udp_calls.UdpSockets.send_written udp before handle = ok (.Ok (), after) := by
  obtain ⟨entry, selected, rfl⟩ := stands.entry
  obtain ⟨tx, reserved⟩ := udpQueue_reserve_of_view storage.metas view placed entry.pending.local
    entry.pending.remote entry.pending.port
    (.Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode)
  exact udpSockets_send_written_of_reserve storage entriesLaw selected stands.active stands.read placed reserved

/-- `send_room` gives a run whenever the addresses and the size are taken and the queue
has one, whatever was refused or reserved before. -/
theorem udpSockets_send_room_of_fits {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before : UdpSocks}
    {handle : sockets.UdpHandle} {slot place len : Usize} {row : Socket U P} {to_ : sockets.udp.UdpTo}
    {ends : addresses.Address × addresses.Address × SourceCheck} {es : List Meta} {met : Slice Meta}
    {octets : Slice U8} (read : (rowsOf udp).row before.udp.rows slot = ok (some row))
    (view : UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met octets) {RS MS : Std.Usize}
    {st : fictionet_stack.Stack RS MS} {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
    (found : udpSendEnds udp before st entry.df_mode row to_ len = ok (.Ok ends))
    (held : ends.2.2 = .Unspecified ∨ udpStackHolds st ends.1 = true)
    (placed : udpSplitPlace udp row len = ok (some place)) :
    ∃ first back, sockets.udp_calls.UdpSockets.send_room udp before st handle len to_ = ok (.Ok first, back) := by
  obtain ⟨es', entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : es'[slot]? = some entry := at_
  obtain ⟨limits, limitsAt, found⟩ := Library.bind_ok_inv found
  obtain ⟨o, rowBack, readRow, mutRow⟩ := storage.rows.1 before.udp.rows slot
  obtain rfl := Library.ok_inj (read.symm.trans readRow)
  obtain ⟨old, octetsBack, readOld, mutOld, _⟩ := storage.payload row.tx.payload
  obtain rfl := Library.ok_inj (view.hpay.symm.trans readOld)
  have fits := (udpPlace_placement view placed).fits
  obtain ⟨last, hlast, valLast⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := len)
    (by have := view.fitsP; omega))
  obtain ⟨first, put_, hfirst, _⟩ := UdpLayerRfc.range_mut_spec
    ({ start := place, «end» := last } : core.ops.range.Range Usize) octets
    (by show place.val ≤ last.val; omega) (by show last.val ≤ octets.length; omega)
  obtain ⟨loc, rem, check⟩ := ends
  unfold sockets.udp_calls.UdpSockets.send_room
  rcases held.imp_right unheld_of_udpStackHolds with unspecified | kept
  · obtain rfl : check = .Unspecified := unspecified
    simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, limitsAt, mutRow, uncurry_apply_pair, found,
      ↓reduceIte, placed, mutEs, core.slice.Slice.get_mut, here,
      hlast, mutOld, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hfirst]
    exact ⟨_, _, rfl⟩
  · cases check <;>
    simp only [selected.selected, Std.bind_ok, readEs, core.slice.Slice.get, limitsAt, mutRow, uncurry_apply_pair, found,
      kept, Bool.false_eq_true, ↓reduceIte, placed, mutEs, core.slice.Slice.get_mut, here,
      hlast, mutOld, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hfirst] <;>
    exact ⟨_, _, rfl⟩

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
    ∃ after tx entry loc check place met' octets',
      sockets.udp_calls.UdpSockets.send_written udp (back (.Ok written)) handle = ok (.Ok (), after) ∧
      udpSplitEnds udp before row to_ len = ok (.Ok (loc, to_.remote.address, check)) ∧
      UdpSplitEntryAt udp before handle slot entry ∧
      (rowsOf udp).row after.udp.rows slot = ok (some { row with tx := tx }) ∧
      (∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j) ∧
      UdpQueue.View (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx
        (es ++ [UdpBuild.queueMeta loc to_.remote.address to_.remote.port place len
          (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)]) met' octets' ∧
      (∀ e ∈ es, UdpQueue.octetsOf octets'.val e = UdpQueue.octetsOf octets.val e) ∧
      udpRunAt octets'.val place.val len.val = written.val := by
  have call := udpSockets_send_room_call storage entriesLaw ran written (fun _ h => by cases h; exact length)
  change UdpSendRoomCall udp before st handle len to_ written (.Ok first) (back (.Ok written)) at call
  obtain ⟨_, _, _, _, _, _, stands⟩ := call.stands length count
  generalize back (.Ok written) = mid at call stands ⊢
  cases call with
  | @room _ slot' entry row' tx loc check place _ old selected found placed readOld shown filled rows entries =>
    obtain rfl : slot' = slot :=
      core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans named))
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans rows.read))
    have now := entries.selects selected rfl
    obtain ⟨e, sel, isPending⟩ := stands.entry
    obtain ⟨hslot, rfl⟩ := now.unique sel
    subst hslot
    obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans stands.read))
    have size : written.length = len.val := length.trans shown.2
    obtain ⟨pay', view', keeps⟩ := filled.keeps size view placed
    have placed' : udpSplitPlace udp { row with tx := tx } len = ok (some place) :=
      (filled.place len).trans placed
    obtain ⟨tx', reserved⟩ := udpQueue_reserve_of_view storage.metas view' placed' loc to_.remote.address
      to_.remote.port (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode)
    obtain ⟨after, ran'⟩ := udpSockets_send_written_of_reserve storage entriesLaw now count rows.wrote placed' reserved
    have appended := udpQueue_reserve_appended storage.metas reserved
    obtain ⟨met', view''⟩ := appended.view view' placed'
    cases udpSockets_send_written_call storage entriesLaw ran' with
    | queued sel' _ _ ran'' _ rows' =>
      obtain ⟨rfl, rfl⟩ := now.unique sel'
      obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans rows'.read))
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (reserved.symm.trans ran''))
      refine ⟨after, _, entry, loc, check, place, met', pay', ran', udpSendEnds_taken found, selected, rows'.wrote,
        fun j h => (rows'.other j h).trans (rows.other j h), view'', keeps, ?_⟩
      have := (filled.inside view'.hpay).2
      rw [size] at this
      exact this

end StackGlue.Poll
