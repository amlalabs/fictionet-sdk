import StackProofs.Top.Glue.PollNetTraceUdpSendSlice
import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import StackProofs.Top.Glue.PollPublicUdpGiveUpRoom

/-! # A UDP socket that is bound to nothing has nothing queued to send

`UdpUnboundIdle udp table`: a row with no port has an empty send queue, unless its entry is leaving. A close takes the
port, leaves the queue and marks the entry, and the entry is free for a new handle only once the queue is empty. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "entriesOf" udp => sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp
local notation "EntriesLaw" udp => SliceLawful
  (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp)
  (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} {handle : sockets.UdpHandle}

def UdpUnboundIdle (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) : Prop :=
  ∀ entries, (entriesOf udp).as_ref table.entries = ok entries → ∀ (slot : Usize) entry row,
    entries.val[slot.val]? = some entry → (udpRowsOf udp).row table.udp.rows slot = ok (some row) →
    row.port = 0#u16 → entry.state = .Leaving ∨ row.tx.len = 0#usize

/-- The row that `handle` names has a port. -/
def UdpHandleBound (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (handle : sockets.UdpHandle) :
    Prop :=
  ∀ slot row, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) →
    (udpRowsOf udp).row table.udp.rows slot = ok (some row) → row.port ≠ 0#u16

theorem UdpUnboundIdle.steady (idle : UdpUnboundIdle udp before) (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : EntriesLaw udp) (kept : UdpTableSteady udp before after) : UdpUnboundIdle udp after := by
  intro new readNew slot entry row here rowAt free
  obtain ⟨old, _, readOld, -⟩ := entriesLaw before.entries
  obtain ⟨_, readNew', size, each⟩ := kept.entries old readOld
  obtain rfl := Library.ok_inj (readNew.symm.trans readNew')
  have inside : slot.val < old.val.length := lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 size
  obtain ⟨_, here', steady⟩ := each _ _ (List.getElem?_eq_getElem inside)
  obtain rfl := Option.some.inj (here.symm.trans here')
  obtain ⟨oldRow, _, readRow, -⟩ := rows.1 before.udp.rows slot
  cases oldRow with
  | none => cases Library.ok_inj (rowAt.symm.trans (kept.none_ _ readRow))
  | some was =>
    obtain ⟨_, now, one⟩ := kept.some_ _ _ readRow
    cases Library.ok_inj (rowAt.symm.trans now)
    have unbound : was.port = 0#u16 := by_contra fun bound => bound ((one.bound bound).1.symm.trans free)
    refine (idle old readOld slot _ was (List.getElem?_eq_getElem inside) readRow unbound).imp (fun leaving => ?_)
      one.tx.empty
    rcases steady with same | ⟨named, -⟩
    · rw [same]; exact leaving
    · cases named.symm.trans leaving

/-- One entry and its row are written. -/
theorem UdpUnboundIdle.written (idle : UdpUnboundIdle udp before) {slot : Usize} {entry next : sockets.UdpEntry}
    (wrote : UdpSlotWritten udp slot entry next before after)
    (mine : ∀ row, (udpRowsOf udp).row after.udp.rows slot = ok (some row) → row.port = 0#u16 →
      next.state = .Leaving ∨ row.tx.len = 0#usize) : UdpUnboundIdle udp after := by
  obtain ⟨⟨old, new, readOld, readNew, _, value⟩, other⟩ := wrote
  intro entries read i e row here rowAt free
  obtain rfl := Library.ok_inj (readNew.symm.trans read)
  rw [value] at here
  by_cases same : i = slot
  · subst same
    rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp here).1)] at here
    exact Option.some.inj here ▸ mine row rowAt free
  · rw [List.getElem?_set_ne fun is => same (UScalar.eq_of_val_eq is.symm)] at here
    exact idle old readOld i e row here ((other i same).symm.trans rowAt) free

/-- One entry is written that stays in use, and no row. -/
theorem UdpUnboundIdle.entry (idle : UdpUnboundIdle udp before) {slot : Usize} {entry next : sockets.UdpEntry}
    (wrote : UdpSplitEntryWritten udp before.entries after.entries slot entry next) (state : next.state = entry.state)
    (rows : ∀ j, (udpRowsOf udp).row after.udp.rows j = (udpRowsOf udp).row before.udp.rows j) :
    UdpUnboundIdle udp after :=
  idle.written ⟨wrote, fun j _ => rows j⟩ fun row rowAt free => by
    obtain ⟨old, _, read, _, here, _⟩ := wrote
    rw [state]
    exact idle old read slot entry row here ((rows slot).symm.trans rowAt) free

/-- One entry is written, and its row has a port. -/
theorem UdpUnboundIdle.bound (idle : UdpUnboundIdle udp before) {slot : Usize} {entry next : sockets.UdpEntry}
    (wrote : UdpSlotWritten udp slot entry next before after) {row : Socket U P}
    (now : (udpRowsOf udp).row after.udp.rows slot = ok (some row)) (bound : row.port ≠ 0#u16) :
    UdpUnboundIdle udp after :=
  idle.written wrote fun _ rowAt free => by
    cases Library.ok_inj (now.symm.trans rowAt)
    exact (bound free).elim

theorem UdpUnboundIdle.sendSlice {im : IpMemory} (idle : UdpUnboundIdle udp before) (storage : UdpStorageLaws (memOf udp))
    (entriesLaw : EntriesLaw udp) {i : ifaceOn! lm im} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp lm.mem im.mem before i handle data to_ = ok (answer, after))
    (bound : answer = .Ok () → UdpHandleBound udp before handle) : UdpUnboundIdle udp after := by
  cases udpSockets_send_slice_gives_up storage entriesLaw ran with
  | invalidHandle _ same => rw [same]; exact idle
  | named selected entries rows =>
    cases answer with
    | Err _ => exact idle.entry entries rfl (udp_send_slice_refused_of_run storage entriesLaw ran).2.1.rowEq
    | Ok _ =>
      obtain ⟨_, _, _, _, _, _, input, _, wrote⟩ := udpSockets_send_slice_pushed storage entriesLaw ran
      cases Library.ok_inj (selected.selected.symm.trans input.rowOf)
      exact idle.bound ⟨entries, rows⟩ wrote.written fun free => bound rfl _ _ input.rowOf input.rowAt free

theorem UdpUnboundIdle.sendRoom (idle : UdpUnboundIdle udp before) {im : IpMemory}
    {st : stackOn! lm im} {len : Usize} {to_ : sockets.udp.UdpTo} {written : Slice U8}
    {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    (call : UdpSendRoomCall udp before st handle len to_ written answer after)
    (bound : ∀ given, answer = .Ok given → UdpHandleBound udp before handle) : UdpUnboundIdle udp after := by
  cases call with
  | invalidHandle | noRow => exact idle
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept =>
    intro entries read slot entry row here rowAt
    exact idle entries (by rw [← read, kept.frame]) slot entry row here ((kept.rows.rows slot).symm.trans rowAt)
  | room selected _ _ _ _ _ rows entries =>
    exact idle.bound ⟨entries, rows.other⟩ rows.wrote fun free => bound _ rfl _ _ selected.selected rows.read free

theorem UdpUnboundIdle.sendWritten (idle : UdpUnboundIdle udp before) {im : IpMemory}
    {st : stackOn! lm im} {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (call : UdpSendWrittenCall udp before st handle answer after)
    (bound : answer = .Ok () → UdpHandleBound udp before handle) : UdpUnboundIdle udp after := by
  cases call with
  | invalidHandle => exact idle
  | noRoom _ _ entries frame | noRow _ _ _ entries frame => exact idle.entry entries rfl fun _ => by rw [frame]
  | moved _ _ _ _ _ rows entries | refused _ _ _ _ _ rows entries => exact idle.entry entries rfl rows.rows
  | queued selected _ _ _ _ rows entries =>
    exact idle.bound ⟨entries, rows.other⟩ rows.wrote fun free => bound rfl _ _ selected.selected rows.read free

theorem UdpUnboundIdle.giveUpRoom (idle : UdpUnboundIdle udp before)
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpRoomGivenUp udp before after handle answer) :
    UdpUnboundIdle udp after := by
  cases call with
  | refused _ same => rw [same]; exact idle
  | gone _ written rest => exact idle.entry written rfl fun _ => by rw [rest]

private theorem set_written {slot : Usize} {entries : Slice sockets.UdpEntry} {entry next : sockets.UdpEntry}
    (read : (entriesOf udp).as_ref before.entries = ok entries) (here : entries[slot]? = some entry)
    (wrote : (entriesOf udp).as_ref after.entries = ok (entries.set_opt slot (some next))) :
    UdpSplitEntryWritten udp before.entries after.entries slot entry next :=
  ⟨entries, _, read, wrote, here, by rw [Slice.set_opt_val_eq, udpList_set_opt]⟩

private theorem UdpUnboundIdle.branch (idle : UdpUnboundIdle udp before) {slot : Usize}
    {entries : Slice sockets.UdpEntry} {entry : sockets.UdpEntry} {row : Option (Socket U P)}
    (read : (entriesOf udp).as_ref before.entries = ok entries) (here : entries[slot]? = some entry)
    (settled : UdpReclaimBranch udp before after slot entries entry row) : UdpUnboundIdle udp after := by
  cases settled with
  | kept _ same => rw [same]; exact idle
  | freed _ empty _ wrote _ rows =>
    refine idle.written ⟨set_written read here wrote, fun j other => (rows j).trans (ite_eq_right other)⟩
      fun now rowAt _ => .inr ?_
    rw [rows, ite_eq_left rfl] at rowAt
    cases row with
    | none => cases Library.ok_inj rowAt
    | some _ => cases Library.ok_inj rowAt; exact empty

theorem UdpUnboundIdle.close (idle : UdpUnboundIdle udp before) (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : EntriesLaw udp) {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (minted : handle.tag ≠ 0#u64) {answer : core.result.Result Unit sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.close udp before handle = ok (answer, after)) : UdpUnboundIdle udp after := by
  cases (udpSockets_close_native_exact rows entriesLaw table minted ran).1 with
  | refused _ same => rw [same]; exact idle
  | closed _ _ _ here marked settled =>
    have closing := idle.written
      ⟨set_written marked.priorEntries here marked.entriesRead,
        fun j other => (marked.rows j).trans (ite_eq_right other)⟩
      fun _ _ _ => .inl rfl
    exact closing.branch marked.entriesRead
      (slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp here).1) settled

private theorem UdpUnboundIdle.reclaim (idle : UdpUnboundIdle udp before) (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : EntriesLaw udp) {slot : Usize}
    (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : UdpUnboundIdle udp after := by
  obtain ⟨entries, _, read, -⟩ := entriesLaw before.entries
  cases here : entries[slot]? with
  | none => rw [udpSockets_reclaim_no_entry read here ran]; exact idle
  | some entry =>
    obtain ⟨_, _, branch⟩ := udpSockets_reclaim_exact rows entriesLaw read here ran
    exact idle.branch read here branch

private theorem UdpUnboundIdle.mint (idle : UdpUnboundIdle udp before) {slot : Usize} {generation : U32} {tag : U64}
    (mint : UdpSlotMint udp before after slot generation tag) : UdpUnboundIdle udp after := by
  obtain ⟨entries, entry, read, here, isFree, _, _, wrote⟩ := mint.slots
  have rows : after.udp = before.udp := by rw [mint.fields]
  refine idle.written ⟨set_written read here wrote, fun _ _ => by rw [rows]⟩ fun row rowAt free => .inr ?_
  rw [rows] at rowAt
  exact (idle entries read slot entry row here rowAt free).resolve_left (by simp [isFree])

private theorem UdpUnboundIdle.scan (idle : UdpUnboundIdle udp before) (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : EntriesLaw udp) {capacity start : Usize} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (walk : UdpAddScan udp capacity before start answer after) : UdpUnboundIdle udp after := by
  induction walk with
  | end_ _ => exact idle
  | passed _ _ reclaim read fields _ ih =>
    obtain ⟨entries, _, was, _, _, now⟩ := read
    refine ih fun one read slot entry row here rowAt => ?_
    rw [fields] at rowAt
    exact idle.reclaim rows entriesLaw reclaim one (was.trans (now.symm.trans read)) slot entry row here rowAt
  | unrepresentable _ _ reclaim _ mint _ ih => exact ih ((idle.reclaim rows entriesLaw reclaim).mint mint)
  | returned _ reclaim _ mint => exact (idle.reclaim rows entriesLaw reclaim).mint mint

private theorem UdpUnboundIdle.grown (idle : UdpUnboundIdle udp before) (rows : RowsLawful (udpRowsOf udp))
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) {more : Bool}
    (grown : UdpTableGrown udp before after more) : UdpUnboundIdle udp after := by
  intro entries read slot entry row here rowAt free
  obtain ⟨old, readOld, size, -⟩ := table.backing
  obtain ⟨_, now, is⟩ := grown.storage.entries old readOld
  cases Library.ok_inj (now.symm.trans read)
  have added := grown.added rows table.rowCount
  obtain ⟨was, _, readRow, -⟩ := rows.1 before.udp.rows slot
  cases was with
  | none =>
    rcases added.none_ slot readRow with none_ | ⟨_, _, now, fresh⟩
    · cases Library.ok_inj (rowAt.symm.trans none_)
    · cases Library.ok_inj (rowAt.symm.trans now); exact .inr fresh.idle.2
  | some was =>
    obtain ⟨_, now, one⟩ := added.some_ slot was readRow
    cases Library.ok_inj (rowAt.symm.trans now)
    obtain ⟨_, rfl⟩ := one.waiting
    have inside : slot.val < old.val.length := Nat.lt_of_lt_of_eq (udp_row_inside rows table.rowCount readRow) size.symm
    rw [is, List.getElem?_append_left inside] at here
    exact idle old readOld slot entry was here readRow free

theorem UdpUnboundIdle.add (idle : UdpUnboundIdle udp before) (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : EntriesLaw udp) {capacity more : Usize} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (add : UdpTableAdd udp capacity before more answer after) : UdpUnboundIdle udp after := by
  cases add with
  | free walk => exact idle.scan rows entriesLaw walk
  | full walk table kept => exact (idle.scan rows entriesLaw walk).grown rows table kept
  | made walk table grown _ _ last =>
    exact ((idle.scan rows entriesLaw walk).grown rows table grown).scan rows entriesLaw last

#print axioms UdpUnboundIdle.steady
#print axioms UdpUnboundIdle.sendSlice
#print axioms UdpUnboundIdle.sendRoom
#print axioms UdpUnboundIdle.sendWritten
#print axioms UdpUnboundIdle.close
#print axioms UdpUnboundIdle.add

end StackGlue.Poll
