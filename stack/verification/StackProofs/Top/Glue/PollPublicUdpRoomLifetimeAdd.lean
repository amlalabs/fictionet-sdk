import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan

/-! # `add` and the rooms of the other UDP sockets

The scan writes only entries no handle names: it frees leaving ones whose queue is
empty, and names a free one. Full or not, every room stands. -/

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
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- An entry no handle names may be written. What it holds then is no reservation, or
the one it held. -/
def UdpEntryAdded (before after : sockets.UdpEntry) : Prop :=
  after = before ∨ before.state ≠ .Named ∧
    (after.pending.len = core.num.Usize.MAX ∨ after.tag = before.tag ∧ after.pending = before.pending)

/-- What the scan of `add` does to the entries and the rows. Of a row only the deferral
mark is written. -/
structure UdpTableAdded (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  sizes : UdpSizesKept before after
  entries : ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) e, old.val[i]? = some e → ∃ e', new.val[i]? = some e' ∧ UdpEntryAdded e e'
  some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
    ∃ deferred, (rowsOf udp).row after.udp.rows i = ok (some { row with deferred := deferred })
  none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none

theorem UdpTableAdded.refl (table : UdpSocks) : UdpTableAdded udp table table :=
  ⟨⟨rfl, rfl⟩, fun old h => ⟨old, h, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩, fun _ row h => ⟨row.deferred, h⟩,
    fun _ h => h⟩

theorem UdpTableAdded.trans {a b c : UdpSocks} (first : UdpTableAdded udp a b) (second : UdpTableAdded udp b c) :
    UdpTableAdded udp a c := by
  refine ⟨⟨second.sizes.1.trans first.sizes.1, second.sizes.2.trans first.sizes.2⟩, fun old read => ?_,
    fun i row h => ?_, fun i h => second.none_ i (first.none_ i h)⟩
  · obtain ⟨mid, readMid, size, each⟩ := first.entries old read
    obtain ⟨new, readNew, size', each'⟩ := second.entries mid readMid
    refine ⟨new, readNew, size'.trans size, fun i e h => ?_⟩
    obtain ⟨e', h', one⟩ := each i e h
    obtain ⟨e'', h'', two⟩ := each' i e' h'
    refine ⟨e'', h'', ?_⟩
    rcases one with rfl | ⟨free, one⟩
    · exact two
    · refine .inr ⟨free, ?_⟩
      rcases two with rfl | ⟨_, two | ⟨tag, pending⟩⟩
      · exact one
      · exact .inl two
      · rcases one with one | ⟨tag', pending'⟩
        · exact .inl (by rw [pending]; exact one)
        · exact .inr ⟨tag.trans tag', pending.trans pending'⟩
  · obtain ⟨d, mid⟩ := first.some_ i row h
    obtain ⟨d', last⟩ := second.some_ i _ mid
    exact ⟨d', last⟩

/-- The same rows and one entry written, which no handle named. -/
private theorem added_of_write {before after : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry}
    {entry next : sockets.UdpEntry} (read : (entriesOf udp).as_ref before.entries = ok entries)
    (at_ : entries[slot]? = some entry)
    (readNew : (entriesOf udp).as_ref after.entries = ok (entries.set_opt slot (some next)))
    (added : UdpEntryAdded entry next) (sizes : UdpSizesKept before after)
    (some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
      ∃ deferred, (rowsOf udp).row after.udp.rows i = ok (some { row with deferred := deferred }))
    (none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none) :
    UdpTableAdded udp before after := by
  refine ⟨sizes, fun old h => ?_, some_, none_⟩
  obtain rfl := Library.ok_inj (read.symm.trans h)
  refine ⟨_, readNew, by simp [Slice.length, Slice.set_opt_val_eq], fun i e h => ?_⟩
  rw [Slice.set_opt_val_eq, udpList_set_opt]
  by_cases here : slot.val = i
  · subst here
    obtain rfl := Option.some.inj (at_.symm.trans h)
    exact ⟨next, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, added⟩
  · exact ⟨e, by rw [List.getElem?_set_ne here]; exact h, .inl rfl⟩

/-- Where there is no entry, `free_if_settled` does nothing. -/
theorem udpSockets_reclaim_no_entry {before after : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref before.entries = ok entries) (none_ : entries[slot]? = none)
    (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : after = before := by
  unfold sockets.udp.UdpSockets.free_if_settled sockets.udp.UdpSockets.leaving at ran
  simp only [read, Std.bind_ok, core.slice.Slice.get, none_, Bool.false_eq_true, ↓reduceIte] at ran
  exact (Library.ok_inj ran).symm

private theorem reclaim_added (rowsLaw : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {slot : Usize}
    (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : UdpTableAdded udp before after := by
  obtain ⟨entries, _, read, _, _⟩ := entriesLaw before.entries
  cases at_ : entries[slot]? with
  | none => rw [udpSockets_reclaim_no_entry read at_ ran]; exact .refl _
  | some entry =>
    obtain ⟨oldRow, readRow, branch⟩ := udpSockets_reclaim_exact rowsLaw entriesLaw read at_ ran
    cases branch with
    | kept _ same_ => rw [same_]; exact .refl _
    | freed leaving _ fields readNew _ rows =>
      refine added_of_write read at_ readNew (.inr ⟨by rw [leaving]; simp, .inr ⟨rfl, rfl⟩⟩)
        (by rw [fields]; exact ⟨rfl, rfl⟩) (fun i row h => ?_) fun i h => ?_
      · by_cases here : i = slot
        · subst here
          obtain rfl := Library.ok_inj (readRow.symm.trans h)
          exact ⟨false, (rows i).trans (ite_eq_left rfl)⟩
        · exact ⟨row.deferred, (rows i).trans ((ite_eq_right here).trans h)⟩
      · by_cases here : i = slot
        · subst here
          obtain rfl := Library.ok_inj (readRow.symm.trans h)
          exact (rows i).trans (ite_eq_left rfl)
        · exact (rows i).trans ((ite_eq_right here).trans h)

private theorem mint_added {before after : UdpSocks} {slot : Usize} {generation : U32} {tag : U64}
    (mint : UdpSlotMint udp before after slot generation tag) : UdpTableAdded udp before after := by
  obtain ⟨entries, entry, read, at_, free, _, _, readNew⟩ := mint.slots
  have rows : after.udp = before.udp := by
    have same_ := congrArg sockets.udp.UdpSockets.udp mint.fields
    exact same_
  refine added_of_write read at_ readNew (.inr ⟨by rw [free]; simp, .inl ?_⟩) (by rw [mint.fields]; exact ⟨rfl, rfl⟩)
    (fun _ row h => ⟨row.deferred, by rw [rows]; exact h⟩) fun _ h => by rw [rows]; exact h
  simp only [udpMintedEntry, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]

/-- Every scan, from any slot, with any answer. -/
theorem UdpAddScan.added (rowsLaw : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {capacity : Usize}
    {before after : UdpSocks} {at_ : Usize} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before at_ answer after) : UdpTableAdded udp before after := by
  induction scan with
  | end_ _ => exact .refl _
  | passed _ _ reclaim read fields _ ih =>
    refine (reclaim_added rowsLaw entriesLaw reclaim).trans (UdpTableAdded.trans ?_ ih)
    obtain ⟨entries, _, readMid, _, _, readNext⟩ := read
    have rows := congrArg sockets.udp.UdpSockets.udp fields
    refine ⟨by rw [fields]; exact ⟨rfl, rfl⟩, fun old h => ?_,
      fun _ row h => ⟨row.deferred, by rw [rows]; exact h⟩, fun _ h => by rw [rows]; exact h⟩
    obtain rfl := Library.ok_inj (readMid.symm.trans h)
    exact ⟨_, readNext, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩
  | unrepresentable _ _ reclaim _ mint _ ih =>
    exact (reclaim_added rowsLaw entriesLaw reclaim).trans ((mint_added mint).trans ih)
  | returned _ reclaim _ mint => exact (reclaim_added rowsLaw entriesLaw reclaim).trans (mint_added mint)

theorem udpSockets_add_added (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity)
    (ran : sockets.udp.UdpSockets.add udp before = ok (answer, after)) :
    UdpTableAdded udp before after ∧ UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨walk, occupied⟩ := udpSockets_add_native_exact storage.rows entriesLaw table ran
  exact ⟨walk.added storage.rows entriesLaw, occupied⟩

/-- A room stays through `add`, octets, place and all. -/
theorem UdpTableAdded.live {before after : UdpSocks} (added : UdpTableAdded udp before after)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (live : UdpRoomLive udp before handle slot row pending written) :
    ∃ next, UdpRowAged (memOf udp) row next ∧ UdpRoomLive udp after handle slot next pending written := by
  obtain ⟨entry, selected, isPending⟩ := live.stands.entry
  have named := selected.named table minted
  obtain ⟨old, read, here⟩ := selected.read
  obtain ⟨new, readNew, _, each⟩ := added.entries old read
  obtain ⟨entry', there, same_⟩ := each _ _ here
  obtain rfl : entry' = entry := same_.resolve_right fun h => h.1 named
  have lookup := selected.selected
  rw [udpRow_of_eq read, ← selected.row, here] at lookup
  have selected' : UdpSplitEntryAt udp after handle slot entry' :=
    ⟨by rw [udpRow_of_eq readNew, ← selected.row, there]; exact lookup, selected.row, ⟨new, readNew, there⟩,
      selected.tag⟩
  obtain ⟨deferred, readRow⟩ := added.some_ slot row live.stands.read
  exact ⟨{ row with deferred := deferred }, ⟨rfl, rfl, rfl, .refl _⟩, ⟨⟨entry', selected', isPending⟩, live.stands.active, live.stands.length,
    readRow, live.stands.bytes⟩, live.bound, live.home⟩

theorem UdpTableAdded.over (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    (added : UdpTableAdded udp before after) {handle : sockets.UdpHandle} (over : UdpRoomOver udp before handle) :
    UdpRoomOver udp after handle := by
  obtain ⟨old, _, read, _, _⟩ := entriesLaw before.entries
  obtain ⟨new, readNew, size, each⟩ := added.entries old read
  rw [udpRoomOver_iff read] at over
  rw [udpRoomOver_iff readNew]
  intro e' here tag
  have inside : handle.row.val < old.val.length := by
    have := (List.getElem?_eq_some_iff.1 here).1
    have size' : new.val.length = old.val.length := size
    omega
  obtain ⟨e, was⟩ : ∃ e, old.val[handle.row.val]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
  obtain ⟨e'', now, same_⟩ := each _ _ was
  obtain rfl := Option.some.inj (here.symm.trans now)
  rcases same_ with rfl | ⟨_, h | ⟨sameTag, pending⟩⟩
  · exact over _ was tag
  · exact h
  · rw [pending]; exact over _ was (sameTag.symm.trans tag)

theorem UdpTableAdded.reservations (entriesLaw : EntriesLaw udp) (rows : RowsLawful (rowsOf udp))
    {before after : UdpSocks} (added : UdpTableAdded udp before after) : UdpReservationsKept udp before after := by
  obtain ⟨old, _, read, _, _⟩ := entriesLaw before.entries
  obtain ⟨new, readNew, size, each⟩ := added.entries old read
  refine .of_reads read readNew (fun i e' here => ?_) fun i next here => ?_
  · have inside : i < old.val.length := by
      have := (List.getElem?_eq_some_iff.1 here).1
      have size' : new.val.length = old.val.length := size
      omega
    obtain ⟨e, was⟩ : ∃ e, old.val[i]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨e'', now, same_⟩ := each _ _ was
    obtain rfl := Option.some.inj (here.symm.trans now)
    rcases same_ with rfl | ⟨_, h | ⟨tag, pending⟩⟩
    · exact .inr ⟨_, was, rfl, rfl⟩
    · exact .inl h
    · exact .inr ⟨e, was, pending.symm, tag.symm⟩
  · obtain ⟨o, _, readOld, _⟩ := rows.1 before.udp.rows i
    cases o with
    | none => cases Library.ok_inj ((added.none_ i readOld).symm.trans here)
    | some row =>
      obtain ⟨_, readNext⟩ := added.some_ i row readOld
      obtain rfl := Option.some.inj (Library.ok_inj (readNext.symm.trans here))
      exact ⟨row, readOld, rfl⟩

end StackGlue.Poll
