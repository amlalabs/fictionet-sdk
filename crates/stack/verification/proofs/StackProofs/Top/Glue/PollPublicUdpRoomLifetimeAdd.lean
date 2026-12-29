import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicUdpTableAdd

/-! # `add` and the rooms of the other UDP sockets

It writes only entries no handle names: it frees leaving ones whose queue is empty, and names a free one, or the
one of a row it makes. Full or not, every room stands. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerTop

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

/-- Of a row only the deferral mark is written, and only when its send queue is empty. -/
def UdpRowAdded (row next : Socket U P) : Prop :=
  next = row ∨ row.tx.len = 0#usize ∧ next = { row with waiting := 0#usize }

theorem UdpRowAdded.waiting {row next : Socket U P} (one : UdpRowAdded row next) :
    ∃ waiting, next = { row with waiting := waiting } := by
  rcases one with rfl | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩

/-- What `add` does to the entries and the rows. Only when the table grew, `more`, there may be a row where there was
none. It is unbound, and its queues have the sizes the table keeps. -/
structure UdpTableAdded (udp : sockets.UdpMemory UM UE U P Rows Addr) (more : Bool) (before after : UdpSocks) :
    Prop where
  layer : after.udp = { before.udp with rows := after.udp.rows }
  sizes : UdpSizesKept before after
  entries : ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧
      (∀ (i : Nat) e, old.val[i]? = some e → ∃ e', new.val[i]? = some e' ∧ UdpEntryAdded e e') ∧
      ∀ (i : Nat) e', old.val[i]? = none → new.val[i]? = some e' → e'.pending.len = core.num.Usize.MAX
  some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
    ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpRowAdded row next
  none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none ∨
    more = true ∧ ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧
      UdpLayerSim.UnboundRow (memOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (memOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        { sockets := 1#usize, entries := before.queue_entries, payload_bytes := before.queue_bytes } next

theorem UdpTableAdded.refl (table : UdpSocks) : UdpTableAdded udp false table table :=
  ⟨rfl, ⟨rfl, rfl⟩, fun old h => ⟨old, h, fun _ e h => ⟨e, h, .inl rfl⟩, fun _ _ none_ some_ => nomatch none_.symm.trans some_⟩,
    fun _ row h => ⟨row, h, .inl rfl⟩, fun _ h => .inl h⟩

theorem UdpEntryAdded.trans {a b c : sockets.UdpEntry} (one : UdpEntryAdded a b) (two : UdpEntryAdded b c) :
    UdpEntryAdded a c := by
  rcases one with rfl | ⟨free, one⟩
  · exact two
  refine .inr ⟨free, ?_⟩
  rcases two with rfl | ⟨_, two | ⟨tag, pending⟩⟩
  · exact one
  · exact .inl two
  · rcases one with one | ⟨tag', pending'⟩
    · exact .inl (by rw [pending]; exact one)
    · exact .inr ⟨tag.trans tag', pending.trans pending'⟩

theorem UdpRowAdded.trans {a b c : Socket U P} (one : UdpRowAdded a b) (two : UdpRowAdded b c) : UdpRowAdded a c := by
  rcases one with rfl | ⟨empty, rfl⟩
  · exact two
  · rcases two with rfl | ⟨_, rfl⟩ <;> exact .inr ⟨empty, rfl⟩

theorem UdpTableAdded.trans {a b c : UdpSocks} {m n : Bool} (first : UdpTableAdded udp m a b)
    (second : UdpTableAdded udp n b c) : UdpTableAdded udp (m || n) a c := by
  refine ⟨second.layer.trans (by rw [first.layer]), ⟨second.sizes.1.trans first.sizes.1, second.sizes.2.trans first.sizes.2⟩,
    fun old read => ?_, fun i row h => ?_, fun i h => ?_⟩
  · obtain ⟨mid, readMid, each, fresh⟩ := first.entries old read
    obtain ⟨new, readNew, each', fresh'⟩ := second.entries mid readMid
    refine ⟨new, readNew, fun i e h => ?_, fun i e'' none_ some_ => ?_⟩
    · obtain ⟨e', h', one⟩ := each i e h
      obtain ⟨e'', h'', two⟩ := each' i e' h'
      exact ⟨e'', h'', one.trans two⟩
    · cases was : mid.val[i]? with
      | none => exact fresh' i e'' was some_
      | some e' =>
        obtain ⟨_, now, one⟩ := each' i e' was
        cases some_.symm.trans now
        rcases one with rfl | ⟨_, spent | ⟨_, same⟩⟩
        · exact fresh i _ none_ was
        · exact spent
        · rw [same]; exact fresh i _ none_ was
  · obtain ⟨_, mid, one⟩ := first.some_ i row h
    obtain ⟨next, last, two⟩ := second.some_ i _ mid
    exact ⟨next, last, one.trans two⟩
  · rcases first.none_ i h with mid | ⟨rfl, next, mid, fresh⟩
    · rw [← first.sizes.1, ← first.sizes.2]
      exact (second.none_ i mid).imp_right fun ⟨grew, new⟩ => ⟨by simp [grew], new⟩
    · obtain ⟨last, now, one⟩ := second.some_ i _ mid
      have same : last = next := one.elim id fun ⟨_, is⟩ => is.trans (by rw [fresh.unbound])
      exact .inr ⟨rfl, next, same ▸ now, fresh⟩

/-- One entry written, which no handle named, and no new row. -/
private theorem added_of_write {before after : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry}
    {entry next : sockets.UdpEntry} (read : (entriesOf udp).as_ref before.entries = ok entries)
    (at_ : entries[slot]? = some entry)
    (readNew : (entriesOf udp).as_ref after.entries = ok (entries.set_opt slot (some next)))
    (added : UdpEntryAdded entry next) (layer : after.udp = { before.udp with rows := after.udp.rows })
    (sizes : UdpSizesKept before after)
    (some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
      ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpRowAdded row next)
    (none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none) :
    UdpTableAdded udp false before after := by
  refine ⟨layer, sizes, fun old h => ?_, some_, fun i h => .inl (none_ i h)⟩
  obtain rfl := Library.ok_inj (read.symm.trans h)
  refine ⟨_, readNew, fun i e h => ?_, fun i _ none_ some_ => ?_⟩ <;>
    rw [Slice.set_opt_val_eq, udpList_set_opt] at *
  · by_cases here : slot.val = i
    · subst here
      obtain rfl := Option.some.inj (at_.symm.trans h)
      exact ⟨next, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, added⟩
    · exact ⟨e, by rw [List.getElem?_set_ne here]; exact h, .inl rfl⟩
  · have inside := (List.getElem?_eq_some_iff.1 some_).1
    rw [List.length_set] at inside
    exact absurd inside (Nat.not_lt.mpr (List.getElem?_eq_none_iff.1 none_))

/-- Where there is no entry, `free_if_settled` does nothing. -/
theorem udpSockets_reclaim_no_entry {before after : UdpSocks} {slot : Usize} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref before.entries = ok entries) (none_ : entries[slot]? = none)
    (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : after = before := by
  unfold sockets.udp.UdpSockets.free_if_settled sockets.udp.UdpSockets.leaving at ran
  simp only [read, Std.bind_ok, core.slice.Slice.get, none_, Bool.false_eq_true, ↓reduceIte] at ran
  exact (Library.ok_inj ran).symm

private theorem reclaim_added (rowsLaw : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {slot : Usize}
    (ran : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : UdpTableAdded udp false before after := by
  obtain ⟨entries, _, read, _, _⟩ := entriesLaw before.entries
  cases at_ : entries[slot]? with
  | none => rw [udpSockets_reclaim_no_entry read at_ ran]; exact .refl _
  | some entry =>
    obtain ⟨oldRow, readRow, branch⟩ := udpSockets_reclaim_exact rowsLaw entriesLaw read at_ ran
    cases branch with
    | kept _ same_ => rw [same_]; exact .refl _
    | freed leaving empty fields readNew _ rows =>
      refine added_of_write read at_ readNew (.inr ⟨by rw [leaving]; simp, .inr ⟨rfl, rfl⟩⟩)
        (congrArg sockets.udp.UdpSockets.udp fields) (by rw [fields]; exact ⟨rfl, rfl⟩) (fun i row h => ?_) fun i h => ?_
      · by_cases here : i = slot
        · subst here
          obtain rfl := Library.ok_inj (readRow.symm.trans h)
          exact ⟨_, (rows i).trans (ite_eq_left rfl), .inr ⟨empty, rfl⟩⟩
        · exact ⟨row, (rows i).trans ((ite_eq_right here).trans h), .inl rfl⟩
      · by_cases here : i = slot
        · subst here
          obtain rfl := Library.ok_inj (readRow.symm.trans h)
          exact (rows i).trans (ite_eq_left rfl)
        · exact (rows i).trans ((ite_eq_right here).trans h)

private theorem mint_added {before after : UdpSocks} {slot : Usize} {generation : U32} {tag : U64}
    (mint : UdpSlotMint udp before after slot generation tag) : UdpTableAdded udp false before after := by
  obtain ⟨entries, entry, read, at_, free, _, _, readNew⟩ := mint.slots
  have rows : after.udp = before.udp := by
    have same_ := congrArg sockets.udp.UdpSockets.udp mint.fields
    exact same_
  refine added_of_write read at_ readNew (.inr ⟨by rw [free]; simp, .inl ?_⟩) (by rw [rows]) (by rw [mint.fields]; exact ⟨rfl, rfl⟩)
    (fun _ row h => ⟨row, by rw [rows]; exact h, .inl rfl⟩) fun _ h => by rw [rows]; exact h
  simp only [udpMintedEntry, sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]

/-- Every scan, from any slot, with any answer. -/
theorem UdpAddScan.added (rowsLaw : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {capacity : Usize}
    {before after : UdpSocks} {at_ : Usize} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before at_ answer after) : UdpTableAdded udp false before after := by
  induction scan with
  | end_ _ => exact .refl _
  | passed _ _ reclaim read fields _ ih =>
    refine (reclaim_added rowsLaw entriesLaw reclaim).trans (UdpTableAdded.trans (m := false) ?_ ih)
    obtain ⟨entries, _, readMid, _, _, readNext⟩ := read
    have rows := congrArg sockets.udp.UdpSockets.udp fields
    refine ⟨by rw [rows], by rw [fields]; exact ⟨rfl, rfl⟩, fun old h => ?_, fun _ row h => ⟨row, by rw [rows]; exact h, .inl rfl⟩,
      fun _ h => .inl (by rw [rows]; exact h)⟩
    obtain rfl := Library.ok_inj (readMid.symm.trans h)
    exact ⟨_, readNext, fun _ e h => ⟨e, h, .inl rfl⟩, fun _ _ none_ some_ => nomatch none_.symm.trans some_⟩
  | unrepresentable _ _ reclaim _ mint _ ih =>
    exact (reclaim_added rowsLaw entriesLaw reclaim).trans ((mint_added mint).trans ih)
  | returned _ reclaim _ mint => exact (reclaim_added rowsLaw entriesLaw reclaim).trans (mint_added mint)

theorem UdpTableGrown.added (rowsLaw : RowsLawful (rowsOf udp)) {before after : UdpSocks}
    {more : Bool} (grown : UdpTableGrown udp before after more) {capacity : Usize}
    (counted : (rowsOf udp).count before.udp.rows = ok capacity) : UdpTableAdded udp more before after := by
  obtain ⟨added, length, rows, fresh⟩ := grown.storage.rows
  obtain ⟨_, _, _, reads⟩ := rows capacity counted
  have beyond : ∀ i : Usize, ¬ i.val < capacity.val → (rowsOf udp).row before.udp.rows i = ok none :=
    fun i past => rowsLaw.2.2.1 _ _ i counted (by omega)
  refine ⟨congrArg sockets.udp.UdpSockets.udp grown.fields, by rw [grown.fields]; exact ⟨rfl, rfl⟩, fun old read => ?_,
    fun i row read => ⟨row, ?_, .inl rfl⟩, fun i none_ => ?_⟩
  · obtain ⟨new, now, is⟩ := grown.storage.entries old read
    refine ⟨new, now, fun i e at_ => ⟨e, ?_, .inl rfl⟩, fun i e' none_ some_ => ?_⟩
    · rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.1 at_).1]; exact at_
    · rw [is, List.getElem?_append_right (List.getElem?_eq_none_iff.1 none_), List.getElem?_replicate] at some_
      split at some_
      · cases some_; simp only [sockets.UdpEntry.EMPTY, sockets.udp.Pending.NONE]
      · cases some_
  · rw [reads]
    split
    · exact read
    · next past => cases Library.ok_inj ((beyond i past).symm.trans read)
  · rw [reads]
    split
    · exact .inl none_
    · cases new : added[i.val - capacity.val]? with
      | none => exact .inl rfl
      | some next =>
        have mem := List.mem_of_getElem? new
        have grew : more = true := by
          cases more
          · cases List.eq_nil_of_length_eq_zero length; cases mem
          · rfl
        exact .inr ⟨grew, next, rfl, fresh next mem⟩

/-- What the whole of `add` does. -/
theorem UdpTableAdd.added (rowsLaw : RowsLawful (rowsOf udp)) (entriesLaw : EntriesLaw udp) {capacity larger : Usize}
    {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (add : UdpTableAdd udp capacity before larger answer after) : ∃ more, UdpTableAdded udp more before after := by
  cases add with
  | free scan => exact ⟨_, scan.added rowsLaw entriesLaw⟩
  | full scan table same =>
    exact ⟨_, (scan.added rowsLaw entriesLaw).trans (same.added rowsLaw table.rowCount)⟩
  | made scan table grown _ _ last =>
    exact ⟨_, (scan.added rowsLaw entriesLaw).trans
      ((grown.added rowsLaw table.rowCount).trans (last.added rowsLaw entriesLaw))⟩

/-- A room stays through `add`, octets, place and all. -/
theorem UdpTableAdded.live {before after : UdpSocks} {more : Bool} (added : UdpTableAdded udp more before after)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64)
    (live : UdpRoomLive udp before handle slot row pending written) :
    ∃ next, UdpRowAged (memOf udp) row next ∧ UdpRoomLive udp after handle slot next pending written := by
  obtain ⟨entry, selected, isPending⟩ := live.stands.entry
  have named := selected.named table minted
  obtain ⟨old, read, here⟩ := selected.read
  obtain ⟨new, readNew, each, -⟩ := added.entries old read
  obtain ⟨entry', there, same_⟩ := each _ _ here
  obtain rfl : entry' = entry := same_.resolve_right fun h => h.1 named
  have lookup := selected.selected
  rw [udpRow_of_eq read, ← selected.row, here] at lookup
  have selected' : UdpSplitEntryAt udp after handle slot entry' :=
    ⟨by rw [udpRow_of_eq readNew, ← selected.row, there]; exact lookup, selected.row, ⟨new, readNew, there⟩,
      selected.tag⟩
  obtain ⟨_, readRow, one⟩ := added.some_ slot row live.stands.read
  obtain ⟨waiting, rfl⟩ := one.waiting
  exact ⟨{ row with waiting := waiting }, ⟨rfl, rfl, rfl, .refl _⟩, ⟨⟨entry', selected', isPending⟩, live.stands.active, live.stands.length,
    readRow, live.stands.bytes⟩, live.bound, live.home⟩

end StackGlue.Poll
