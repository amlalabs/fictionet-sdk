import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.PollPublicUdpSplitSendOthers
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyWrite

/-! # What keeps a UDP room, and what keeps a handle without one

Two frames cover every public call. `UdpTableSteady` is a call that takes no room from
anyone: a poll, a bind, a read, a setting. `UdpSlotWritten` is a call that writes one
entry and at most its row. -/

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

/-- An entry that kept its reservation: the same, or one a handle names with the same
tag, generation and reservation. -/
def UdpEntrySteady (before after : sockets.UdpEntry) : Prop :=
  after = before ∨ before.state = .Named ∧ after.state = .Named ∧ after.tag = before.tag ∧
    after.generation = before.generation ∧ after.pending = before.pending

/-- A row whose send queue aged. A bound one keeps its binding. -/
structure UdpRowSteady (mem : memory.Memory UM U P Rows Addr) (before after : Socket U P) : Prop where
  tx : UdpTxAged mem before.tx after.tx
  bound : before.port ≠ 0#u16 → after.port = before.port ∧ after.address = before.address ∧ after.remote = before.remote

structure UdpTableSteady (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  set : after.set = before.set
  count : after.count = before.count
  sizes : UdpSizesKept before after
  entries : ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) e, old.val[i]? = some e → ∃ e', new.val[i]? = some e' ∧ UdpEntrySteady e e'
  rowCount : (rowsOf udp).count after.udp.rows = (rowsOf udp).count before.udp.rows
  some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
    ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpRowSteady (memOf udp) row next
  none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none
  /-- A bound row under a place taken from 0.0.0.0 keeps the permission. -/
  permit : ∀ old (i : Usize) e row next, (entriesOf udp).as_ref before.entries = ok old → old.val[i.val]? = some e →
    e.pending.len ≠ core.num.Usize.MAX → e.pending.bootstrap = true →
    (rowsOf udp).row before.udp.rows i = ok (some row) → row.port ≠ 0#u16 → row.bootstrap = .Acquiring →
    (rowsOf udp).row after.udp.rows i = ok (some next) → next.bootstrap = .Acquiring

theorem UdpTxAged.payload {mem : memory.Memory UM U P Rows Addr} {q q' : Queue U P} (aged : UdpTxAged mem q q') :
    q'.payload = q.payload := by
  induction aged with
  | refl => rfl
  | popped _ ran ih => exact (udpQueue_pop_payload ran).trans ih
  | reread _ read ih => rw [read.queue]; exact ih

/-- An empty send queue stays empty. -/
theorem UdpTxAged.empty {mem : memory.Memory UM U P Rows Addr} {q q' : Queue U P} (aged : UdpTxAged mem q q')
    (empty : q.len = 0#usize) : q'.len = 0#usize := by
  induction aged with
  | refl => exact empty
  | @popped mid next _ ran ih =>
    have : udpTxPop mem mid = ok mid := by simp [udpTxPop, Queue.pop, ih]
    obtain rfl := Library.ok_inj (this.symm.trans ran)
    exact ih
  | reread _ read ih => rw [read.queue]; exact ih

theorem UdpEntryAged.steady {before after : sockets.UdpEntry} (aged : UdpEntryAged before after) :
    UdpEntrySteady before after := by
  rcases aged with h | ⟨named, _, rfl⟩
  · exact .inl h
  · exact .inr ⟨named, named, rfl, rfl, rfl⟩

theorem UdpRowsAged.permitted {mem : memory.Memory UM U P Rows Addr} {before after : Rows}
    (aged : UdpRowsAged mem before after) {i : Usize} {row next : Socket U P}
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row))
    (held : row.bootstrap = .Acquiring)
    (now : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some next)) :
    next.bootstrap = .Acquiring := by
  obtain ⟨_, read, held'⟩ := aged.permit i row was held
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans now))
  exact held'

theorem UdpTableAged.steady {before after : UdpSocks} (aged : UdpTableAged udp before after) :
    UdpTableSteady udp before after := by
  refine ⟨aged.set, aged.count, aged.sizes, fun old read => ?_, aged.rows.count, fun i row h => ?_, aged.rows.none_,
    fun _ _ _ _ _ _ _ _ _ was _ held now => aged.rows.permitted was held now⟩
  · obtain ⟨new, readNew, size, each⟩ := aged.entries old read
    exact ⟨new, readNew, size, fun i e h => (each i e h).imp fun _ h => ⟨h.1, h.2.steady⟩⟩
  · obtain ⟨next, read, a⟩ := aged.rows.some_ i row h
    exact ⟨next, read, a.tx, fun _ => ⟨a.port, a.address, a.remote⟩⟩

theorem UdpTableSteady.refl (table : UdpSocks) : UdpTableSteady udp table table := (UdpTableAged.refl table).steady

theorem UdpTableSteady.of_eq {before after : UdpSocks} (same_ : after = before) : UdpTableSteady udp before after := by
  rw [same_]; exact .refl _

/-- What a handle selects after a steady call. -/
theorem UdpTableSteady.selects {before after : UdpSocks} (steady : UdpTableSteady udp before after)
    {handle : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry}
    (selected : UdpSplitEntryAt udp before handle slot entry) :
    ∃ entry', UdpSplitEntryAt udp after handle slot entry' ∧ entry'.pending = entry.pending := by
  obtain ⟨old, read, here⟩ := selected.read
  obtain ⟨new, readNew, _, each⟩ := steady.entries old read
  obtain ⟨entry', there, same_⟩ := each _ _ here
  have facts : entry'.tag = entry.tag ∧ entry'.pending = entry.pending := by
    rcases same_ with rfl | ⟨_, _, tag, _, pending⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨tag, pending⟩
  have named := selected.selected
  rw [udpRow_of_eq read, ← selected.row, here] at named
  refine ⟨entry', ⟨?_, selected.row, ⟨new, readNew, there⟩, facts.1.trans selected.tag⟩, facts.2⟩
  rw [udpRow_of_eq readNew, ← selected.row, there]
  dsimp only at named ⊢
  rw [facts.1]; exact named

theorem UdpTableSteady.live {before after : UdpSocks} (steady : UdpTableSteady udp before after)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot row pending written) :
    ∃ next, UdpRowAged (memOf udp) row next ∧ UdpRoomLive udp after handle slot next pending written := by
  obtain ⟨entry, selected, isPending⟩ := live.stands.entry
  obtain ⟨entry', selected', same_⟩ := steady.selects selected
  obtain ⟨next, read, aged⟩ := steady.some_ slot row live.stands.read
  obtain ⟨port, address, remote⟩ := aged.bound live.bound
  obtain ⟨q, es, met, pay, view, found, old⟩ := live.home
  obtain ⟨octets, readOctets, fits, bytes⟩ := live.stands.bytes
  exact ⟨next, ⟨port, address, remote, aged.tx⟩, ⟨⟨entry', selected', same_.trans isPending⟩, live.stands.active,
    live.stands.length, read, ⟨octets, by rw [aged.tx.payload]; exact readOctets, fits, bytes⟩⟩,
    by rw [port]; exact live.bound, q, es, met, pay, view, found, old.trans aged.tx⟩

/-- A handle the table refuses: its row has no entry, or one with another tag. -/
theorem udpRow_of_refused {table : UdpSocks} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref table.entries = ok entries) (handle : sockets.UdpHandle) :
    sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ()) ↔
      ∀ e, entries.val[handle.row.val]? = some e → e.tag ≠ handle.tag := by
  rw [udpRow_of_eq read]
  cases h : entries.val[handle.row.val]? with
  | none => simp
  | some e =>
    by_cases tag : e.tag = handle.tag
    · simp [tag]
    · refine ⟨fun _ e' h' => ?_, fun _ => ?_⟩
      · obtain rfl := Option.some.inj h'
        exact tag
      · dsimp only
        rw [ite_eq_right tag]

/-- No room: the handle's entry, where the handle is not refused, has none. -/
theorem udpRoomOver_iff {table : UdpSocks} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref table.entries = ok entries) (handle : sockets.UdpHandle) :
    UdpRoomOver udp table handle ↔
      ∀ e, entries.val[handle.row.val]? = some e → e.tag = handle.tag → e.pending.len = core.num.Usize.MAX := by
  constructor
  · intro over e here tag
    cases over with
    | refused row => exact absurd tag ((udpRow_of_refused read handle).1 row e here)
    | noRoom selected none_ =>
      obtain ⟨_, read', at_⟩ := selected.read
      obtain rfl := Library.ok_inj (read.symm.trans read')
      rw [selected.row] at at_
      obtain rfl := Option.some.inj (here.symm.trans at_)
      exact none_
  · intro each
    by_cases refused : sockets.udp.UdpSockets.row_of udp table handle = ok (.Err ())
    · exact .refused refused
    · have named : ∃ slot, sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot) := by
        rw [udpRow_of_eq read] at refused ⊢
        revert refused
        split
        · split
          · exact fun _ => ⟨_, rfl⟩
          · exact fun h => absurd rfl h
        · exact fun h => absurd rfl h
      obtain ⟨slot, named⟩ := named
      obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of read named
      refine .noRoom selected ?_
      obtain ⟨_, read', at_⟩ := selected.read
      obtain rfl := Library.ok_inj (read.symm.trans read')
      exact each entry (by rw [← selected.row]; exact at_) selected.tag

theorem UdpTableSteady.over (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    (steady : UdpTableSteady udp before after) {handle : sockets.UdpHandle} (over : UdpRoomOver udp before handle) :
    UdpRoomOver udp after handle := by
  obtain ⟨old, _, read, _, _⟩ := entriesLaw before.entries
  obtain ⟨new, readNew, size, each⟩ := steady.entries old read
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
  rcases same_ with rfl | ⟨_, _, sameTag, _, pending⟩
  · exact over _ was tag
  · rw [pending]; exact over _ was (sameTag.symm.trans tag)

theorem UdpTableSteady.occupied {before after : UdpSocks} (steady : UdpTableSteady udp before after) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (rows : RowsLawful (rowsOf udp)) :
    UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨old, read, length, count, facts⟩ := table.backing
  obtain ⟨new, readNew, size, each⟩ := steady.entries old read
  have state : ∀ (i : Nat) e, old.val[i]? = some e → ∃ e', new.val[i]? = some e' ∧ e'.state = e.state := by
    intro i e h
    obtain ⟨e', h', same_⟩ := each i e h
    rcases same_ with rfl | ⟨named, named', _⟩
    · exact ⟨_, h', rfl⟩
    · exact ⟨e', h', named'.trans named.symm⟩
  have size' : new.val.length = old.val.length := size
  refine ⟨steady.rowCount.trans table.rowCount, new, readNew, size.trans length, ?_, fun i e' inside here => ?_⟩
  · rw [steady.count, count]
    have same_ : new.val.map (·.state) = old.val.map (·.state) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map]
      cases h : old.val[i]? with
      | none =>
        have : new.val[i]? = none := by rw [List.getElem?_eq_none_iff] at h ⊢; omega
        rw [this]
      | some e =>
        obtain ⟨e', h', s⟩ := state i e h
        rw [h']; exact congrArg some s
    have counts : ∀ l : List sockets.UdpEntry, udpOccupiedCount l = (l.map (·.state)).countP
        fun s => match s with | .Free => false | .Named | .Leaving => true := by
      intro l; rw [List.countP_map]; rfl
    rw [counts, counts, same_]
  · have was : i.val < old.val.length := by
      have : old.val.length = capacity.val := length
      omega
    obtain ⟨e, before_⟩ : ∃ e, old.val[i.val]? = some e := ⟨_, List.getElem?_eq_getElem was⟩
    obtain ⟨e'', now, same_⟩ := each _ _ before_
    obtain rfl := Option.some.inj (here.symm.trans now)
    have fact := facts i e inside before_
    rcases same_ with rfl | ⟨named, named', tag, generation, _⟩
    · cases h : e'.state with
      | Named => rw [h] at fact; rw [steady.set]; exact fact
      | Leaving => rw [h] at fact; exact fact
      | Free =>
        rw [h] at fact
        refine ⟨fact.1, fun sock readSock => ?_⟩
        obtain ⟨o, _, readOld, _⟩ := rows.1 before.udp.rows i
        cases o with
        | none => cases Library.ok_inj ((steady.none_ i readOld).symm.trans readSock)
        | some row =>
          obtain ⟨next, readNext, aged⟩ := steady.some_ i row readOld
          obtain rfl := Option.some.inj (Library.ok_inj (readNext.symm.trans readSock))
          exact aged.tx.empty (fact.2 row readOld)
    · rw [named] at fact
      rw [named', generation, tag, steady.set]
      exact fact

/-- Lane 165's frame: the call makes no reservation. -/
theorem UdpTableSteady.reservations (entriesLaw : EntriesLaw udp) (rows : RowsLawful (rowsOf udp))
    {before after : UdpSocks} (steady : UdpTableSteady udp before after) : UdpReservationsKept udp before after := by
  obtain ⟨old, _, read, _, _⟩ := entriesLaw before.entries
  obtain ⟨new, readNew, size, each⟩ := steady.entries old read
  refine .of_reads read readNew (fun i e' here => .inr ?_) fun i next here => ?_
  · have inside : i < old.val.length := by
      have := (List.getElem?_eq_some_iff.1 here).1
      have size' : new.val.length = old.val.length := size
      omega
    obtain ⟨e, was⟩ : ∃ e, old.val[i]? = some e := ⟨_, List.getElem?_eq_getElem inside⟩
    obtain ⟨e'', now, same_⟩ := each _ _ was
    obtain rfl := Option.some.inj (here.symm.trans now)
    rcases same_ with rfl | ⟨_, _, tag, _, pending⟩
    · exact ⟨_, was, rfl, rfl⟩
    · exact ⟨e, was, pending.symm, tag.symm⟩
  · obtain ⟨o, _, readOld, _⟩ := rows.1 before.udp.rows i
    cases o with
    | none => cases Library.ok_inj ((steady.none_ i readOld).symm.trans here)
    | some row =>
      obtain ⟨next', readNext, aged⟩ := steady.some_ i row readOld
      obtain rfl := Option.some.inj (Library.ok_inj (readNext.symm.trans here))
      exact ⟨row, readOld, aged.tx.payload.symm⟩

/-- One entry was written, and no row but its own. -/
structure UdpSlotWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (slot : Usize) (entry next : sockets.UdpEntry)
    (before after : UdpSocks) : Prop where
  entries : UdpSplitEntryWritten udp before.entries after.entries slot entry next
  rows : ∀ j, j ≠ slot → (rowsOf udp).row after.udp.rows j = (rowsOf udp).row before.udp.rows j

/-- A room on another row stays as it is. -/
theorem UdpSlotWritten.live {slot slot' : Usize} {entry next : sockets.UdpEntry} {before after : UdpSocks}
    (wrote : UdpSlotWritten udp slot entry next before after) {handle : sockets.UdpHandle} {row : Socket U P}
    {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot' row pending written) (other : slot' ≠ slot) :
    UdpRoomLive udp after handle slot' row pending written :=
  ⟨live.stands.after_other other wrote.entries (wrote.rows slot' other), live.bound, live.home⟩

/-- A handle without a room has none still, when the entry written has none or is one
that handle had before. -/
theorem UdpSlotWritten.over {slot : Usize} {entry next : sockets.UdpEntry} {before after : UdpSocks}
    (wrote : UdpSlotWritten udp slot entry next before after) {handle : sockets.UdpHandle}
    (over : UdpRoomOver udp before handle)
    (none_ : slot.val = handle.row.val → next.tag = handle.tag → next.pending.len = core.num.Usize.MAX ∨
      next.tag = entry.tag ∧ next.pending = entry.pending) : UdpRoomOver udp after handle := by
  obtain ⟨old, new, read, readNew, at_, isNew⟩ := wrote.entries
  rw [udpRoomOver_iff read] at over
  rw [udpRoomOver_iff readNew]
  intro e here tag
  by_cases same_ : slot.val = handle.row.val
  · rw [isNew, same_, List.getElem?_set_self (by rw [← same_]; exact (List.getElem?_eq_some_iff.1 at_).1)] at here
    obtain rfl := Option.some.inj here
    rcases none_ same_ tag with h | ⟨sameTag, pending⟩
    · exact h
    · rw [pending]; exact over entry (by rw [← same_]; exact at_) (sameTag.symm.trans tag)
  · rw [isNew, List.getElem?_set_ne same_] at here
    exact over e here tag

/-- The handle of the entry written has no room when the entry has none. -/
theorem UdpSlotWritten.ended {slot : Usize} {entry next : sockets.UdpEntry} {before after : UdpSocks}
    (wrote : UdpSlotWritten udp slot entry next before after) {handle : sockets.UdpHandle}
    (selected : UdpSplitEntryAt udp before handle slot entry) (none_ : next.pending.len = core.num.Usize.MAX) :
    UdpRoomOver udp after handle := by
  obtain ⟨old, new, _, readNew, at_, isNew⟩ := wrote.entries
  rw [udpRoomOver_iff readNew]
  intro e here _
  rw [isNew, ← selected.row, List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1] at here
  obtain rfl := Option.some.inj here
  exact none_

/-- The table stays well formed when a named entry keeps its name. -/
theorem UdpSlotWritten.occupied {slot capacity : Usize} {entry next : sockets.UdpEntry} {before after : UdpSocks}
    (wrote : UdpSlotWritten udp slot entry next before after) (table : UdpSocketOccupiedTable udp before capacity)
    (set : after.set = before.set) (count : after.count = before.count)
    (rowCount : (rowsOf udp).count after.udp.rows = (rowsOf udp).count before.udp.rows)
    (named : entry.state = .Named) (state : next.state = entry.state) (tag : next.tag = entry.tag)
    (generation : next.generation = entry.generation) : UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨old, new, read, readNew, at_, isNew⟩ := wrote.entries
  obtain ⟨entries, read', length, counted, facts⟩ := table.backing
  obtain rfl := Library.ok_inj (read'.symm.trans read)
  have inside : slot.val < capacity.val := by
    have := (List.getElem?_eq_some_iff.1 at_).1
    have : entries.val.length = capacity.val := length
    omega
  have fact := facts slot entry inside at_
  rw [named] at fact
  have positive : 1 ≤ before.count.val := by
    rw [counted]
    have : 0 < udpOccupiedCount entries.val :=
      List.countP_pos_iff.2 ⟨entry, List.mem_of_getElem? at_, by simp [udpEntryOccupied, named]⟩
    omega
  refine table.write_slot read at_ (landed := next) ?_ rowCount wrote.rows set ?_ ?_
  · rw [readNew]
    congr 1
    apply Slice.ext
    rw [isNew, Slice.set_opt_val_eq, udpList_set_opt]
  · have a : udpEntryOccupied entry = true := by simp [udpEntryOccupied, named]
    have b : udpEntryOccupied next = true := by simp [udpEntryOccupied, state, named]
    rw [count, a, b]
    simp only [↓reduceIte]
    omega
  · rw [state, named, generation, tag, set]
    exact fact

/-- A handle `add` gave selects a named entry. -/
theorem UdpSplitEntryAt.named {before : UdpSocks} {handle : sockets.UdpHandle} {slot capacity : Usize}
    {entry : sockets.UdpEntry} (selected : UdpSplitEntryAt udp before handle slot entry)
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64) : entry.state = .Named := by
  obtain ⟨entries, read, length, _, facts⟩ := table.backing
  obtain ⟨_, read', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have inside : slot.val < capacity.val := by
    have := (List.getElem?_eq_some_iff.1 at_).1
    have : entries.val.length = capacity.val := length
    omega
  have fact := facts slot entry inside at_
  cases h : entry.state with
  | Named => rfl
  | Free => rw [h] at fact; exact absurd (selected.tag.symm.trans fact.1) minted
  | Leaving => rw [h] at fact; exact absurd (selected.tag.symm.trans fact.1) minted

/-- One entry written with its name and its reservation, and one row at most aged. -/
theorem UdpSplitEntryWritten.steady {before after : UdpSocks} {slot : Usize} {entry next : sockets.UdpEntry}
    (wrote : UdpSplitEntryWritten udp before.entries after.entries slot entry next) (same_ : UdpEntrySteady entry next)
    (set : after.set = before.set) (count : after.count = before.count)
    (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows)
    (sizes : UdpSizesKept before after := by exact ⟨rfl, rfl⟩) :
    UdpTableSteady udp before after := by
  obtain ⟨old, new, read, readNew, at_, isNew⟩ := wrote
  refine ⟨set, count, sizes, fun old' read' => ?_, rows.count, fun i row h => ?_, rows.none_,
    fun _ _ _ _ _ _ _ _ _ was _ held now => rows.permitted was held now⟩
  case refine_2 =>
    obtain ⟨row', h', aged⟩ := rows.some_ i row h
    exact ⟨row', h', aged.tx, fun _ => ⟨aged.port, aged.address, aged.remote⟩⟩
  obtain rfl := Library.ok_inj (read.symm.trans read')
  refine ⟨new, readNew, by simp only [Slice.length, isNew, List.length_set], fun i e h => ?_⟩
  by_cases here : slot.val = i
  · subst here
    obtain rfl := Option.some.inj (at_.symm.trans h)
    exact ⟨next, by rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1, same_⟩
  · exact ⟨e, by rw [isNew, List.getElem?_set_ne here]; exact h, .inl rfl⟩

/-- The same entries and rows that aged. -/
theorem UdpTableSteady.of_rows {before after : UdpSocks} (set : after.set = before.set)
    (count : after.count = before.count) (entries : after.entries = before.entries)
    (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows)
    (sizes : UdpSizesKept before after := by exact ⟨rfl, rfl⟩) :
    UdpTableSteady udp before after :=
  (UdpTableAged.of_rows set count entries rows sizes).steady

end StackGlue.Poll
