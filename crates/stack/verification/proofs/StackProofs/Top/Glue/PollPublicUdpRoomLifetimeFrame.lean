import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancyWrite

/-! # What keeps a UDP room, and what keeps a handle without one

Two frames cover every public call. `UdpTableSteady` is a call that takes no room from
anyone: a poll, a bind, a read, a setting. `UdpSlotWritten` is a call that writes one
entry and at most its row. -/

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
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- An entry that kept its reservation: the same, or one a handle names with the same
tag, generation and reservation. -/
def UdpEntrySteady (before after : sockets.UdpEntry) : Prop :=
  after = before ∨ before.state = .Named ∧ after.state = .Named ∧ after.tag = before.tag ∧
    after.generation = before.generation ∧ after.pending = before.pending

/-- A row whose send queue aged, on queues of the sizes they had. A bound one keeps its binding. -/
structure UdpRowSteady (mem : memory.Memory UM U P Rows Addr) (before after : Socket U P) : Prop where
  tx : UdpTxAged mem before.tx after.tx
  rxSizes : UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
    UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst →
    UdpQueue.SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst before.rx after.rx
  bound : before.port ≠ 0#u16 → after.port = before.port ∧ after.address = before.address ∧ after.remote = before.remote

structure UdpTableSteady (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) : Prop where
  set : after.set = before.set
  count : after.count = before.count
  leaving : after.leaving = before.leaving
  entries : ∀ old, (entriesOf udp).as_ref before.entries = ok old →
    ∃ new, (entriesOf udp).as_ref after.entries = ok new ∧ new.length = old.length ∧
      ∀ (i : Nat) e, old.val[i]? = some e → ∃ e', new.val[i]? = some e' ∧ UdpEntrySteady e e'
  rowCount : (rowsOf udp).count after.udp.rows = (rowsOf udp).count before.udp.rows
  some_ : ∀ i row, (rowsOf udp).row before.udp.rows i = ok (some row) →
    ∃ next, (rowsOf udp).row after.udp.rows i = ok (some next) ∧ UdpRowSteady (memOf udp) row next
  none_ : ∀ i, (rowsOf udp).row before.udp.rows i = ok none → (rowsOf udp).row after.udp.rows i = ok none
  /-- Only a row that a handle names gets a port. -/
  names : ∀ i row next, (rowsOf udp).row before.udp.rows i = ok (some row) →
    (rowsOf udp).row after.udp.rows i = ok (some next) → row.port = 0#u16 → next.port ≠ 0#u16 →
      ∀ entries e, (entriesOf udp).as_ref before.entries = ok entries → entries.val[i.val]? = some e → e.tag ≠ 0#u64

/-- Rows that aged have their ports. -/
private theorem aged_names {before after : Rows} (aged : UdpRowsAged (memOf udp) before after) {i : Usize}
    {row next : Socket U P} (was : (rowsOf udp).row before i = ok (some row))
    (now : (rowsOf udp).row after i = ok (some next)) : next.port = row.port := by
  obtain ⟨_, again, same⟩ := aged.some_ i row was
  cases Library.ok_inj (now.symm.trans again)
  exact same.port

theorem UdpEntryAged.steady {before after : sockets.UdpEntry} (aged : UdpEntryAged before after) :
    UdpEntrySteady before after := by
  rcases aged with h | ⟨named, _, rfl⟩
  · exact .inl h
  · exact .inr ⟨named, named, rfl, rfl, rfl⟩

theorem UdpTableMoved.steady {before after : UdpSocks} (aged : UdpTableMoved udp before after) :
    UdpTableSteady udp before after := by
  refine ⟨aged.set, aged.count, aged.leaving, fun old read => ?_, aged.rows.count, fun i row h => ?_, aged.rows.none_,
    fun _ _ _ was now free bound => absurd ((aged_names aged.rows was now).trans free) bound⟩
  · obtain ⟨new, readNew, size, each⟩ := aged.entries old read
    exact ⟨new, readNew, size, fun i e h => (each i e h).imp fun _ h => ⟨h.1, h.2.steady⟩⟩
  · obtain ⟨next, read, a⟩ := aged.rows.some_ i row h
    exact ⟨next, read, a.tx, a.rxSizes, fun _ => ⟨a.port, a.address, a.remote⟩⟩

theorem UdpTableSteady.refl (table : UdpSocks) : UdpTableSteady udp table table := (UdpTableAged.refl table).steady

theorem UdpTableSteady.of_eq {before after : UdpSocks} (same_ : after = before) : UdpTableSteady udp before after := by
  rw [same_]; exact .refl _

theorem UdpEntrySteady.trans {a b c : sockets.UdpEntry} (first : UdpEntrySteady a b) (second : UdpEntrySteady b c) :
    UdpEntrySteady a c := by
  unfold UdpEntrySteady at *; grind

theorem UdpRowSteady.trans {mem : memory.Memory UM U P Rows Addr} {a b c : Socket U P} (first : UdpRowSteady mem a b)
    (second : UdpRowSteady mem b c) : UdpRowSteady mem a c :=
  ⟨first.tx.trans second.tx, fun metas payloads => (first.rxSizes metas payloads).trans (second.rxSizes metas payloads), fun named => by
    obtain ⟨port, address, remote⟩ := first.bound named
    obtain ⟨port', address', remote'⟩ := second.bound (by rw [port]; exact named)
    exact ⟨port'.trans port, address'.trans address, remote'.trans remote⟩⟩

theorem UdpTableSteady.trans {a b c : UdpSocks} (first : UdpTableSteady udp a b) (second : UdpTableSteady udp b c) :
    UdpTableSteady udp a c := by
  refine ⟨second.set.trans first.set, second.count.trans first.count, second.leaving.trans first.leaving,
    fun old read => ?_, second.rowCount.trans first.rowCount, fun i row read => ?_,
    fun i none_ => second.none_ i (first.none_ i none_), fun i row next was now free bound old e read here => ?_⟩
  · obtain ⟨mid, readMid, size, each⟩ := first.entries old read
    obtain ⟨new, readNew, size', each'⟩ := second.entries mid readMid
    refine ⟨new, readNew, size'.trans size, fun i e here => ?_⟩
    obtain ⟨e', here', steady⟩ := each i e here
    obtain ⟨e'', here'', steady'⟩ := each' i e' here'
    exact ⟨e'', here'', steady.trans steady'⟩
  · obtain ⟨mid, readMid, steady⟩ := first.some_ i row read
    obtain ⟨next, readNext, steady'⟩ := second.some_ i mid readMid
    exact ⟨next, readNext, steady.trans steady'⟩
  · obtain ⟨mid, readMid, -⟩ := first.some_ i row was
    by_cases taken : mid.port = 0#u16
    · obtain ⟨new, readNew, _, each⟩ := first.entries old read
      obtain ⟨e', here', same⟩ := each _ e here
      have tag := second.names i mid next readMid now taken bound new e' readNew here'
      rcases same with rfl | ⟨_, _, same, _⟩
      · exact tag
      · exact same ▸ tag
    · exact first.names i row mid was readMid free taken old e read here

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

theorem UdpTableSteady.live (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks} (steady : UdpTableSteady udp before after)
    {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P} {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot row pending written) :
    ∃ next, UdpRowAged (memOf udp) row next ∧ UdpRoomLive udp after handle slot next pending written := by
  obtain ⟨entry, selected, isPending⟩ := live.stands.entry
  obtain ⟨entry', selected', same_⟩ := steady.selects selected
  obtain ⟨next, read, aged⟩ := steady.some_ slot row live.stands.read
  obtain ⟨port, address, remote⟩ := aged.bound live.bound
  obtain ⟨octets, readOctets, fits, bytes⟩ := live.stands.bytes
  obtain ⟨home, octets', readOctets', size, same_octets⟩ := live.home.aged (.of_chain storage.metas)
    (.of_chain storage.payload) aged.tx readOctets
  exact ⟨next, ⟨port, address, remote, aged.tx⟩, ⟨⟨entry', selected', same_.trans isPending⟩, live.stands.active,
    live.stands.length, read, ⟨octets', readOctets', by rw [size]; exact fits, same_octets.trans bytes⟩⟩,
    by rw [port]; exact live.bound, home⟩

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
  have states : new.val.map (·.state) = old.val.map (·.state) := by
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
  have counts (test : sockets.Use → Bool) : new.val.countP (test ·.state) = old.val.countP (test ·.state) := by
    simpa only [List.countP_map, Function.comp_def] using congrArg (List.countP test) states
  refine ⟨steady.rowCount.trans table.rowCount, ⟨new, readNew, size.trans length, ?_, fun i e' inside here => ?_⟩,
    table.few, fun _ again => ?_, fun _ again i e' here unnamed next now => ?_⟩
  · rw [steady.count, count]
    exact (counts fun | .Free => false | .Named | .Leaving => true).symm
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
  · cases Library.ok_inj (readNew.symm.trans again)
    rw [steady.leaving, table.leaving old read]
    exact (counts fun | .Leaving => true | .Free | .Named => false).symm
  · cases Library.ok_inj (readNew.symm.trans again)
    obtain ⟨e, was⟩ : ∃ e, old.val[i.val]? = some e :=
      ⟨_, List.getElem?_eq_getElem (size' ▸ (List.getElem?_eq_some_iff.mp here).1)⟩
    obtain ⟨_, now', same⟩ := state _ _ was
    cases Option.some.inj (here.symm.trans now')
    obtain ⟨_ | row, _, readRow, -⟩ := rows.1 before.udp.rows i
    · cases Library.ok_inj ((steady.none_ i readRow).symm.trans now)
    · by_contra bound
      have left : e.state ≠ .Named := same ▸ unnamed
      have fact := facts i e (length ▸ (List.getElem?_eq_some_iff.mp was).1) was
      refine steady.names i row next readRow now (table.unbound old read i e was left row readRow) bound old e read was ?_
      cases state : e.state with
      | Named => exact absurd state left
      | Free => rw [state] at fact; exact fact.1
      | Leaving => rw [state] at fact; exact fact.2.1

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
    (leaving : after.leaving = before.leaving)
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
    (fun unnamed => absurd (state.trans named) unnamed) ?_
  · rw [readNew]
    congr 1
    apply Slice.ext
    rw [isNew, Slice.set_opt_val_eq, udpList_set_opt]
  · have a : udpEntryOccupied entry = true := by simp [udpEntryOccupied, named]
    have b : udpEntryOccupied next = true := by simp [udpEntryOccupied, state, named]
    rw [count, a, b]
    simp only [↓reduceIte]
    omega
  · simp [udpEntryLeaving, state, named, leaving]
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
  | Leaving => rw [h] at fact; exact absurd (selected.tag.symm.trans fact.2.1) minted

/-- One entry written with its name and its reservation, and one row at most aged. -/
theorem UdpSplitEntryWritten.steady {before after : UdpSocks} {slot : Usize} {entry next : sockets.UdpEntry}
    (wrote : UdpSplitEntryWritten udp before.entries after.entries slot entry next) (same_ : UdpEntrySteady entry next)
    (set : after.set = before.set) (count : after.count = before.count)
    (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows)
    (leaving : after.leaving = before.leaving := by rfl) :
    UdpTableSteady udp before after := by
  obtain ⟨old, new, read, readNew, at_, isNew⟩ := wrote
  refine ⟨set, count, leaving, fun old' read' => ?_, rows.count, fun i row h => ?_, rows.none_,
    fun _ _ _ was now free bound => absurd ((aged_names rows was now).trans free) bound⟩
  case refine_2 =>
    obtain ⟨row', h', aged⟩ := rows.some_ i row h
    exact ⟨row', h', aged.tx, aged.rxSizes, fun _ => ⟨aged.port, aged.address, aged.remote⟩⟩
  obtain rfl := Library.ok_inj (read.symm.trans read')
  refine ⟨new, readNew, by simp only [Slice.length, isNew, List.length_set], fun i e h => ?_⟩
  by_cases here : slot.val = i
  · subst here
    obtain rfl := Option.some.inj (at_.symm.trans h)
    exact ⟨next, by rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1, same_⟩
  · exact ⟨e, by rw [isNew, List.getElem?_set_ne here]; exact h, .inl rfl⟩

/-- Rows that read as they did have aged. -/
theorem UdpSplitRowsSame.aged {before after : Rows} (same_ : UdpSplitRowsSame udp before after) :
    UdpRowsAged (memOf udp) before after :=
  ⟨same_.count, fun i h => (same_.rows i).trans h, fun i row h => ⟨row, (same_.rows i).trans h, .refl _⟩⟩

/-- The same entries and rows that aged. -/
theorem UdpTableSteady.of_rows {before after : UdpSocks} (set : after.set = before.set)
    (count : after.count = before.count) (entries : after.entries = before.entries)
    (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows)
    (leaving : after.leaving = before.leaving := by rfl) :
    UdpTableSteady udp before after :=
  (UdpTableMoved.of_rows set count entries rows leaving).steady

end StackGlue.Poll
