import StackProofs.Effect.Sockets.UdpFreeRow
import StackProofs.Effect.Sockets.UdpName
import StackProofs.Top.Glue.PollPublicUdpTableSwept
import UdpLayer.Top.SocketSizes

/-! # What `add` does to a UDP table

The closed sockets with nothing left to send leave their rows. Then a free row is found or made, on queues for the socket,
and its entry names it; or there is no such row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect UdpLayerTop
open StackEffect.StorageSliceVec (UdpMemoryLaws UdpStorageLaws)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Why there is no row for a new socket on queues of the size `sizes`. -/
inductive UdpAddRefused (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks) (sizes : QueueSizes) :
    UdpSocks → Prop
  /-- Rows keep what they have, and none that is free has as much. -/
  | kept (keeps : udp.AT_OPEN = ok false) (none_ : ∀ i held, ¬ UdpRowSuits udp before sizes i held) :
      UdpAddRefused udp before sizes before
  /-- None is free, and the table did not grow. -/
  | full {after} (gives : udp.AT_OPEN = ok true) (none_ : ∀ i held, ¬ UdpRowSuits udp before .NONE i held)
      (grew : sockets.udp.UdpSockets.grow udp before = ok (false, after)) : UdpAddRefused udp before sizes after
  /-- The storage refused the queues. -/
  | memory {rows after} (gives : udp.AT_OPEN = ok true) (places : rows = before.udp.rows ∨
      ∃ entries, udp.grow before.udp.rows before.entries = ok (true, rows, entries))
      (refused : udp.row_memory rows sizes = ok (none, after.udp.rows)) : UdpAddRefused udp before sizes after

theorem _root_.StackEffect.UdpRowSuits.is_free {table : UdpSocks} {capacity at_ : Usize} {least held : QueueSizes}
    (suits : UdpRowSuits udp table least at_ held) (occupied : UdpSocketOccupiedTable udp table capacity) :
    UdpRowFree udp table at_ := by
  obtain ⟨entries, read, _, _, facts⟩ := occupied.backing
  obtain ⟨_, counted, inside⟩ := suits.inside
  cases Library.ok_inj (counted.symm.trans occupied.rowCount)
  obtain ⟨_, asked, free⟩ := udpSockets_free_iff (at_ := at_) read
  obtain ⟨e, found, state, spare⟩ := free.mp (Library.ok_inj (asked.symm.trans suits.free))
  refine ⟨⟨entries, e, read, found, state, spare⟩, ?_⟩
  have fact := facts at_ e inside found
  rw [state] at fact
  obtain ⟨row, there, -⟩ := UdpLayerSim.queue_sizes_iff.mp suits.has
  exact ⟨row, there, occupied.unbound entries read at_ e found (by simp [state]) row there, fact.2 row there⟩

/-- The row found, or made, for a new socket: it is still free. Or there is none. -/
def UdpRowReady (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks) (sizes : QueueSizes)
    (found : Option Usize) (after : UdpSocks) : Prop :=
  match found with
  | some at_ => UdpRowFree udp after at_
  | none => UdpAddRefused udp before sizes after

/-- `add` on the table `before`, by its answer. -/
inductive UdpTableAdd (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks)
    (buffers : sockets.layout.UdpBuffers) : core.result.Result sockets.UdpHandle sockets.Full → UdpSocks → Prop
  /-- No socket can have queues of such a size. -/
  | misfit {sizes} (asked : sockets.layout.queue_sizes buffers = ok sizes)
      (unfit : ¬ (sizes.entries ≠ 0#usize ∧ SizesFit sizes)) : UdpTableAdd udp before buffers (.Err ()) before
  /-- There is no row for the socket. -/
  | full {sizes swept after} (asked : sockets.layout.queue_sizes buffers = ok sizes)
      (fit : sizes.entries ≠ 0#usize ∧ SizesFit sizes) (sweep : sockets.udp.UdpSockets.sweep_leaving udp before = ok swept)
      (waits : ∀ i, UdpLeavingWaits udp swept i) (found : UdpRowFound udp swept sizes none after)
      (why : UdpAddRefused udp swept sizes after) (reused : UdpTableReused udp before after) :
      UdpTableAdd udp before buffers (.Err ()) after
  /-- The socket has the row of its handle. -/
  | named {sizes swept at_ mid entries h after} (asked : sockets.layout.queue_sizes buffers = ok sizes)
      (fit : sizes.entries ≠ 0#usize ∧ SizesFit sizes) (sweep : sockets.udp.UdpSockets.sweep_leaving udp before = ok swept)
      (found : UdpRowFound udp swept sizes (some at_) mid) (free : UdpRowFree udp mid at_)
      (reused : UdpTableReused udp before mid)
      (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref mid.entries = ok entries)
      (named : UdpRowNamed udp mid entries at_ (.Ok h) after) : UdpTableAdd udp before buffers (.Ok h) after

/-- The table with the socket's name in the entry of its row. -/
theorem _root_.StackEffect.UdpRowNamed.occupied {before after : UdpSocks} {capacity at_ : Usize}
    {entries : Slice sockets.UdpEntry} {h : sockets.UdpHandle} (table : UdpSocketOccupiedTable udp before capacity)
    (free : UdpRowFree udp before at_)
    (read : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries)
    (named : UdpRowNamed udp before entries at_ (.Ok h) after) : UdpSocketOccupiedTable udp after capacity := by
  obtain ⟨_, old, again, found, state, _⟩ := free.entry
  cases Library.ok_inj (read.symm.trans again)
  cases named with
  | @named _ _ generation _ _ _ tag tagged was grown left count =>
    cases Option.some.inj (was.symm.trans found)
    refine table.write_slot read was left rfl (fun _ _ => rfl) rfl ?_ ?_ (fun unnamed => (unnamed rfl).elim)
      ⟨fun zero => ?_, tagged, tag⟩
    · simpa [udpEntryOccupied, state, newUdpEntry] using count
    · simp [udpEntryLeaving, state, newUdpEntry]
    · have zero : generation = 0#u32 := zero
      rw [zero] at grown
      exact absurd grown (Nat.succ_ne_zero _).symm

/-- A handle can name every row. -/
private theorem nameable {table : UdpSocks} {capacity at_ : Usize} (occupied : UdpSocketOccupiedTable udp table capacity)
    (inside : at_.val < capacity.val) : sockets.row_u32 at_ ≠ ok none := fun none_ =>
  row_u32_none none_ (UScalar.cast .U32 at_) <| UScalar.eq_of_val_eq <| by
    rw [U32.cast_Usize_val_eq, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (inside.trans_le occupied.few)

variable (layer : UdpStorageLaws (udpMemOf udp))
  (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
    udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (memory : UdpMemoryLaws udp)
include layer memory

omit memory in
/-- `free_row` answers so. -/
theorem udpSockets_free_row_picked {table : UdpSocks} {capacity : Usize} {least : QueueSizes} {found : Option Usize}
    (occupied : UdpSocketOccupiedTable udp table capacity)
    (looked : sockets.udp.UdpSockets.free_row udp table least = ok found) : UdpRowPicked udp table least found := by
  obtain ⟨entries, read, -⟩ := occupied.backing
  obtain ⟨_, again, picked⟩ := udpSockets_free_row_spec (least := least)
    (queue_sizes_answers _ layer.metas layer.payload layer.rows table.udp) occupied.rowCount read
  exact Library.ok_inj (again.symm.trans looked) ▸ picked

/-- New queues for a row that is free. -/
private theorem fitted {table : UdpSocks} {capacity at_ : Usize} {sizes : QueueSizes} {did : Bool} {host}
    (occupied : UdpSocketOccupiedTable udp table capacity) (free : UdpRowFree udp table at_) (gives : udp.AT_OPEN = ok true)
    (size : SizesFit sizes) (fitted : UdpRowFitted udp table.udp at_ sizes did host) :
    UdpTableReused udp table { table with udp := host } ∧
      UdpSocketOccupiedTable udp { table with udp := host } capacity ∧
      if did then UdpRowFree udp { table with udp := host } at_
      else udp.row_memory table.udp.rows sizes = ok (none, host.rows) := by
  obtain ⟨refit, refused⟩ := fitted.refit layer.rows memory size
  have reused := refit.reused gives size
  obtain ⟨_, _, read, found, state, -⟩ := free.entry
  refine ⟨reused.table refit.fields refit.others read found (by simp [state]), occupied.rows_reused layer.rows reused, ?_⟩
  obtain ⟨old, was, port, idle⟩ := free.row
  cases did with
  | true =>
    obtain ⟨_, next, _, now, did⟩ := refit.here
    exact ⟨free.entry, next, now, did.off⟩
  | false =>
    obtain ⟨_, ran, rfl⟩ | busy := refused rfl
    · exact ran
    · exact ((busy old was).elim (· port) (· idle)).elim

/-- The search for a row leaves the sockets as they are. -/
theorem _root_.StackEffect.UdpRowFound.ready {before after : UdpSocks} {capacity : Usize} {sizes : QueueSizes}
    {found : Option Usize} (table : UdpSocketOccupiedTable udp before capacity) (size : SizesFit sizes)
    (ran : UdpRowFound udp before sizes found after) : UdpTableReused udp before after ∧
      (∃ larger, UdpSocketOccupiedTable udp after larger) ∧ UdpRowReady udp before sizes found after := by
  cases ran with
  | kept keeps looked =>
    have picked := udpSockets_free_row_picked layer table looked
    refine ⟨.refl _, ⟨_, table⟩, ?_⟩
    cases found with
    | none => exact .kept keeps picked
    | some at_ => exact picked.elim fun _ picked => picked.1.is_free table
  | @free at_ did host gives looked fits =>
    obtain ⟨_, suits, -⟩ := udpSockets_free_row_picked layer table looked
    obtain ⟨reused, occupied, how⟩ := fitted layer memory table (suits.is_free table) gives size fits
    refine ⟨reused, ⟨_, occupied⟩, ?_⟩
    cases did with
    | true => exact how
    | false => exact .memory gives (.inl rfl) how
  | full gives looked grew =>
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory table.rowCount
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    obtain ⟨_, counted, -⟩ := grown.count table.rowCount
    exact ⟨grown.reused layer.rows gives table, ⟨_, grown.occupied table counted⟩,
      .full gives (udpSockets_free_row_picked layer table looked) grew⟩
  | @made rows larger did host gives counted looked grew fits =>
    cases Library.ok_inj (counted.symm.trans table.rowCount)
    obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact layer.rows memory table.rowCount
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
    obtain ⟨_, more, -⟩ := grown.count table.rowCount
    obtain ⟨reused, occupied, how⟩ := fitted layer memory (grown.occupied table more) (grown.free table) gives size fits
    refine ⟨(grown.reused layer.rows gives table).trans reused, ⟨_, occupied⟩, ?_⟩
    cases did with
    | true => exact how
    | false =>
      refine .memory gives (.inr ?_) how
      unfold sockets.udp.UdpSockets.grow at grew
      obtain ⟨_, counted, grew⟩ := Library.bind_ok_inv grew
      obtain ⟨width, -, grew⟩ := Library.bind_ok_inv grew
      cases width with
      | none => cases Library.ok_inj grew
      | some =>
        obtain ⟨⟨_, _, _⟩, ran, grew⟩ := Library.bind_ok_inv grew
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj grew
        exact ⟨_, ran⟩

omit memory in
/-- The row is one that the table had, or the next one. -/
theorem _root_.StackEffect.UdpRowFound.at_le {before after : UdpSocks} {capacity at_ : Usize} {sizes : QueueSizes}
    {found : Option Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (ran : UdpRowFound udp before sizes found after) (is : found = some at_) : at_.val ≤ capacity.val := by
  have had {least at_} (looked : sockets.udp.UdpSockets.free_row udp before least = ok (some at_)) :
      at_.val ≤ capacity.val := by
    obtain ⟨_, ⟨⟨_, counted, inside⟩, -⟩, -⟩ := udpSockets_free_row_picked layer table looked
    cases Library.ok_inj (counted.symm.trans table.rowCount)
    exact inside.le
  cases ran with
  | kept _ looked => exact had (is ▸ looked)
  | @free _ did _ _ looked =>
    cases did <;> cases is
    exact had looked
  | full => cases is
  | @made _ _ did _ _ counted =>
    cases Library.ok_inj (counted.symm.trans table.rowCount)
    cases did <;> cases is
    exact le_rfl

include entriesLaw

/-- `add`, on a table whose entries tell the truth. It leaves such a table. -/
theorem udpSockets_add_exact {capacity : Usize} {before after : UdpSocks} {buffers : sockets.layout.UdpBuffers}
    {answer : core.result.Result sockets.UdpHandle sockets.Full} (table : UdpSocketOccupiedTable udp before capacity)
    (ran : sockets.udp.UdpSockets.add udp before buffers = ok (answer, after)) :
    UdpTableAdd udp before buffers answer after ∧ ∃ larger, UdpSocketOccupiedTable udp after larger := by
  have fits {sizes yes} (asked : QueueSizes.fit sizes = ok yes) :
      yes = true ↔ sizes.entries ≠ 0#usize ∧ SizesFit sizes := by
    obtain ⟨_, again, fits⟩ := sizes_fit_iff sizes
    exact Library.ok_inj (again.symm.trans asked) ▸ fits
  cases udpSockets_add_ran ran with
  | misfit asked unfit => exact ⟨.misfit asked fun fit => (nomatch (fits unfit).mpr fit), _, table⟩
  | full asked fit sweep found =>
    have fit := (fits fit).mp rfl
    obtain ⟨swept, reused, table, waits⟩ := sweep.table layer entriesLaw memory table
    obtain ⟨more, occupied, why⟩ := found.ready layer memory table fit.2
    exact ⟨.full asked fit swept waits found why (reused.trans more), occupied⟩
  | named asked fit sweep found names =>
    have fit := (fits fit).mp rfl
    obtain ⟨swept, reused, table, -⟩ := sweep.table layer entriesLaw memory table
    obtain ⟨more, ⟨larger, occupied⟩, free⟩ := found.ready layer memory table fit.2
    obtain ⟨entries, read, named⟩ := udpSockets_name_ran entriesLaw names
    cases named with
    | named row tag tagged was grown left count =>
      have named := UdpRowNamed.named (udp := udp) row tag tagged was grown left count
      exact ⟨.named asked fit swept found free (reused.trans more) read named, larger,
        named.occupied occupied free read⟩
    | unnamed none_ =>
      obtain ⟨_, _, again, found, -⟩ := free.entry
      cases Library.ok_inj (read.symm.trans again)
      obtain ⟨_, again, length, -⟩ := occupied.backing
      cases Library.ok_inj (read.symm.trans again)
      exact (none_.elim (fun none_ => nomatch none_.symm.trans found)
        (nameable occupied (length ▸ (List.getElem?_eq_some_iff.mp found).1))).elim

#print axioms udpSockets_add_exact

end StackGlue.Poll
