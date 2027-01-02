import StackProofs.Effect.Sockets.TcpAdd
import StackProofs.Effect.Sockets.TcpFreeRow
import StackProofs.Effect.Sockets.TcpGrow
import StackProofs.Effect.Sockets.TcpName
import FictionetStack.Groups.sockets_SocketSet_add_tcp

/-! # The row `add_tcp` takes

`add` grows the table when it has to (`larger`), gives a free row memory where a row takes its memory at an open
(`fitted`), and names that row (`add_tcp_taken`). Without a row it refuses (`add_tcp_refused`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackGlue.Poll
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE B G C O UE U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
variable {buffers : sockets.layout.TcpBuffers}
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `fitted` is the table `larger` after its row `found` got memory, where a row takes its memory at an open. -/
inductive TcpRowGiven (tcp : sockets.TcpMemory TM TE B G C O) (larger : Table) (buffers : sockets.layout.TcpBuffers) : Option Usize → Table → Prop
  | kept {found} (keeps : tcp.AT_OPEN = ok false) : TcpRowGiven tcp larger buffers found larger
  | full (gives : tcp.AT_OPEN = ok true) : TcpRowGiven tcp larger buffers none larger
  | fitted {at_ places found host} (gives : tcp.AT_OPEN = ok true)
      (free : sockets.tcp.TcpSockets.free tcp larger at_ = ok true)
      (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
      (fitted : TcpRowFitted tcp larger.host at_ places found host) : TcpRowGiven tcp larger buffers found { larger with host }

/-- The entries are as `add` found them, but for the row it took. -/
theorem TcpRowGiven.entries {larger fitted : Table} {found} (given : TcpRowGiven tcp larger buffers found fitted) :
    fitted.entries = larger.entries := by cases given <;> rfl

/-- Memory changes the host alone. -/
theorem TcpRowGiven.only {larger fitted : Table} {found} (given : TcpRowGiven tcp larger buffers found fitted) :
    ∃ host, fitted = { larger with host } := by cases given <;> exact ⟨_, rfl⟩

theorem TcpRowGiven.count {larger fitted : Table} {found} (given : TcpRowGiven tcp larger buffers found fitted) :
    fitted.count = larger.count := by cases given <;> rfl

/-- The row `first_free` finds is free. -/
theorem free_of_first_free {table : Table} (sized : TcpTableSized tcp table) {at_}
    (found : sockets.tcp.TcpSockets.first_free tcp table = ok (some at_)) :
    sockets.tcp.TcpSockets.free tcp table at_ = ok true := by
  obtain ⟨_, _, counted, read, -⟩ := sized
  obtain ⟨_, again, first⟩ := tcpSockets_first_free_spec ((tcpSockets_rows_eq ..).trans counted) read
  cases Library.ok_inj (found.symm.trans again)
  exact first.2.1

/-- The row `free_row` finds is free. -/
theorem free_of_free_row (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) {table : Table}
    (sized : TcpTableSized tcp table) {least at_}
    (found : sockets.tcp.TcpSockets.free_row tcp table least = ok (some at_)) :
    sockets.tcp.TcpSockets.free tcp table at_ = ok true := by
  obtain ⟨rows, _, counted, read, -⟩ := sized
  obtain ⟨_, again, picked⟩ := tcpSockets_free_row_spec laws ((tcpSockets_rows_eq ..).trans counted) read least
  cases Library.ok_inj (found.symm.trans again)
  obtain ⟨_, suits, -⟩ := picked
  exact suits.free

/-- The row that a table grew is free. -/
theorem free_of_grown {before larger : Table} (sized : TcpTableSized tcp before)
    (grown : TcpTableGrown tcp before larger true) {rows} (counted : sockets.tcp.TcpSockets.rows tcp before = ok rows) :
    sockets.tcp.TcpSockets.free tcp larger rows = ok true := by
  obtain ⟨_, entries, again, read, length, -⟩ := sized
  cases Library.ok_inj (((tcpSockets_rows_eq ..).symm.trans counted).symm.trans again)
  obtain ⟨now, readNow, is⟩ := grown.storage.entries _ read
  obtain ⟨_, free, whether⟩ := tcpSockets_free_iff (table := larger) (at_ := rows) readNow
  refine free.trans (congrArg ok (whether.mpr ⟨.EMPTY, ?_, ?_, ?_⟩))
  · rw [slice_getElem?_eq_val, is, List.getElem?_append_right length.le, ← length]
    simp [Slice.length]
  all_goals rw [sockets.TcpEntry.EMPTY]
  exact (by decide : 0 < 2 ^ 32 - 1)

/-- The row that `add` goes on with was free in the table, once that grew where it had to. -/
theorem TcpRowFound.took (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : TcpMemoryLaws tcp) {before larger mid : Table} {found} (sized : TcpTableSized tcp before)
    (looked : TcpRowFound tcp before buffers larger found mid) :
    ∃ more, TcpTableGrown tcp before larger more ∧ TcpRowGiven tcp larger buffers found mid ∧
      ∀ at_, found = some at_ → sockets.tcp.TcpSockets.free tcp larger at_ = ok true := by
  have grew {larger more} := tcpSockets_grown (before := before) (after := larger) (more := more) laws.rows memory
  cases looked with
  | kept keeps free =>
    exact ⟨_, .same laws.rows _, .kept keeps, fun at_ is => free_of_free_row laws sized (is ▸ free)⟩
  | free gives _ free asked fit =>
    have free := free_of_first_free sized free
    exact ⟨_, .same laws.rows _, .fitted gives free asked fit, fun at_ is => fit.row is ▸ free⟩
  | full gives _ _ ran => exact ⟨_, grew gives ran, .full gives, nofun⟩
  | made gives many _ ran asked fit =>
    have free := free_of_grown sized (grew gives ran) many
    exact ⟨_, grew gives ran, .fitted gives free asked fit, fun at_ is => fit.row is ▸ free⟩

/-- Where rows keep the memory they came with, the table does not grow. -/
theorem TcpRowFound.keeps {before larger mid : Table} {found} (looked : TcpRowFound tcp before buffers larger found mid)
    (keeps : tcp.AT_OPEN = ok false) : larger = before := by
  cases looked with
  | kept | free => rfl
  | full gives | made gives => cases Library.ok_inj (keeps.symm.trans gives)

/-- Past a row whose place has no `u32` number, no place has one. -/
theorem row_u32_narrow {low high : Usize} (narrow : sockets.row_u32 low = ok none) (le : low.val ≤ high.val) :
    sockets.row_u32 high = ok none := by
  unfold sockets.row_u32 at narrow ⊢
  simp only [lift, Std.bind_ok] at narrow ⊢
  split at narrow
  · rename_i past
    exact ite_eq_left (show high.val > _ from Nat.lt_of_lt_of_le past le)
  · cases Library.ok_inj narrow

/-- The place of a row number has a number. -/
theorem row_u32_of_cast (r : U32) : ∃ row, sockets.row_u32 (UScalar.cast .Usize r) = ok (some row) := by
  unfold sockets.row_u32
  simp only [lift, Std.bind_ok]
  rw [ite_eq_right (by
    show ¬ (UScalar.cast UScalarTy.Usize r).val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX).val
    rw [U32.cast_Usize_val_eq, U32.cast_Usize_val_eq, show core.num.U32.MAX.val = 2 ^ 32 - 1 from rfl]
    have : r.val < 2 ^ 32 := r.hBounds
    omega)]
  exact ⟨_, rfl⟩

/-- A handle can name the row that `add` goes on with. -/
theorem TcpRowFound.answered (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (memory : TcpMemoryLaws tcp) (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) {before larger mid after : Table} {at_ e}
    (sized : TcpTableSized tcp before) (looked : TcpRowFound tcp before buffers larger (some at_) mid) :
    sockets.tcp.TcpSockets.name tcp mid at_ ≠ ok (.Err e, after) := fun ran => by
  obtain ⟨_, grown, given, open_⟩ := looked.took laws memory sized
  obtain ⟨rows, now, _, readNow, length, most⟩ := grown.sized sized
  obtain ⟨_, again, whether⟩ := tcpSockets_free_iff (at_ := at_) readNow
  obtain ⟨_, was, -⟩ := whether.mp (Library.ok_inj (again.symm.trans (open_ _ rfl)))
  obtain ⟨_, again, named⟩ := tcpSockets_name_ran entriesLaw ran
  cases Library.ok_inj (((congrArg _ given.entries).trans readNow).symm.trans again)
  cases named with
  | unnamed none_ =>
    rcases none_ with none_ | none_
    · cases was.symm.trans none_
    · have inside := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans was)).1 length
      obtain ⟨_, some_⟩ := row_u32_of_cast core.num.U32.MAX
      cases Library.ok_inj ((row_u32_narrow none_ (by
        rw [U32.cast_Usize_val_eq, show core.num.U32.MAX.val = 2 ^ 32 - 1 from rfl]
        omega)).symm.trans some_)

/-- An `add_tcp` is an `add` of the TCP table. -/
theorem add_tcp_iff {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {answer} :
    sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after) ↔
      sockets.tcp.TcpSockets.add tcp ss.tcp buffers = ok (answer, after.tcp) ∧ after = { ss with tcp := after.tcp } := by
  unfold sockets.SocketSet.add_tcp
  constructor
  · intro ran
    obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨add, rfl⟩
  · rintro ⟨add, is⟩
    rw [add, is, Std.bind_ok]
    rfl

/-- The handle that `add` answers has a tag other than 0, and the entry of its row is a new socket's. -/
theorem tcpSockets_add_named (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {before after : Table} {h : sockets.TcpHandle} (ran : sockets.tcp.TcpSockets.add tcp before buffers = ok (.Ok h, after)) :
    h.tag ≠ 0#u64 ∧ ∃ generation final, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok final ∧
      final[UScalar.cast .Usize h.row]? = some (newTcpEntry generation h.tag) := by
  obtain ⟨_, found, _, -, last⟩ := tcpSockets_add_ran ran
  cases found with
  | none => cases last.1
  | some at_ =>
    obtain ⟨_, -, named⟩ := tcpSockets_name_ran entriesLaw last
    cases named with
    | named row tag _ was _ left now =>
      subst row
      have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans was)).1
      exact ⟨tag, _, _, left, by rw [slice_getElem?_eq_val, now, List.getElem?_set_self inside]⟩

theorem add_tcp_named (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {h : sockets.TcpHandle}
    (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok h, after)) :
    h.tag ≠ 0#u64 ∧ ∃ generation final, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.tcp.entries = ok final ∧
      final[UScalar.cast .Usize h.row]? = some (newTcpEntry generation h.tag) :=
  tcpSockets_add_named entriesLaw (add_tcp_iff.mp ran).1

/-- Where rows keep the memory they came with, an `add_tcp` changes the entries alone, and their count. -/
theorem add_tcp_keeps_rows (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (keeps : tcp.AT_OPEN = ok false)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {answer}
    (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
    after = { ss with tcp := { ss.tcp with entries := after.tcp.entries, count := after.tcp.count } } := by
  obtain ⟨add, set⟩ := add_tcp_iff.mp ran
  obtain ⟨_, found, _, looked, last⟩ := tcpSockets_add_ran add
  cases looked with
  | kept =>
    cases found with
    | none => rw [set, last.2]
    | some _ =>
      obtain ⟨_, -, named⟩ := tcpSockets_name_ran entriesLaw last
      generalize after.tcp = left at named set
      cases named <;> rw [set]
  | free gives | full gives | made gives => cases Library.ok_inj (keeps.symm.trans gives)

/-- The row of `h` was free (`old`) in `larger`. In `after` it holds a new socket's entry, its generation one higher and
its tag the handle's, made of that generation, and every other entry is as it was. -/
structure TcpRowTaken (tcp : sockets.TcpMemory TM TE B G C O) (larger after : Table) (h : sockets.TcpHandle)
    (entries final : Slice sockets.TcpEntry) (old : sockets.TcpEntry) (generation : U32) : Prop where
  tag : h.tag ≠ 0#u64
  read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref larger.entries = ok entries
  left : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok final
  was : entries[UScalar.cast .Usize h.row]? = some old
  free : old.state = .Free
  grown : generation.val = old.generation.val + 1
  tagged : sockets.tag_of after.set generation = ok h.tag
  wrote : final.val = entries.val.set (UScalar.cast .Usize h.row : Usize).val (newTcpEntry generation h.tag)
  counted : after.count.val = larger.count.val + 1

section
variable {larger after : sockets.tcp.TcpSockets TM TE B G C O} {h : sockets.TcpHandle} {entries final : Slice sockets.TcpEntry} {old : sockets.TcpEntry}
  {generation : U32} (taken : TcpRowTaken tcp larger after h entries final old generation)
include taken

theorem TcpRowTaken.length : final.length = entries.length := by rw [Slice.length, taken.wrote, List.length_set]

theorem TcpRowTaken.now : final[UScalar.cast .Usize h.row]? = some (newTcpEntry generation h.tag) := by
  have inside := (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans taken.was)).1
  rw [slice_getElem?_eq_val, taken.wrote, List.getElem?_set_self inside]

theorem TcpRowTaken.others (i : Usize) (other : i ≠ UScalar.cast .Usize h.row) : final[i]? = entries[i]? := by
  rw [slice_getElem?_eq_val, slice_getElem?_eq_val, taken.wrote,
    List.getElem?_set_ne fun same => other (UScalar.eq_of_val_eq same.symm)]

end

/-- A free row that `name` answers a handle for is taken. -/
theorem TcpRowNamed.taken {larger fitted left : Table} {now : Slice sockets.TcpEntry} {at_ : Usize} {h : sockets.TcpHandle}
    (named : TcpRowNamed tcp fitted now at_ (.Ok h) left)
    (readNow : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref larger.entries = ok now)
    (open_ : sockets.tcp.TcpSockets.free tcp larger at_ = ok true) (count : fitted.count = larger.count) :
    at_ = UScalar.cast .Usize h.row ∧ left = { fitted with entries := left.entries, count := left.count } ∧
      ∃ final old generation, TcpRowTaken tcp larger left h now final old generation := by
  obtain ⟨_, again, whether⟩ := tcpSockets_free_iff (at_ := at_) readNow
  obtain ⟨old, was, free, -⟩ := whether.mp (Library.ok_inj (again.symm.trans open_))
  cases named with
  | named row tag tagged was' sum left is more =>
    subst row
    cases Option.some.inj (was.symm.trans was')
    exact ⟨rfl, rfl, _, old, _,
      { tag, read := readNow, left, was, free, grown := sum, tagged, wrote := is, counted := count ▸ more }⟩

/-- The entries of the table can be read, and the row of `h` is free in them, or it is past them, where a row takes its
memory at an open. -/
def TcpRowOpen (tcp : sockets.TcpMemory TM TE B G C O) (table : Table) (h : sockets.TcpHandle) : Prop :=
  ∃ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries ∧
    ((∃ e, entries[UScalar.cast .Usize h.row]? = some e ∧ e.state = .Free) ∨
      entries.length ≤ (UScalar.cast .Usize h.row : Usize).val ∧ tcp.AT_OPEN = ok true)

theorem TcpRowOpen.free {table : Table} {h : sockets.TcpHandle} (open_ : TcpRowOpen tcp table h)
    {entries : Slice sockets.TcpEntry} {e : sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries)
    (here : entries[UScalar.cast .Usize h.row]? = some e) : e.state = .Free := by
  obtain ⟨_, again, ⟨_, there, free⟩ | ⟨past, -⟩⟩ := open_ <;> cases Library.ok_inj (read.symm.trans again)
  · cases here.symm.trans there
    exact free
  · exact absurd (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1 (not_lt.mpr past)

section
variable (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp)
  (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (sized : TcpTableSized tcp ss.tcp)
include laws memory entriesLaw sized

/-- An `add_tcp` that answers a handle took a free row of the table, which grew where it had none. -/
theorem add_tcp_taken {h : sockets.TcpHandle} (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok h, after)) :
    ∃ larger fitted, TcpRowFound tcp ss.tcp buffers larger (some (UScalar.cast .Usize h.row)) fitted ∧
      after = { ss with tcp := { fitted with entries := after.tcp.entries, count := after.tcp.count } } ∧
      ∃ entries final old generation, TcpRowTaken tcp larger after.tcp h entries final old generation := by
  obtain ⟨add, set⟩ := add_tcp_iff.mp ran
  obtain ⟨larger, found, fitted, looked, last⟩ := tcpSockets_add_ran add
  obtain ⟨_, grown, given, open_⟩ := looked.took laws memory sized
  cases found with
  | none => cases last.1
  | some at_ =>
    obtain ⟨_, now, -, readNow, -⟩ := grown.sized sized
    obtain ⟨_, again, named⟩ := tcpSockets_name_ran entriesLaw last
    cases Library.ok_inj (((congrArg _ given.entries).trans readNow).symm.trans again)
    obtain ⟨rfl, is, taken⟩ := named.taken readNow (open_ _ rfl) given.count
    exact ⟨larger, fitted, looked, set.trans (by rw [← is]), now, taken⟩

/-- An `add_tcp` that refuses took no row, though the table may have grown. -/
theorem add_tcp_refused {e} (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Err e, after)) :
    ∃ larger, TcpRowFound tcp ss.tcp buffers larger none after.tcp := by
  obtain ⟨larger, found, fitted, looked, last⟩ := tcpSockets_add_ran (add_tcp_iff.mp ran).1
  cases found with
  | none => exact ⟨larger, last.2 ▸ looked⟩
  | some _ => exact (looked.answered laws memory entriesLaw sized last).elim

/-- The row was free, or the table had no such row. -/
theorem add_tcp_free {h : sockets.TcpHandle} (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok h, after)) :
    TcpRowOpen tcp ss.tcp h := by
  obtain ⟨_, _, looked, -, _, _, old, _, taken⟩ := add_tcp_taken laws memory entriesLaw sized ran
  obtain ⟨_, entries, -, read, -⟩ := id sized
  obtain ⟨more, grown, -⟩ := looked.took laws memory sized
  obtain ⟨_, readNow, is⟩ := grown.storage.entries _ read
  cases Library.ok_inj (taken.read.symm.trans readNow)
  have was := taken.was
  rw [slice_getElem?_eq_val, is] at was
  refine ⟨entries, read, (Nat.lt_or_ge _ entries.length).imp (fun inside => ⟨old, ?_, taken.free⟩) fun past => ⟨past, ?_⟩⟩
  · rwa [List.getElem?_append_left inside, ← slice_getElem?_eq_val] at was
  · cases more with
    | true => exact grown.gives rfl
    | false => exact absurd (List.getElem?_eq_some_iff.mp was).1 (by simpa using past)

/-- An entry that was not free is the same after `add_tcp`, whatever it answers. -/
theorem add_tcp_keeps_used {i : Usize} {e : sockets.TcpEntry} (used : e.state ≠ .Free) {answer}
    (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) {entries : Slice sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok entries)
    (here : entries[i]? = some e) :
    ∃ final, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.tcp.entries = ok final ∧ final[i]? = some e := by
  have there {larger more} (grown : TcpTableGrown tcp ss.tcp larger more) : ∃ now,
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref larger.entries = ok now ∧ now[i]? = some e := by
    obtain ⟨now, readNow, is⟩ := grown.storage.entries _ read
    rw [slice_getElem?_eq_val] at here
    exact ⟨now, readNow, by
      rw [slice_getElem?_eq_val, is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]⟩
  cases answer with
  | Err _ =>
    obtain ⟨_, looked⟩ := add_tcp_refused laws memory entriesLaw sized ran
    obtain ⟨_, grown, given, -⟩ := looked.took laws memory sized
    obtain ⟨now, readNow, here⟩ := there grown
    exact ⟨now, given.entries ▸ readNow, here⟩
  | Ok h =>
    obtain ⟨_, _, looked, -, _, final, _, _, taken⟩ := add_tcp_taken laws memory entriesLaw sized ran
    obtain ⟨_, grown, -⟩ := looked.took laws memory sized
    obtain ⟨_, readNow, here⟩ := there grown
    cases Library.ok_inj (taken.read.symm.trans readNow)
    refine ⟨final, taken.left, (taken.others i ?_).trans here⟩
    rintro rfl
    cases taken.was.symm.trans here
    exact used taken.free

end

end StackEffect
