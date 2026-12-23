import StackProofs.Top.Glue.PollPublicUdpSplitSendState

/-! # One native write of the UDP socket table

The translated calls write the entries and the rows through `as_mut` and `row_mut`.
These read what is there after. -/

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

theorem udpList_set_opt {α : Type} (l : List α) (i : Nat) (x : α) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih => cases i <;> simp_all

/-- What `row_of` answers, read off the entries. -/
theorem udpRow_of_eq {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {entries : Slice sockets.UdpEntry} (read : (entriesOf udp).as_ref table.entries = ok entries)
    (handle : sockets.UdpHandle) :
    sockets.udp.UdpSockets.row_of udp table handle =
      ok (match entries.val[handle.row.val]? with
        | some entry => if entry.tag = handle.tag then .Ok (UScalar.cast .Usize handle.row) else .Err ()
        | none => .Err ()) := by
  have row : (UScalar.cast UScalarTy.Usize handle.row).val = handle.row.val := by scalar_tac
  unfold sockets.udp.UdpSockets.row_of
  simp only [lift, Std.bind_ok, read, core.slice.Slice.get]
  have at_ : entries[UScalar.cast UScalarTy.Usize handle.row]? = entries.val[handle.row.val]? := by
    show entries.val[(UScalar.cast UScalarTy.Usize handle.row).val]? = _
    rw [row]
  rw [at_]
  cases entries.val[handle.row.val]? with
  | none => rfl
  | some entry => dsimp only; split <;> rfl

/-- A handle that names a socket selects its entry. -/
theorem udpSplitEntryAt_of_row_of {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {entries : Slice sockets.UdpEntry}
    (read : (entriesOf udp).as_ref table.entries = ok entries)
    (named : sockets.udp.UdpSockets.row_of udp table handle = ok (.Ok slot)) :
    ∃ entry, UdpSplitEntryAt udp table handle slot entry := by
  have row : (UScalar.cast UScalarTy.Usize handle.row).val = handle.row.val := by scalar_tac
  have ran := named
  rw [udpRow_of_eq read] at ran
  cases h : entries.val[handle.row.val]? with
  | none => rw [h] at ran; cases Library.ok_inj ran
  | some entry =>
    rw [h] at ran
    dsimp only at ran
    split at ran
    · rename_i tag
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj ran)
      exact ⟨entry, named, row, ⟨entries, read, by rw [row]; exact h⟩, tag⟩
    · cases Library.ok_inj ran

theorem UdpSplitEntryAt.unique {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {handle : sockets.UdpHandle} {slot slot' : Usize} {entry entry' : sockets.UdpEntry}
    (a : UdpSplitEntryAt udp table handle slot entry) (b : UdpSplitEntryAt udp table handle slot' entry') :
    slot' = slot ∧ entry' = entry := by
  obtain rfl : slot' = slot := UScalar.eq_of_val_eq (b.row.trans a.row.symm)
  obtain ⟨es, read, at_⟩ := a.read
  obtain ⟨es', read', at'⟩ := b.read
  obtain rfl := Library.ok_inj (read.symm.trans read')
  exact ⟨rfl, Option.some.inj (at'.symm.trans at_)⟩

/-- The write the translated calls make. -/
theorem udpSplitEntryWritten_of_back {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UE}
    {entries : Slice sockets.UdpEntry} {back : Slice sockets.UdpEntry → UE}
    (read : (entriesOf udp).as_ref before = ok entries)
    (keep : ∀ s : Slice sockets.UdpEntry, s.length = entries.length → (entriesOf udp).as_ref (back s) = ok s)
    {slot : Usize} {entry : sockets.UdpEntry} (at_ : entries.val[slot.val]? = some entry)
    (next : sockets.UdpEntry) :
    UdpSplitEntryWritten udp before (back (entries.set_opt slot (some next))) slot entry next :=
  ⟨entries, _, read, keep _ (by simp [Slice.length, Slice.set_opt_val_eq]), at_, by
    rw [Slice.set_opt_val_eq, udpList_set_opt]⟩

/-- The place written holds `next` after the write. -/
theorem UdpSplitEntryWritten.now {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UE} {slot : Usize}
    {entry next : sockets.UdpEntry} (written : UdpSplitEntryWritten udp before after slot entry next) :
    ∃ new, (entriesOf udp).as_ref after = ok new ∧ new.val[slot.val]? = some next := by
  obtain ⟨old, new, _, readNew, at_, isNew⟩ := written
  exact ⟨new, readNew, by rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1⟩

/-- A handle selects the entry written on its row, when the tag is kept. -/
theorem UdpSplitEntryWritten.selects {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {entry next : sockets.UdpEntry}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (written : UdpSplitEntryWritten udp before.entries after.entries slot entry next) (tag : next.tag = entry.tag) :
    UdpSplitEntryAt udp after handle slot next := by
  obtain ⟨old, new, readOld, readNew, at_, isNew⟩ := written
  have inside : slot.val < old.val.length := (List.getElem?_eq_some_iff.1 at_).1
  have now : new.val[slot.val]? = some next := by rw [isNew]; exact List.getElem?_set_self inside
  have named : sockets.udp.UdpSockets.row_of udp after handle = ok (.Ok slot) := by
    rw [udpRow_of_eq readNew, ← selected.row, now]
    dsimp only
    rw [ite_eq_left (tag.trans selected.tag)]
    exact congrArg (fun s => ok (core.result.Result.Ok s))
      (UScalar.eq_of_val_eq ((by scalar_tac : (UScalar.cast UScalarTy.Usize handle.row).val = handle.row.val).trans
        selected.row.symm))
  exact ⟨named, selected.row, ⟨new, readNew, now⟩, tag.trans selected.tag⟩

/-- A write on another place keeps what a handle selects. -/
theorem UdpSplitEntryWritten.selects_other {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpSocks}
    {handle : sockets.UdpHandle} {slot at_ : Usize} {entry e next : sockets.UdpEntry}
    (selected : UdpSplitEntryAt udp before handle slot entry)
    (written : UdpSplitEntryWritten udp before.entries after.entries at_ e next) (other : slot ≠ at_) :
    UdpSplitEntryAt udp after handle slot entry := by
  obtain ⟨old, new, readOld, readNew, _, isNew⟩ := written
  obtain ⟨es, read, here⟩ := selected.read
  obtain rfl := Library.ok_inj (readOld.symm.trans read)
  have apart : at_.val ≠ slot.val := fun h => other (UScalar.eq_of_val_eq h.symm)
  have now : new.val[slot.val]? = some entry := by rw [isNew, List.getElem?_set_ne apart]; exact here
  have named : sockets.udp.UdpSockets.row_of udp after handle = ok (.Ok slot) := by
    have ran := selected.selected
    rw [udpRow_of_eq readOld, ← selected.row, here] at ran
    rw [udpRow_of_eq readNew, ← selected.row, now]
    exact ran
  exact ⟨named, selected.row, ⟨new, readNew, now⟩, selected.tag⟩

/-- Writing back a row as it was. -/
theorem udpSplitRowsSame_of_back {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp))
    {rows : Rows} {slot : Usize} {row : Socket U P} {back : Option (Socket U P) → Rows}
    (mutable : (rowsOf udp).row_mut rows slot = ok (some row, back)) :
    UdpSplitRowsSame udp rows (back (some row)) := by
  obtain ⟨o, b, read, mutable'⟩ := laws.1 rows slot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutable.symm.trans mutable'))
  obtain ⟨count, each⟩ := laws.2.1 rows slot row back mutable row
  refine ⟨count, fun j => ?_⟩
  by_cases h : j = slot
  · subst h; exact (each j).trans ((ite_eq_left rfl).trans read.symm)
  · exact (each j).trans (ite_eq_right h)

/-- Writing another row in its place. -/
theorem udpSplitRowWritten_of_back {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp))
    {rows : Rows} {slot : Usize} {row : Socket U P} {back : Option (Socket U P) → Rows}
    (mutable : (rowsOf udp).row_mut rows slot = ok (some row, back)) (next : Socket U P) :
    UdpSplitRowWritten udp rows (back (some next)) slot row next := by
  obtain ⟨o, b, read, mutable'⟩ := laws.1 rows slot
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutable.symm.trans mutable'))
  obtain ⟨count, each⟩ := laws.2.1 rows slot row back mutable next
  exact ⟨read, (each slot).trans (ite_eq_left rfl), count, fun j h => (each j).trans (ite_eq_right h)⟩

/-- The addresses and the check do not depend on the row's send queue. -/
theorem udpSplitEnds_tx {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks} {row : Socket U P}
    {RS MS : Usize} {st : fictionet_stack.Stack RS MS} {to_ : sockets.udp.UdpTo} {len : Usize} (tx : Queue U P) :
    udpSplitEnds udp table st { row with tx := tx } to_ len = udpSplitEnds udp table st row to_ len := rfl

/-- What native code finds for a send depends on the table's sizes and on the row without its
send queue. -/
theorem udpSendEnds_tx {udp : sockets.UdpMemory UM UE U P Rows Addr} (table : UdpSocks) (rows : Rows) (entries : UE)
    {R MB : Usize} (st : Stack R MB) (mode : fictionet_interface_datagrams.DfMode) (row : Socket U P) (tx : Queue U P)
    (to_ : sockets.udp.UdpTo) (len : Usize) :
    udpSendEnds udp { table with udp := { table.udp with rows := rows }, entries := entries } st mode
      { row with tx := tx } to_ len = udpSendEnds udp table st mode row to_ len := by
  cases mode <;> rfl

end StackGlue.Poll
