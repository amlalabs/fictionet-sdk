import FictionetStack.Groups.sockets_udp_UdpSockets_grow
import StackProofs.Lemmas.UdpNotGrown
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse

/-! # A UDP table that grew

Growing puts one unbound row and one free entry after the others, or it leaves the table as it reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim
open StackEffect.StorageSliceVec (UdpGrown UdpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `after` is the table `before` with one more row when `more`, which a handle can name. -/
structure UdpTableGrown (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) (more : Bool) :
    Prop where
  fields : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries }
  storage : UdpGrown udp before.udp.rows before.entries more after.udp.rows after.entries
  width : more = true → ∀ rows, (udpRowsOf udp).count before.udp.rows = ok rows → ∃ row, sockets.row_u32 rows = ok (some row)

theorem UdpTableGrown.same (rows : RowsLawful (udpRowsOf udp)) (table : UdpSocks) : UdpTableGrown udp table table false :=
  ⟨rfl, StackGlue.Poll.UdpGrown.refused rows _ _, nofun⟩

/-- `grow` answers whether there is one more row. -/
theorem udpSockets_grow_exact (rows : RowsLawful (udpRowsOf udp)) (memory : UdpMemoryLaws udp) {before : UdpSocks}
    {capacity : Usize} (counted : (udpRowsOf udp).count before.udp.rows = ok capacity) :
    ∃ more after, sockets.udp.UdpSockets.grow udp before = ok (more, after) ∧ UdpTableGrown udp before after more := by
  obtain ⟨width, named⟩ : ∃ width, sockets.row_u32 capacity = ok width := by
    unfold sockets.row_u32
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  unfold sockets.udp.UdpSockets.grow sockets.udp.UdpSockets.rows
  simp only [counted, named, Std.bind_ok]
  cases width with
  | none => exact ⟨false, before, rfl, .same rows before⟩
  | some row =>
    obtain ⟨more, rows, entries, ran, grown⟩ := memory.grow before.udp.rows before.entries
    simp only [core.option.Option.is_some, ran, Std.bind_ok, uncurry_apply_pair]
    exact ⟨more, { before with udp := { before.udp with rows }, entries }, rfl, rfl, grown, fun _ _ again =>
      ⟨row, Library.ok_inj (counted.symm.trans again) ▸ named⟩⟩

/-- The rows after it grew. -/
theorem UdpTableGrown.count {before after : UdpSocks} {more : Bool} (grown : UdpTableGrown udp before after more)
    {capacity : Usize} (counted : (udpRowsOf udp).count before.udp.rows = ok capacity) :
    ∃ larger, (udpRowsOf udp).count after.udp.rows = ok larger ∧ larger.val = capacity.val + more.toNat := by
  obtain ⟨_, length, rows, -⟩ := grown.storage.rows
  obtain ⟨larger, now, many, -⟩ := rows capacity counted
  exact ⟨larger, now, length ▸ many⟩

/-- A table keeps what is known of its entries when it grows: the new entry is free, and its row sends nothing. -/
theorem UdpTableGrown.occupied {before after : UdpSocks} {more : Bool} (grown : UdpTableGrown udp before after more)
    {capacity larger : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (counted : (udpRowsOf udp).count after.udp.rows = ok larger) : UdpSocketOccupiedTable udp after larger := by
  obtain ⟨added, length, rows, fresh⟩ := grown.storage.rows
  obtain ⟨_, now, many, reads⟩ := rows capacity table.rowCount
  cases Library.ok_inj (now.symm.trans counted)
  obtain ⟨old, read, size, occupied, facts⟩ := table.backing
  obtain ⟨new, readNew, is⟩ := grown.storage.entries old read
  have count : after.count = before.count := by rw [grown.fields]
  have set : after.set = before.set := by rw [grown.fields]
  refine ⟨counted, ⟨new, readNew, ?_, ?_, fun i entry inside found => ?_⟩, ?_, fun entries again => ?_,
    fun entries again i entry found unnamed sock row => ?_⟩
  · rw [Slice.length, is, List.length_append, List.length_replicate, many, length, ← size, Slice.length]
  · rw [count, occupied, is]
    simp [udpOccupiedCount, List.countP_replicate, udpEntryOccupied, sockets.UdpEntry.EMPTY]
  · rw [slice_getElem?_eq_val, is] at found
    have old_ : old.val.length = capacity.val := size
    by_cases below : i.val < capacity.val
    · rw [List.getElem?_append_left (old_ ▸ below), ← slice_getElem?_eq_val] at found
      have fact := facts i entry below found
      rw [set, reads, ite_eq_left below]
      exact fact
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at found
      split at found
      · obtain rfl := Option.some.inj found
        simp only [sockets.UdpEntry.EMPTY]
        refine ⟨trivial, fun sock row => ?_⟩
        rw [reads, ite_eq_right below] at row
        rw [(fresh sock (List.mem_of_getElem? (Library.ok_inj row))).unbound]
        rfl
      · cases found
  · cases more with
    | false => simpa [many, length] using table.few
    | true =>
      obtain ⟨row, named⟩ := grown.width rfl capacity table.rowCount
      have below : row.val < 2 ^ 32 := row.hBounds
      rw [row_u32_cast_back named, U32.cast_Usize_val_eq] at many
      exact many.trans_le (by simpa [length] using below)
  · cases Library.ok_inj (readNew.symm.trans again)
    rw [grown.fields, is, List.countP_append, ← table.leaving old read]
    simp [List.countP_replicate, udpEntryLeaving, sockets.UdpEntry.EMPTY]
  · cases Library.ok_inj (readNew.symm.trans again)
    rw [reads] at row
    split at row
    · next below =>
      rw [slice_getElem?_eq_val, is, List.getElem?_append_left (size ▸ below : i.val < old.length), ← slice_getElem?_eq_val] at found
      exact table.unbound old read i entry found unnamed sock row
    · exact (fresh sock (List.mem_of_getElem? (Library.ok_inj row))).off.1

/-- The row at `at_` is free: its entry can name one more socket, and it is bound to nothing and has nothing to send. -/
structure UdpRowFree (udp : sockets.UdpMemory UM UE U P Rows Addr) (table : UdpSocks) (at_ : Usize) : Prop where
  entry : ∃ entries e, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
    entries[at_]? = some e ∧ e.state = .Free ∧ e.generation < core.num.U32.MAX
  row : ∃ row, (udpRowsOf udp).row table.udp.rows at_ = ok (some row) ∧ row.port = 0#u16 ∧ row.tx.len = 0#usize

/-- The row a table grew by is free. -/
theorem UdpTableGrown.free {before after : UdpSocks} (grown : UdpTableGrown udp before after true) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) : UdpRowFree udp after capacity := by
  obtain ⟨added, length, rows, fresh⟩ := grown.storage.rows
  obtain ⟨_, _, _, reads⟩ := rows capacity table.rowCount
  obtain ⟨old, read, size, -⟩ := table.backing
  obtain ⟨new, now, is⟩ := grown.storage.entries old read
  obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp length
  have unbound := fresh row List.mem_cons_self
  refine ⟨⟨new, .EMPTY, now, ?_, by simp only [sockets.UdpEntry.EMPTY], by simp only [sockets.UdpEntry.EMPTY]; decide⟩,
    row, by simp [reads], unbound.off.1, unbound.idle.2⟩
  rw [slice_getElem?_eq_val, is, ← size]
  simp [Slice.length]

#print axioms udpSockets_grow_exact
#print axioms UdpTableGrown.occupied

end StackGlue.Poll
