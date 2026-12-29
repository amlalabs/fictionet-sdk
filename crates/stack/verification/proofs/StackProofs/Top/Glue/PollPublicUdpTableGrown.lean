import FictionetStack.Groups.sockets_udp_UdpSockets_grow
import StackProofs.Lemmas.UdpNotGrown
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

/-! # A UDP table that grew

Growing puts one unbound row and one free entry after the others, or it leaves the table as it reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `after` is the table `before` with one more row when `more`, whose queues have the sizes the table keeps. -/
structure UdpTableGrown (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) (more : Bool) :
    Prop where
  fields : after = { before with udp := { before.udp with rows := after.udp.rows }, entries := after.entries }
  storage : UdpGrown udp { sockets := 1#usize, entries := before.queue_entries, payload_bytes := before.queue_bytes }
    before.udp.rows before.entries more after.udp.rows after.entries
  /-- A new row's queues are no longer than any queue the layer takes. -/
  fits : more = true → before.queue_entries.val ≤ Usize.max / 2 ∧ before.queue_bytes.val ≤ Usize.max / 2

/-- `grow` answers whether there is one more row. A handle can name it. -/
theorem udpSockets_grow_exact (rows : RowsLawful (udpRowsOf udp)) (law : UdpGrowLawful udp) {before : UdpSocks}
    {capacity : Usize} (counted : (udpRowsOf udp).count before.udp.rows = ok capacity) :
    ∃ more after, sockets.udp.UdpSockets.grow udp before = ok (more, after) ∧ UdpTableGrown udp before after more ∧
      (more = true → ∃ row, sockets.row_u32 capacity = ok (some row)) := by
  obtain ⟨width, named⟩ : ∃ width, sockets.row_u32 capacity = ok width := by
    unfold sockets.row_u32
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  unfold sockets.udp.UdpSockets.grow sockets.udp.UdpSockets.rows
  obtain ⟨half, halved, is⟩ := half_max
  simp only [counted, named, halved, Std.bind_ok]
  split
  · exact ⟨false, before, rfl, ⟨rfl, .refused rows _ _ _, nofun⟩, nofun⟩
  · next fits =>
    obtain ⟨more, rows, entries, ran, grown⟩ := law _ before.udp.rows before.entries
    simp only [core.option.Option.is_none, Bool.or_eq_true, decide_eq_true_eq, not_or, UScalar.lt_equiv, is, Nat.not_lt]
      at fits
    refine ⟨more, { before with udp := { before.udp with rows }, entries }, ?_, ⟨rfl, grown, fun _ => ⟨fits.1.2, fits.2⟩⟩,
      fun _ => ?_⟩
    · simp only [ran, Std.bind_ok, uncurry_apply_pair]
    · cases width with
      | none => exact (fits.1.1 rfl).elim
      | some row => exact ⟨row, rfl⟩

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
  refine ⟨counted, new, readNew, ?_, ?_, fun i entry inside found => ?_⟩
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

#print axioms udpSockets_grow_exact
#print axioms UdpTableGrown.occupied

end StackGlue.Poll
