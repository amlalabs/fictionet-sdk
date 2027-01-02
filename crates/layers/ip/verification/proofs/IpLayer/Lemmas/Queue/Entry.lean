import IpLayer.Lemmas.Queue.Index
import IpLayer.Inv.Owes
import FictionetLayerIp.Groups.icmp_Icmp_first_bytes
import FictionetLayerIp.Groups.icmp_Icmp_message_bytes

/-! # The entry of a message in its place of the ring, read and written over

`Entry mem q ms bs at_ r m`: the place `at_` has the entry `r`, which describes the message `m`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReroute

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ms : Slice icmp.Message} {bs : Slice U8} {at_ : Usize} {r : icmp.Message}
  {m : OwedMessage} {held older newer : List OwedMessage}

structure Entry (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ms : Slice icmp.Message) (bs : Slice U8) (at_ : Usize) (r : icmp.Message) (m : OwedMessage) : Prop where
  queue : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms
  bytes : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs
  stored : ms.val[at_.val]? = some r
  fits : r.offset.val + r.len.val ≤ bs.length
  message : m = messageAt r bs

theorem Entry.long (entry : Entry mem q ms bs at_ r m) : m.bytes.length = r.len.val :=
  entry.message ▸ messageAt_length entry.fits

theorem Entry.read (entry : Entry mem q ms bs at_ r m) : Slice.index_usize ms at_ = ok r := by
  obtain ⟨below, is⟩ := List.getElem?_eq_some_iff.mp entry.stored
  obtain ⟨_, run, same⟩ := ok_of_spec (Slice.index_usize_spec ms at_ below)
  rw [run, same, is]

/-- `Icmp::message_bytes` reads the octets of the message. -/
theorem Entry.message_bytes (entry : Entry mem q ms bs at_ r m) :
    ∃ octets, icmp.Icmp.message_bytes mem q at_ = ok octets ∧ wire octets.val = m.bytes := by
  have fits := entry.fits
  have whole := bs.property
  obtain ⟨stop, add, stopv⟩ := ok_of_spec (Usize.add_spec (x := r.offset) (y := r.len) (by simp only [Slice.length] at fits; omega))
  have stopv : stop.val = r.offset.val + r.len.val := stopv
  obtain ⟨octets, run, is, _⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := r.offset, «end» := stop } bs (by show r.offset.val ≤ stop.val; omega) (by show stop.val ≤ _; omega))
  refine ⟨octets, ?_, ?_⟩
  · simp only [icmp.Icmp.message_bytes, entry.queue, entry.bytes, bind_ok, entry.read, add]
    exact run
  · rw [entry.message, is]
    simp only [List.slice, stopv, Nat.add_sub_cancel_left, messageAt]

/-- `Icmp::first_bytes` reads those of the first message. -/
theorem Entry.first_bytes (entry : Entry mem q ms bs q.start r m) :
    ∃ octets, icmp.Icmp.first_bytes mem q = ok octets ∧ wire octets.val = m.bytes := entry.message_bytes

/-- The entry of a message owed. -/
theorem Holds.entry (holds : Holds mem q (older ++ m :: newer)) {i : Usize} (is : i.val = older.length) :
    ∃ ms bs front place r, HoldsSlices mem q (older ++ m :: newer) ms bs front ∧ icmp.Icmp.place mem q i = ok place ∧
      place.val = (q.start.val + older.length) % q.count.val ∧ Entry mem q ms bs place r m ∧
      r.offset.val = front + octets older := by
  obtain ⟨ms, bs, front, slices⟩ := holds.slices
  have length := holds.held_len
  have most := holds.len_le
  simp only [List.length_append, List.length_cons] at length
  obtain ⟨place, run, at_⟩ := place_spec mem q i holds.start_lt (by omega) holds.count_twice
  rw [is] at at_
  obtain ⟨r, stored, offset, fits, message⟩ := slices.row.entry
  rw [Nat.zero_add, ← at_] at stored
  exact ⟨ms, bs, front, place, r, slices, run, at_, ⟨slices.queue_ref, slices.bytes_ref, stored, fits, message⟩, offset⟩

/-- An entry is written over. -/
theorem entry_write (laws : MemLaws mem) (queue : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (inside : at_.val < ms.length) (r' : icmp.Message) :
    ∃ back ms', mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue = ok (ms, back) ∧ Slice.update ms at_ r' = ok ms' ∧
      mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref (back ms') = ok ms' ∧ ms'.length = ms.length ∧
      ms'.val = ms.val.set at_.val r' := by
  obtain ⟨back, lent, reads⟩ := laws.mutM q.queue ms queue
  obtain ⟨ms', set, is⟩ := ok_of_spec (Slice.update_spec ms at_ r' inside)
  have is : ms'.val = ms.val.set at_.val r' := by rw [is, Slice.set_val_eq]
  have length : ms'.length = ms.length := by simp only [Slice.length, is, List.length_set]
  exact ⟨back, ms', lent, set, reads ms' length, length, is⟩

/-- The other places of the ring keep their entries. -/
theorem entry_other {start count i j : Nat} (is : at_.val = (start + i) % count) (first : i < count) (second : j < count)
    (other : j ≠ i) : (ms.val.set at_.val r)[(start + j) % count]? = ms.val[(start + j) % count]? := by
  rw [List.getElem?_set_ne]
  rw [is]
  exact fun same => other (ring_index_inj _ _ _ _ first second same).symm

/-- The message of a place now goes as `r'` says; its octets stay. -/
theorem Holds.set (laws : MemLaws mem) (holds : Holds mem q (older ++ m :: newer)) (entry : Entry mem q ms bs at_ r m)
    (is : at_.val = (q.start.val + older.length) % q.count.val) {r' : icmp.Message} (offset : r'.offset = r.offset)
    (len : r'.len = r.len) (sound : (messageAt r' bs).Sound) (begun : older ≠ [] → r'.gone.val = 0) :
    ∃ queue, (do
        let (s, back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
        let s ← Slice.update s at_ r'
        ok (back s)) = ok queue ∧ Holds mem { q with queue } (older ++ messageAt r' bs :: newer) := by
  obtain ⟨ms₀, bs₀, front, slices⟩ := holds.slices
  cases Library.ok_inj (slices.queue_ref.symm.trans entry.queue)
  cases Library.ok_inj (slices.bytes_ref.symm.trans entry.bytes)
  have length := holds.held_len
  have most := holds.len_le
  have there : at_.val < ms.length := (List.getElem?_eq_some_iff.mp entry.stored).1
  obtain ⟨back, ms', lent, set, reads, same, msv⟩ := entry_write laws entry.queue there r'
  have long : (messageAt r' bs).bytes.length = m.bytes.length := by
    rw [entry.long, messageAt_length (by rw [offset, len]; exact entry.fits), len]
  refine ⟨back ms', by simp only [lent, bind_ok, uncurry_apply_pair, set], { holds with
    held_len := by simpa using length
    sound := by
      have all := holds.sound
      simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at all ⊢
      exact ⟨all.1, sound, all.2.2⟩
    begun := by
      have all := holds.begun
      cases older with
      | nil => exact all
      | cons first rest =>
        simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq] at all ⊢
        exact ⟨all.1, begun (List.cons_ne_nil _ _), all.2.2⟩
    packed := by simpa [long] using holds.packed
    slices := ⟨ms', bs, front, { slices with
      queue_ref := reads
      message_room := same ▸ slices.message_room
      row := slices.row.set (fun j inside other => ?_) (r := r) ?_ ?_ offset len
      tail := by simpa [long] using slices.tail
      empty := by simp }⟩ }⟩
  · simp only [List.length_append, List.length_cons] at inside length
    rw [Nat.zero_add, msv]
    exact entry_other is (by omega) (by omega) other
  · rw [Nat.zero_add, ← is]
    exact entry.stored
  · rw [Nat.zero_add, ← is, msv]
    exact List.getElem?_set_self there

end IpLayerQueue
