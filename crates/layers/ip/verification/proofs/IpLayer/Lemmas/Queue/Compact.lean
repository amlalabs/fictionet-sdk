import IpLayer.Lemmas.Queue.Entry
import IpLayer.Lemmas.Queue.Move

/-! # A loop closes the gaps that messages leave in the ring

`Compacts mem q i stop kept rest`: the loop has looked at `i` messages of the ring. Of these `kept` stay, and the last of
their octets is in front of `stop`; it still looks at `rest`. Each step leaves the next message out (`Compacts.skip`) or keeps it
(`Compacts.move`), with another next hop if it gets one (`Compacts.hop`). At the end the ring holds what was kept
(`Compacts.keep`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReroute

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

structure Compacts (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (i stop : Nat) (kept rest : List OwedMessage) : Prop where
  start_lt : q.start.val < q.count.val
  len_le : q.len.val ≤ q.count.val
  count_twice : q.count.val + q.count.val ≤ Usize.max
  all : i + rest.length = q.len.val
  sound : ∀ m ∈ kept ++ rest, m.Sound
  begun : ∀ m ∈ (kept ++ rest).tail, m.gone = 0
  packed : Packed q.most.val (q.count.val - q.most.val) (longest q) (size mem q.bytes) ((kept ++ rest).map (·.bytes.length))
  longest_le : longest q ≤ 65576
  part : ∃ front next ms bs, Part mem q i front next kept rest ms bs ∧ stop = front + octets kept

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {i stop : Nat} {m : OwedMessage} {kept rest held older newer : List OwedMessage}

/-- Before the first message is looked at, all are to come. -/
theorem Holds.compacts (holds : Holds mem q held) {ms : Slice icmp.Message} {bs : Slice U8} {front : Nat}
    (slices : HoldsSlices mem q held ms bs front) : Compacts mem q 0 front [] held :=
  have all := holds.held_len
  { holds with
    all := by omega
    part := ⟨front, front, ms, bs, { slices with
      queue := slices.queue_ref, bytes := slices.bytes_ref, places := slices.message_room, before := trivial, after := slices.row
      behind := Nat.le_refl 0, most := by have := holds.len_le; omega, gap := Nat.le_refl _ }, rfl⟩ }

/-- The next message is left out. -/
theorem Compacts.skip (loop : Compacts mem q i stop kept (m :: rest)) : Compacts mem q (i + 1) stop kept rest := by
  have fewer : (kept ++ rest).Sublist (kept ++ m :: rest) := (List.sublist_cons_self m rest).append_left kept
  obtain ⟨front, next, ms, bs, part, ends⟩ := loop.part
  obtain ⟨r, _, _, _, rfl, after⟩ := part.after
  have all := loop.all
  have most := part.most
  have behind := part.behind
  have gap := part.gap
  simp only [List.length_cons] at all most
  exact { loop with
    all := by omega
    sound := fun m there => loop.sound m (fewer.subset there)
    begun := fun m there => loop.begun m (fewer.tail.subset there)
    packed := loop.packed.sub (fewer.map _)
    part := ⟨front, _, ms, bs, { part with after, behind := by omega, most := by omega, gap := by omega }, ends⟩ }

/-- The entry of the next message. -/
theorem Compacts.next (loop : Compacts mem q i stop kept (m :: rest)) {at_ : Usize} (is : at_.val = i) :
    ∃ ms bs place r, icmp.Icmp.place mem q at_ = ok place ∧ place.val = (q.start.val + i) % q.count.val ∧
      Entry mem q ms bs place r m := by
  obtain ⟨front, next, ms, bs, part, _⟩ := loop.part
  obtain ⟨r, stored, offset, fits, message, _⟩ := part.after
  have most := part.most
  simp only [List.length_cons] at most
  obtain ⟨place, run, placed⟩ := place_spec mem q at_ loop.start_lt (by omega) loop.count_twice
  rw [is] at placed
  exact ⟨ms, bs, place, r, run, placed, part.queue, part.bytes, placed ▸ stored, offset ▸ fits, message⟩

/-- The next message is kept: it moves behind those that stay. -/
theorem Compacts.move (laws : MemLaws mem) (loop : Compacts mem q i stop kept (m :: rest)) {from_ to_ at_ : Usize}
    (source : from_.val = (q.start.val + i) % q.count.val) (target : to_.val = (q.start.val + kept.length) % q.count.val)
    (end_ : at_.val = stop) :
    ∃ stop' queue bytes, icmp.Icmp.move_message mem q from_ to_ at_ = ok (stop', { q with queue, bytes }) ∧
      Written mem q.bytes bytes ∧ Compacts mem { q with queue, bytes } (i + 1) stop'.val (kept ++ [m]) rest := by
  obtain ⟨front, next, ms, bs, part, ends⟩ := loop.part
  obtain ⟨stop', queue, bytes, ms', bs', run, last, written, part'⟩ := part.move laws source target (end_.trans ends)
  have same : kept ++ [m] ++ rest = kept ++ m :: rest := by simp
  exact ⟨stop', queue, bytes, run, written, { loop with
    all := by have := loop.all; simp only [List.length_cons] at this ⊢; omega
    sound := same ▸ loop.sound
    begun := same ▸ loop.begun
    packed := same ▸ written.size ▸ loop.packed
    part := ⟨front, _, ms', bs', part', last⟩ }⟩

/-- The message kept last gets the next hop `hop`. -/
theorem Compacts.hop (laws : MemLaws mem) (loop : Compacts mem q i stop (kept ++ [m]) rest) {at_ : Usize}
    (is : at_.val = (q.start.val + kept.length) % q.count.val) {hop : fictionet_core.addresses.Address}
    (sound : ({ m with nextHop := addrOf hop } : OwedMessage).Sound) :
    ∃ queue, (do
        let (s, back) ← mem.coreconvertAsMutSelf_MessagesSliceMessageInst.as_mut q.queue
        let (r, put) ← Slice.index_mut_usize s at_
        ok (back (put { r with hop }))) = ok queue ∧
      Compacts mem { q with queue } i stop (kept ++ [{ m with nextHop := addrOf hop }]) rest := by
  obtain ⟨front, next, ms, bs, part, ends⟩ := loop.part
  obtain ⟨r, stored, _, fits, rfl⟩ := part.before.entry
  rw [Nat.zero_add, ← is] at stored
  have most := part.most
  have behind := part.behind
  simp only [List.length_append, List.length_singleton] at behind
  have there : at_.val < ms.length := (List.getElem?_eq_some_iff.mp stored).1
  have read := Entry.read ⟨part.queue, part.bytes, stored, fits, rfl⟩
  obtain ⟨back, ms', lent, set, reads, same, msv⟩ := entry_write laws part.queue there { r with hop }
  have put : Slice.set ms at_ { r with hop } = ms' := Slice.eq_iff _ _ |>.mpr (by rw [msv, Slice.set_val_eq])
  have mutable : Slice.index_mut_usize ms at_ = ok (r, Slice.set ms at_) := by simp [Slice.index_mut_usize, read]
  refine ⟨back ms', by simp only [lent, bind_ok, uncurry_apply_pair, mutable, put], { loop with
    sound := ?_, begun := ?_, packed := by simpa using loop.packed
    part := ⟨front, next, ms', bs, { part with
      queue := reads, places := same ▸ part.places
      before := part.before.set (r := r) (r' := { r with hop }) (fun j inside other => ?_) ?_ ?_ rfl rfl
      after := part.after.kept (fun j inside => ?_) (fun _ _ _ => rfl) le_rfl
      behind := by simpa using behind
      gap := by simpa using part.gap }, by simpa using ends⟩ }⟩
  · have all := loop.sound
    simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at all ⊢
    exact ⟨⟨all.1.1, sound⟩, all.2⟩
  · have all := loop.begun
    cases kept with
    | nil => exact all
    | cons =>
      simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq] at all ⊢
      exact all
  · simp only [List.length_append, List.length_singleton] at inside
    rw [Nat.zero_add, msv]
    exact entry_other is (by omega) (by omega) other
  · rw [Nat.zero_add, ← is]
    exact stored
  · rw [Nat.zero_add, ← is, msv]
    exact List.getElem?_set_self there
  · rw [msv]
    exact entry_other is (by omega) (by omega) (by omega)

/-- After the last message the ring holds those kept. -/
theorem Compacts.keep (loop : Compacts mem q i stop held []) {count end_ : Usize} (length : count.val = held.length)
    (last : end_.val = stop) :
    ∃ len tail, icmp.Icmp.keep mem q count end_ = ok { q with len, tail } ∧ Holds mem { q with len, tail } held := by
  obtain ⟨front, next, ms, bs, part, ends⟩ := loop.part
  have all := loop.all
  have most := loop.len_le
  have behind := part.behind
  simp only [List.length_nil] at all
  have holds {tail : Usize} {first : Nat} (row : Row ms bs q.start.val q.count.val 0 first held)
      (tail_ : tail.val = first + octets held) (empty : held = [] → first = 0) : Holds mem { q with len := count, tail } held :=
    { loop with
      len_le := by simp only []; omega
      held_len := length.symm
      sound := by simpa using loop.sound
      begun := by simpa using loop.begun
      packed := by simpa using loop.packed
      slices := ⟨ms, bs, first, ⟨part.queue, part.bytes, part.places, row, tail_, empty⟩⟩ }
  rw [icmp.Icmp.keep]
  by_cases none_ : count = 0#usize
  · obtain rfl : held = [] := List.eq_nil_of_length_eq_zero (by rw [← length, none_]; rfl)
    exact ⟨count, 0#usize, by rw [ite_eq_left none_], holds (first := 0) trivial rfl fun _ => rfl⟩
  · exact ⟨count, end_, by rw [ite_eq_right none_], holds part.before (last.trans ends) fun empty =>
      absurd (UScalar.eq_of_val_eq (by rw [length, empty]; rfl)) none_⟩

/-- A message goes and the ones behind it are still to be looked at. -/
theorem Holds.compacts_behind (holds : Holds mem q (older ++ m :: newer)) {ms : Slice icmp.Message} {bs : Slice U8} {front : Nat}
    (slices : HoldsSlices mem q (older ++ m :: newer) ms bs front) :
    Compacts mem q (older.length + 1) (front + octets older) older newer := by
  have fewer : (older ++ newer).Sublist (older ++ m :: newer) := (List.sublist_cons_self m newer).append_left older
  have length := holds.held_len
  have most := holds.len_le
  simp only [List.length_append, List.length_cons] at length
  obtain ⟨before, r, _, _, _, rfl, after⟩ := (row_append _ _).1 slices.row
  rw [Nat.zero_add] at after
  exact { holds with
    all := by omega
    sound := fun m there => holds.sound m (fewer.subset there)
    begun := fun m there => holds.begun m (fewer.tail.subset there)
    packed := holds.packed.sub (fewer.map _)
    part := ⟨front, _, ms, bs, {
      queue := slices.queue_ref, bytes := slices.bytes_ref, places := slices.message_room, before, after
      behind := Nat.le_succ _, most := by omega, gap := Nat.le_add_right _ _ }, rfl⟩ }

end IpLayerQueue
