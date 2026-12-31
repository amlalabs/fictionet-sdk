import FictionetLayerIp.Groups.icmp_Icmp_begun
import FictionetLayerIp.Groups.icmp_Icmp_take_into_loop
import IpLayer.Lemmas.Queue.Compact
import IpLayer.Lemmas.Queue.SlotPush

/-! # A message owed is taken from the ring, wherever it stands -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerDropTo

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {older newer : List OwedMessage}
  {i : Usize} {out : Slice U8}

/-- The message `m` was taken from the ring `q` whole and written: `out'` holds its octets and the ring `q'` holds `rest`, with
the same `count` and `size`. -/
structure TakenOut (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (m : OwedMessage) (rest : List OwedMessage)
    (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out' : Slice U8) : Prop where
  out_wire : wire out'.val = m.bytes
  holds : Holds mem q' rest
  count_eq : q'.count = q.count
  most_eq : q'.most = q.most
  size_eq : q'.size = q.size

/-- The place of a message in the ring, and what is stored there. -/
private theorem placed_at (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer))
    (places : q.count.val + q.count.val ≤ Usize.max) :
    ∃ ms bs r, ∃ place : Usize, HoldsSlices mem q (older ++ m :: newer) ms bs ∧ icmp.Icmp.place mem q i = ok place ∧
      place.val < q.count.val ∧ ms.val[place.val]? = some r ∧ r.len.val ≤ q.size.val ∧ m = messageAt r bs q.size.val place.val := by
  have size := holds.held_len
  have room := holds.len_le
  rw [List.length_append, List.length_cons] at size
  obtain ⟨ms, bs, slices⟩ := holds.slices
  obtain ⟨r, there, short, is⟩ := slices.slots older.length (by simp)
  obtain ⟨place, placed, where_⟩ := IpLayerReroute.place_spec mem q i holds.start_lt (by omega) places
  rw [at_] at where_
  rw [← where_] at there is
  exact ⟨ms, bs, r, place, slices, placed, where_ ▸ Nat.mod_lt _ holds.count_pos, there, short, by simpa using is⟩

/-- `Icmp::begun` reads whether a message has begun to leave. -/
theorem begun_spec (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer))
    (places : q.count.val + q.count.val ≤ Usize.max) : icmp.Icmp.begun mem q i = ok (decide (m.gone ≠ 0)) := by
  obtain ⟨ms, bs, r, place, slices, placed, -, there, -, rfl⟩ := placed_at at_ holds places
  obtain ⟨below, is⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨_, read, rfl⟩ := ok_of_spec (Slice.index_usize_spec ms place below)
  unfold icmp.Icmp.begun
  rw [slices.queue_ref, bind_ok, placed, bind_ok, read, bind_ok, is]
  exact congrArg ok (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; simp [messageAt, UScalar.eq_equiv]))

/-- `Icmp::bytes_at` reads the octets of a message in place, which are no more than a place takes. -/
theorem bytes_at_spec (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer))
    (places : q.count.val + q.count.val ≤ Usize.max) :
    ∃ bytes, icmp.Icmp.bytes_at mem q i = ok bytes ∧ wire bytes.val = m.bytes ∧ bytes.length ≤ q.size.val := by
  obtain ⟨ms, bs, r, place, slices, placed, inside, there, short, rfl⟩ := placed_at at_ holds places
  obtain ⟨bytes, read, octets⟩ := message_bytes_spec mem q ms bs slices.queue_ref slices.bytes_ref slices.message_room
    slices.byte_room holds.arena_bound place inside r there short
  refine ⟨bytes, ?_, octets, ?_⟩
  · unfold icmp.Icmp.bytes_at
    rw [placed, bind_ok, read]
  · have same := congrArg List.length octets
    rw [wire_length] at same
    rw [Slice.length, same]
    simpa [frameAt] using .inl short

/-- The loop of `Icmp::take_into` moves each message behind the free place `next - 1` one place forward. -/
theorem take_into_loop_spec (laws : MemLaws mem) (left : Usize) (post : List OwedMessage) :
    ∀ (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre : List OwedMessage) (next : Usize),
      next.val = pre.length + 1 → Part mem q next.val pre post → q.count.val + q.count.val ≤ Usize.max →
      left.val + 1 = q.len.val →
      ∃ metadata bytes,
        icmp.Icmp.take_into_loop mem q next = ok (metadata, bytes, q.count, q.most, q.size, q.start, q.len) ∧
        Holds mem { q with queue := metadata, bytes := bytes, len := left } (pre ++ post) := by
  induction post with
  | nil =>
    intro q pre next free part _ one
    have ends := part.cursor_end
    simp only [List.length_nil, Nat.add_zero] at ends
    refine ⟨q.queue, q.bytes, ?_, ?_⟩
    · rw [icmp.Icmp.take_into_loop, ite_eq_right (fun less => by have := (UScalar.lt_equiv _ _).mp less; omega)]
    · rw [List.append_nil]
      exact part.done (by omega)
  | cons packet post ih =>
    intro q pre next free part places one
    have ends := part.cursor_end
    have room := part.len_le
    rw [List.length_cons] at ends
    obtain ⟨source, from_, fromAt⟩ := IpLayerReroute.place_spec mem q next part.start_lt (by omega) places
    obtain ⟨kept, less, keptIs, -⟩ := ok_of_spec (UScalar.sub_spec (x := next) (y := 1#usize) (by simp; omega))
    have keptIs : kept.val = pre.length := by rw [keptIs, free]; simp
    obtain ⟨target, to_, toAt⟩ := IpLayerReroute.place_spec mem q kept part.start_lt (by omega) places
    obtain ⟨after, more, afterIs⟩ := ok_of_spec (UScalar.add_spec (x := next) (y := 1#usize)
      (by rw [UScalar.max_USize_eq]; show next.val + 1 ≤ Usize.max; omega))
    have afterIs : after.val = next.val + 1 := afterIs
    obtain ⟨ms, bs, moved, part⟩ := compact_front_spec mem laws q pre packet post kept next source target keptIs part fromAt toAt
    have apart : (kept != next) = true := bne_iff_ne.mpr fun same => by rw [same] at keptIs; omega
    rw [ite_eq_left apart] at moved
    obtain ⟨metadata, bytes, run, holds⟩ := ih { q with queue := ms, bytes := bs } (pre ++ [packet]) after
      (by simp [afterIs, free]) (by rw [afterIs]; exact part) places one
    refine ⟨metadata, bytes, ?_, by simpa using holds⟩
    rw [icmp.Icmp.take_into_loop, ite_eq_left ((UScalar.lt_equiv _ _).mpr (by omega)), from_, bind_ok, less, bind_ok, to_, bind_ok,
      moved, bind_ok, more, bind_ok, run]

/-- `Icmp::take_into` writes a message and closes the gap it leaves: the others keep their order. -/
theorem take_into_spec (laws : MemLaws mem) (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer))
    (places : q.count.val + q.count.val ≤ Usize.max) (length : out.length = m.bytes.length) :
    ∃ q' out', icmp.Icmp.take_into mem q i out = ok (q', out') ∧ TakenOut mem q m (older ++ newer) q' out' := by
  obtain ⟨bytes, read, octets, -⟩ := bytes_at_spec at_ holds places
  have size := holds.held_len
  have room := holds.len_le
  rw [List.length_append, List.length_cons] at size
  have fits : out.length = bytes.length := by rw [length, ← octets, wire_length]
  obtain ⟨_, copied, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out bytes fits)
  obtain ⟨next, more, nextIs⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
    (by rw [UScalar.max_USize_eq]; show i.val + 1 ≤ Usize.max; omega))
  have nextIs : next.val = i.val + 1 := nextIs
  obtain ⟨left, less, leftIs, -⟩ := ok_of_spec (UScalar.sub_spec (x := q.len) (y := 1#usize) (by simp; omega))
  have leftIs : left.val + 1 = q.len.val := by have : (1#usize : Usize).val = 1 := rfl; omega
  obtain ⟨ms, bs, slices⟩ := holds.slices
  have part : Part mem q next.val older newer :=
    { holds with
      pre_le := by omega
      sound := fun m there => holds.sound m (by simp only [List.mem_append, List.mem_cons] at there ⊢; tauto)
      begun := fun m there => holds.begun m (by cases older with
        | nil => exact List.mem_of_mem_tail there
        | cons => simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons] at there ⊢; tauto)
      cursor_end := by omega
      arenas := ⟨ms, bs, { slices with
        messages_ref := slices.queue_ref
        slots_pre := fun k inside => by
          obtain ⟨m, there, short, is⟩ := slices.slots k (by simp; omega)
          exact ⟨m, there, short, by rw [← is, List.getElem_append_left inside]⟩
        slots_post := fun k inside => by
          obtain ⟨m, there, short, is⟩ := slices.slots (next.val + k) (by simp; omega)
          refine ⟨m, there, short, is ▸ ?_⟩
          rw [List.getElem_append_right (by omega)]
          simp [show next.val + k - older.length = k + 1 by omega] }⟩ }
  obtain ⟨metadata, written, run, holds⟩ := take_into_loop_spec laws left newer q older next (by omega) part places leftIs
  refine ⟨_, _, ?_, octets, holds, rfl, rfl, rfl⟩
  unfold icmp.Icmp.take_into
  rw [ite_eq_right (fun past => by have := (UScalar.le_equiv _ _).mp past; omega), read, bind_ok]
  dsimp only
  rw [ite_eq_left (show out.len = Slice.len _ from UScalar.eq_of_val_eq fits), copied, bind_ok, more, bind_ok, run, bind_ok]
  exact (congrArg (· >>= _) less).trans (bind_ok _ _)

/-- It leaves as many octets as it was given. -/
theorem take_into_length {q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {out' : Slice U8}
    (run : icmp.Icmp.take_into mem q i out = ok (q', out')) : out'.length = out.length := by
  unfold icmp.Icmp.take_into at run
  split at run
  · cases Library.ok_inj run; rfl
  obtain ⟨message, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  split at copy
  · rename_i same
    have fits : out.length = message.length := congrArg UScalar.val same
    obtain ⟨_, copied, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out message fits)
    cases Library.ok_inj (copied.symm.trans copy)
    exact fits.symm
  · cases Library.ok_inj copy; rfl

end IpLayerQueue
