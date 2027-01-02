import FictionetLayerIp.Groups.icmp_Icmp_begun
import FictionetLayerIp.Groups.icmp_Icmp_take_into_loop
import IpLayer.Lemmas.Queue.Compact
import IpLayer.Lemmas.Queue.SlotPush

/-! # A message owed is taken from the ring, wherever it stands -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReroute

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {older newer : List OwedMessage}
  {i : Usize} {out : Slice U8}

/-- The message `m` was taken from the ring `q` whole and written: `out'` holds its octets and the ring `q'` holds `rest`. -/
structure TakenOut (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (m : OwedMessage) (rest : List OwedMessage)
    (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out' : Slice U8) : Prop extends SameQueue mem [] q q' where
  out_wire : wire out'.val = m.bytes
  holds : Holds mem q' rest

/-- `Icmp::begun` reads whether a message has begun to leave. -/
theorem begun_spec (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer)) :
    icmp.Icmp.begun mem q i = ok (decide (m.gone ≠ 0)) := by
  obtain ⟨_, _, _, _, r, slices, placed, _, entry, _⟩ := holds.entry at_
  rw [icmp.Icmp.begun, entry.queue, bind_ok, placed, bind_ok, entry.read, bind_ok, entry.message]
  exact congrArg ok (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; simp [messageAt, UScalar.eq_equiv]))

/-- `Icmp::bytes_at` reads the octets of a message in place. -/
theorem bytes_at_spec (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer)) :
    ∃ bytes, icmp.Icmp.bytes_at mem q i = ok bytes ∧ wire bytes.val = m.bytes := by
  obtain ⟨_, _, _, _, _, _, placed, _, entry, _⟩ := holds.entry at_
  obtain ⟨bytes, read, octets⟩ := entry.message_bytes
  exact ⟨bytes, by rw [icmp.Icmp.bytes_at, placed, bind_ok, read], octets⟩

/-- The loop of `Icmp::take_into` moves each message behind the free place `next - 1` one place forward. -/
theorem take_into_loop_spec (laws : MemLaws mem) : ∀ (rest : List OwedMessage) {kept : List OwedMessage}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {stop next : Usize}, next.val = kept.length + 1 →
    Compacts mem q next.val stop.val kept rest → ∃ queue bytes stop',
      icmp.Icmp.take_into_loop mem q stop next = ok (queue, bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, q.tail, stop') ∧
        Written mem q.bytes bytes ∧ Compacts mem { q with queue, bytes } q.len.val stop'.val (kept ++ rest) [] := by
  intro rest
  induction rest with
  | nil =>
    intro kept q stop next _ loop
    have all := loop.all
    simp only [List.length_nil, Nat.add_zero] at all
    exact ⟨q.queue, q.bytes, stop, by rw [icmp.Icmp.take_into_loop, ite_eq_right (by scalar_tac)], .rfl,
      by simpa [← all] using loop⟩
  | cons m rest more =>
    intro kept q stop next first loop
    have all := loop.all
    have room := loop.len_le
    simp only [List.length_cons] at all
    obtain ⟨_, _, source, _, from_, fromAt, _⟩ := loop.next rfl
    obtain ⟨free, less, is, _⟩ := ok_of_spec (Usize.sub_spec (x := next) (y := 1#usize) (by scalar_tac))
    obtain ⟨target, to_, toAt⟩ := place_spec mem q free loop.start_lt (by scalar_tac) loop.count_twice
    rw [show free.val = kept.length by scalar_tac] at toAt
    obtain ⟨end_, queue, bytes, moved, written, loop'⟩ := loop.move laws fromAt toAt rfl
    obtain ⟨after, add, afterIs⟩ := ok_of_spec (Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac))
    have afterIs : after.val = next.val + 1 := afterIs
    obtain ⟨queue', bytes', stop', run, written', loop'⟩ := more (kept := kept ++ [m]) (next := after)
      (by simp [afterIs, first]) (afterIs ▸ loop')
    refine ⟨queue', bytes', stop', ?_, written.trans written', by simpa using loop'⟩
    rw [icmp.Icmp.take_into_loop, ite_eq_left (by scalar_tac)]
    simp only [from_, less, to_, moved, add, bind_ok, uncurry_apply_pair, run]

/-- `Icmp::take_into` writes a message and closes the gap it leaves: the others keep their order. -/
theorem take_into_spec (laws : MemLaws mem) (at_ : i.val = older.length) (holds : Holds mem q (older ++ m :: newer))
    (length : out.length = m.bytes.length) :
    ∃ q' out', icmp.Icmp.take_into mem q i out = ok (q', out') ∧ TakenOut mem q m (older ++ newer) q' out' := by
  obtain ⟨message, read, octets⟩ := bytes_at_spec at_ holds
  have size := holds.held_len
  have room := holds.len_le
  rw [List.length_append, List.length_cons] at size
  have fits : out.length = message.length := by rw [length, ← octets, wire_length]
  obtain ⟨out', copied, is⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out message fits)
  obtain ⟨_, _, _, _, r, slices, placed, _, entry, offset⟩ := holds.entry at_
  obtain ⟨next, add, nextIs⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have nextIs : next.val = older.length + 1 := by scalar_tac
  obtain ⟨queue, bytes, stop, run, written, loop⟩ := take_into_loop_spec laws newer nextIs (stop := r.offset)
    (by rw [nextIs, offset]; exact holds.compacts_behind slices)
  obtain ⟨left, less, leftIs, _⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨len, tail, keeps, holds'⟩ := loop.keep (count := left) (by rw [List.length_append]; scalar_tac) rfl
  refine ⟨{ q with queue, bytes, len, tail }, out', ?_, ⟨rfl, rfl, rfl, rfl, written.later⟩, is ▸ octets, holds'⟩
  rw [icmp.Icmp.take_into, ite_eq_right (by scalar_tac)]
  simp only [read, bind_ok, show out.len = message.len from UScalar.eq_of_val_eq fits, ↓reduceIte, copied, icmp.Icmp.offset, entry.queue,
    placed, entry.read, add, run, uncurry_apply_pair, less]
  rw [keeps, bind_ok]

/-- It leaves as many octets as it was given. -/
theorem take_into_length {q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {out' : Slice U8}
    (run : icmp.Icmp.take_into mem q i out = ok (q', out')) : out'.length = out.length := by
  unfold icmp.Icmp.take_into at run
  split at run
  · cases Library.ok_inj run; rfl
  obtain ⟨message, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
  iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  split at copy
  · rename_i same
    have fits : out.length = message.length := congrArg UScalar.val same
    obtain ⟨_, copied, rfl⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out message fits)
    cases Library.ok_inj (copied.symm.trans copy)
    exact fits.symm
  · cases Library.ok_inj copy; rfl

end IpLayerQueue
