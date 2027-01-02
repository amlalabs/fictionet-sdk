import IpLayer.Lemmas.Queue.Move
import IpLayer.Inv.Owes
import FictionetLayerIp.Groups.icmp_Icmp_move_to_front_loop

/-! # `Icmp::move_to_front`: the same messages, all free octets behind the last -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReroute

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem move_to_front_loop_spec (laws : MemLaws mem) : ∀ (rest : List OwedMessage) {kept : List OwedMessage}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i end_ : Usize} {next : Nat} {ms : Slice icmp.Message} {bs : Slice U8},
    q.start.val < q.count.val → q.count.val + q.count.val ≤ Usize.max → i.val = kept.length → end_.val = octets kept →
    i.val + rest.length = q.len.val → Part mem q i.val 0 next kept rest ms bs →
    ∃ queue bytes tail ms' bs', icmp.Icmp.move_to_front_loop mem q end_ i =
        ok (queue, bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, tail) ∧
      tail.val = octets (kept ++ rest) ∧ Written mem q.bytes bytes ∧
      Part mem { q with queue, bytes } q.len.val 0 (next + octets rest) (kept ++ rest) [] ms' bs' := by
  intro rest
  induction rest with
  | nil =>
    intro kept q i end_ next ms bs _ _ _ stop all part
    refine ⟨q.queue, q.bytes, end_, ms, bs, ?_, by simpa using stop, .rfl, by simpa [← all] using part⟩
    rw [icmp.Icmp.move_to_front_loop, ite_eq_right (by simp at all; scalar_tac)]
  | cons m rest more =>
    intro kept q i end_ next ms bs start twice first stop all part
    have most := part.most
    simp only [List.length_cons] at all most
    obtain ⟨place, run, at_⟩ := place_spec mem q i start (by omega) twice
    obtain ⟨end', queue, bytes, ms', bs', moved, stop', written, part'⟩ :=
      part.move laws (to_ := place) at_ (first ▸ at_) (by simpa using stop)
    obtain ⟨i', add, iv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have iv' : i'.val = i.val + 1 := iv
    obtain ⟨queue', bytes', tail, ms2, bs2, rest', last, written', all'⟩ := more (kept := kept ++ [m])
      (q := { q with queue, bytes }) (i := i') start twice (by simp [iv', first]) (by simpa using stop') (by simp only []; omega)
      (iv' ▸ part')
    refine ⟨queue', bytes', tail, ms2, bs2, ?_, by simpa using last, written.trans written', by simpa [Nat.add_assoc] using all'⟩
    rw [icmp.Icmp.move_to_front_loop, ite_eq_left (by scalar_tac)]
    simp only [run, bind_ok, moved, uncurry_apply_pair, add, rest']

theorem move_to_front_spec (laws : MemLaws mem) {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {held : List OwedMessage}
    (holds : Holds mem q held) :
    ∃ queue bytes tail, icmp.Icmp.move_to_front mem q = ok { q with queue, bytes, tail } ∧
      Holds mem { q with queue, bytes, tail } held ∧ tail.val = octets held ∧ Written mem q.bytes bytes := by
  obtain ⟨ms, bs, front, slices⟩ := holds.slices
  have := holds.held_len
  have := holds.len_le
  obtain ⟨queue, bytes, tail, ms', bs', run, last, written, part⟩ := move_to_front_loop_spec (i := 0#usize) (end_ := 0#usize) laws held
    holds.start_lt holds.count_twice (kept := []) rfl rfl (by simpa using holds.held_len)
    { queue := slices.queue_ref, bytes := slices.bytes_ref, places := slices.message_room, before := trivial, after := slices.row
      behind := Nat.zero_le _, most := by simp; omega, gap := Nat.zero_le _ }
  simp only [List.nil_append] at last part
  exact ⟨queue, bytes, tail, by simp only [icmp.Icmp.move_to_front, run, bind_ok, uncurry_apply_pair], { holds with
    packed := written.size ▸ holds.packed
    slices := ⟨ms', bs', 0, {
      queue_ref := part.queue, bytes_ref := part.bytes, message_room := part.places,
      row := part.before, tail := by simp only []; omega, empty := fun _ => rfl }⟩ }, last, written⟩

end IpLayerQueue
