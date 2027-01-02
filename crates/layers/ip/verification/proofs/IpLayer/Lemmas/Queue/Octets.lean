import IpLayer.Lemmas.Queue.Entry
import OctetsProofs

/-! # How many octets the messages have, and whether one more has room -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {held : List OwedMessage}

/-- `Icmp::head` is where the octets of the first message start. -/
theorem head_spec (holds : Holds mem q held) {ms : Slice icmp.Message} {bs : Slice U8} {front : Nat}
    (slices : HoldsSlices mem q held ms bs front) : ∃ head, icmp.Icmp.head mem q = ok head ∧ head.val = front := by
  rw [icmp.Icmp.head]
  cases held with
  | nil =>
    have none_ : q.len = 0#usize := UScalar.eq_of_val_eq holds.held_len.symm
    exact ⟨0#usize, by simp [none_], (slices.empty rfl).symm⟩
  | cons m rest =>
    obtain ⟨ms', bs', front', place, r, slices', run, _, entry, offset⟩ := holds.entry (older := []) (i := 0#usize) rfl
    cases Library.ok_inj (slices.queue_ref.symm.trans slices'.queue_ref)
    have := slices.tail
    have := slices'.tail
    exact ⟨r.offset, by simp only [holds.some_, ↓reduceIte, icmp.Icmp.offset, entry.queue, bind_ok, run, entry.read],
      by simp only [octets_nil, List.nil_append] at *; omega⟩

/-- `Icmp::octets` is how many octets the messages have. -/
theorem octets_spec (holds : Holds mem q held) : ∃ o, icmp.Icmp.octets mem q = ok o ∧ o.val = octets held := by
  obtain ⟨ms, bs, front, slices⟩ := holds.slices
  have tail := slices.tail
  obtain ⟨head, run, at_⟩ := head_spec holds slices
  obtain ⟨o, sub, ov⟩ := ok_of_spec (Usize.sub_spec (x := q.tail) (y := head) (by omega))
  exact ⟨o, by simp only [icmp.Icmp.octets, run, bind_ok, sub], by have := ov.1; omega⟩

/-- The octets of the messages are among those there are. -/
theorem Holds.octets_le (holds : Holds mem q held) : octets held ≤ size mem q.bytes := by
  obtain ⟨_, _, _, slices⟩ := holds.slices
  have := slices.tail_le
  have := slices.tail
  rw [size_eq slices.bytes_ref]
  omega

/-- `Icmp::has_room`: the octets of one more message are free, beside `kept` more. -/
theorem has_room_spec (holds : Holds mem q held) (kept len : Usize) :
    icmp.Icmp.has_room mem q kept len = ok (decide (kept.val + octets held + len.val ≤ size mem q.bytes)) := by
  obtain ⟨o, run, ov⟩ := octets_spec holds
  obtain ⟨_, bs, _, slices⟩ := holds.slices
  have inside := holds.octets_le
  rw [size_eq slices.bytes_ref] at inside ⊢
  obtain ⟨free, sub, freev⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len bs) (y := o) (by scalar_tac))
  have freev := freev.1
  simp only [icmp.Icmp.has_room, slices.bytes_ref, bind_ok, run, sub]
  by_cases beside : kept <= free
  · obtain ⟨rest, sub', restv⟩ := ok_of_spec (Usize.sub_spec (x := free) (y := kept) beside)
    have restv := restv.1
    simp only [beside, ↓reduceIte, sub', bind_ok, ok.injEq, decide_eq_decide]
    scalar_tac
  · simp only [beside, ↓reduceIte, ok.injEq]
    exact (decide_eq_false (by scalar_tac)).symm

end IpLayerQueue
