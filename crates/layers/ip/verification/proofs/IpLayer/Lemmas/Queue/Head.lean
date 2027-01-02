import IpLayer.Lemmas.Queue.Entry
import IpLayer.Lemmas.Queue.WriteFragment
import FictionetLayerIp.Groups.icmp_Message_next_len

/-! # The first message of the ring, and how long the packet is that goes next -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The next fragment of the message in a place: the octets in front of its data, and the data. -/
theorem next_fragment_spec {r : icmp.Message} {bs : Slice U8}
    (cut : (messageAt r bs).Fragmented) (long : (messageAt r bs).bytes.length = r.len.val) :
    ∃ header front data, icmp.Message.next_fragment r = ok (header, front, data) ∧
      header.val = (messageAt r bs).header ∧
      front.val + data.val = (messageAt r bs).fragment.bytes.length ∧
      data.val = min (messageAt r bs).left (messageAt r bs).piece := by
  have waiting := cut.waiting
  rw [cut.fragment_length, OwedMessage.left]
  rw [long] at waiting ⊢
  rcases hop : r.hop with a | a
  · have four : (messageAt r bs).nextHop.length = 4 := by simp [messageAt, hop, addrOf]
    have header : (messageAt r bs).header = 20 := by simp [OwedMessage.header, four]
    rw [header] at waiting ⊢
    obtain ⟨data, run, value⟩ := next_fragment4 hop waiting.le
    exact ⟨_, _, _, run, header4_val, by rw [header4_val, value, ite_eq_left four]; rfl, value⟩
  · have not4 : (messageAt r bs).nextHop.length ≠ 4 := by simp [messageAt, hop, addrOf]
    have header : (messageAt r bs).header = 40 := by simp [OwedMessage.header, not4]
    rw [header] at waiting ⊢
    obtain ⟨front, data, run, front_val, value⟩ := next_fragment6 hop waiting.le
    exact ⟨_, _, _, run, header6_val, by rw [front_val, value, ite_eq_right not4]; rfl, value⟩

/-- The length of the packet that goes next. -/
theorem next_len_spec {r : icmp.Message} {bs : Slice U8}
    (sound : (messageAt r bs).Sound) (long : (messageAt r bs).bytes.length = r.len.val) :
    ∃ n, icmp.Message.next_len r = ok n ∧ n.val = (messageAt r bs).first.bytes.length := by
  unfold icmp.Message.next_len OwedMessage.first
  replace sound := sound.way
  by_cases whole : r.piece = 0#usize
  · have zero : (messageAt r bs).piece = 0 := congrArg UScalar.val whole
    exact ⟨r.len, by simp [whole], by simp [zero, long]⟩
  · have some_ : (messageAt r bs).piece ≠ 0 := fun zero => whole (UScalar.eq_of_val_eq zero)
    rw [ite_eq_right some_] at sound
    obtain ⟨_, front, data, run, _, total, _⟩ := next_fragment_spec sound long
    obtain ⟨n, add, value⟩ := ok_of_spec (Usize.add_spec (x := front) (y := data) (by
      have := sound.fragment_length
      have := sound.most.trans (OwedMessage.longest_le _)
      have := sound.waiting
      simp only [OwedMessage.left] at *
      split at * <;> scalar_tac))
    exact ⟨n, by simp only [whole, ↓reduceIte, run, bind_ok, uncurry_apply_pair, add],
      by rw [value, total, ite_eq_right some_]⟩

/-- The entry of the first message. -/
theorem Holds.head {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {m : OwedMessage} {held : List OwedMessage} (holds : Holds mem q (m :: held)) :
    ∃ ms bs front r, HoldsSlices mem q (m :: held) ms bs front ∧ Entry mem q ms bs q.start r m := by
  obtain ⟨ms, bs, front, slices⟩ := holds.slices
  obtain ⟨r, stored, _, fits, message⟩ := slices.row.entry (xs := [])
  simp only [List.length_nil, Nat.add_zero, Nat.mod_eq_of_lt holds.start_lt] at stored
  exact ⟨ms, bs, front, r, slices, slices.queue_ref, slices.bytes_ref, stored, fits, message⟩

end IpLayerQueue
