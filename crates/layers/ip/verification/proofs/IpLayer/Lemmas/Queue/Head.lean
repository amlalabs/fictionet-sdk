import IpLayer.Inv.Owes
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
theorem next_fragment_spec {r : icmp.Message} {bs : Slice U8} {size k : Nat}
    (cut : (messageAt r bs size k).Fragmented) (long : (messageAt r bs size k).bytes.length = r.len.val) :
    ∃ header front data, icmp.Message.next_fragment r = ok (header, front, data) ∧
      header.val = (messageAt r bs size k).header ∧
      front.val + data.val = (messageAt r bs size k).fragment.bytes.length ∧
      data.val = min (messageAt r bs size k).left (messageAt r bs size k).piece := by
  have waiting := cut.waiting
  rw [cut.fragment_length, OwedMessage.left]
  rw [long] at waiting ⊢
  rcases hop : r.hop with a | a
  · have four : (messageAt r bs size k).nextHop.length = 4 := by simp [messageAt, frameAt, hop, addrOf]
    have header : (messageAt r bs size k).header = 20 := by simp [OwedMessage.header, four]
    rw [header] at waiting ⊢
    obtain ⟨data, run, value⟩ := next_fragment4 hop waiting.le
    exact ⟨_, _, _, run, header4_val, by rw [header4_val, value, ite_eq_left four]; rfl, value⟩
  · have not4 : (messageAt r bs size k).nextHop.length ≠ 4 := by simp [messageAt, frameAt, hop, addrOf]
    have header : (messageAt r bs size k).header = 40 := by simp [OwedMessage.header, not4]
    rw [header] at waiting ⊢
    obtain ⟨front, data, run, front_val, value⟩ := next_fragment6 hop waiting.le
    exact ⟨_, _, _, run, header6_val, by rw [front_val, value, ite_eq_right not4]; rfl, value⟩

/-- The length of the packet that goes next. -/
theorem next_len_spec {r : icmp.Message} {bs : Slice U8} {size k : Nat}
    (sound : (messageAt r bs size k).Sound) (long : (messageAt r bs size k).bytes.length = r.len.val) :
    ∃ n, icmp.Message.next_len r = ok n ∧ n.val = (messageAt r bs size k).first.bytes.length := by
  unfold icmp.Message.next_len OwedMessage.first
  unfold OwedMessage.Sound at sound
  by_cases whole : r.piece = 0#usize
  · have zero : (messageAt r bs size k).piece = 0 := congrArg UScalar.val whole
    exact ⟨r.len, by simp [whole], by simp [zero, long]⟩
  · have some_ : (messageAt r bs size k).piece ≠ 0 := fun zero => whole (UScalar.eq_of_val_eq zero)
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

/-- The place of the first message, by name. -/
structure HeadPlace (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (m : OwedMessage) (ms : Slice icmp.Message) (bs : Slice U8) (r : icmp.Message) : Prop where
  some_ : q.len ≠ 0#usize
  read : Slice.index_usize ms q.start = ok r
  stored : ms.val[q.start.val]? = some r
  size : r.len.val ≤ q.size.val
  message : m = messageAt r bs q.size.val q.start.val
  long : m.bytes.length = r.len.val

theorem Holds.head {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {m : OwedMessage} {held : List OwedMessage} (holds : Holds mem q (m :: held)) :
    ∃ ms bs r, HoldsSlices mem q (m :: held) ms bs ∧ HeadPlace mem q m ms bs r := by
  obtain ⟨ms, bs, slices⟩ := holds.slices
  have start := holds.start_lt
  have room := slices.message_room
  have some_ := holds.held_len
  obtain ⟨r, stored, size, message⟩ := slices.slots 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt start] at stored message
  refine ⟨ms, bs, r, slices, ⟨?_, ?_, stored, size, message, ?_⟩⟩
  · rintro empty
    simp [empty] at some_
  · obtain ⟨_, run, same⟩ := ok_of_spec (Slice.index_usize_spec ms q.start (by omega))
    rw [run, same, ← Option.some_inj.mp ((List.getElem?_eq_getElem (by simp only [Slice.length] at room; omega)).symm.trans stored)]
  · have place : (q.start.val + 1) * q.size.val ≤ q.count.val * q.size.val := Nat.mul_le_mul_right _ start
    have bytes := slices.byte_room
    rw [message]
    simp only [messageAt, frameAt, wire_length, List.length_take, List.length_drop]
    rw [Nat.add_mul, Nat.one_mul] at place
    simp only [Slice.length] at bytes
    omega

end IpLayerQueue
