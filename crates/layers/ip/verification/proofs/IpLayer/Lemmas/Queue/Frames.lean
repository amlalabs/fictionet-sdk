import IpLayer.Inv.OwedMessage
import Ip.Facts.EncodeUnique

/-! # The last frame of an owed message, and no other, ends it -/

open FictionetSpec.Ip IpLayerWire
open Host.Whole (endsMessage)

set_option autoImplicit false

namespace IpLayerQueue.OwedMessage

variable {m : OwedMessage}

theorem frames_whole (whole : m.piece = 0) : m.frames = [m.toFrame] := by
  rw [frames, ite_eq_left whole]

theorem frames_fragmented (cut : m.piece ≠ 0) :
    m.frames = m.fragment :: if m.left ≤ m.piece then [] else m.rest.frames := by
  rw [frames, ite_eq_right cut]

theorem frames_cons (m : OwedMessage) : m.frames = m.first :: m.after.flatMap frames := by
  unfold first after
  by_cases whole : m.piece = 0
  · simp [frames_whole whole, whole]
  · rw [frames_fragmented whole]
    by_cases last : m.left ≤ m.piece <;> simp [whole, last]

theorem first_nextHop (m : OwedMessage) : m.first.nextHop = m.nextHop := by
  unfold first
  split <;> rfl

theorem Fragmented.rest (cut : m.Fragmented) (more : ¬ m.left ≤ m.piece) : m.rest.Fragmented where
  piece8 := cut.piece8
  small := cut.small
  gone8 := by simp only [OwedMessage.rest]; have := cut.gone8; have := cut.piece8; omega
  waiting := by
    simp only [left] at more
    show m.header + (m.gone + m.piece) < m.bytes.length
    omega
  two := cut.two
  large := cut.large
  undelivered := cut.undelivered
  numbered := cut.numbered
  most := cut.most
  datagram := cut.datagram

theorem Fragmented.fragment_length (cut : m.Fragmented) :
    m.fragment.bytes.length = (if m.nextHop.length = 4 then 20 else 48) + min m.left m.piece := by
  have waiting := cut.waiting
  simp only [fragment, header, left] at *
  split
  next four =>
    simp only [four, ↓reduceIte] at waiting ⊢
    simp only [fragment4, fragmentHeader4, slice, List.length_append, length_natBytes, List.length_take,
        List.length_drop]
    omega
  next other =>
    simp only [other, ↓reduceIte] at waiting ⊢
    simp only [fragment6, slice, List.length_append, length_natBytes, List.length_take, List.length_drop]
    omega

/-- No packet that goes next is much longer than its message. -/
theorem Sound.first_length (sound : m.Sound) : m.first.bytes.length ≤ max m.bytes.length 65583 := by
  replace sound := sound.way
  unfold first
  split
  next whole => exact le_max_left _ _
  next cut =>
    rw [ite_eq_right cut] at sound
    have waiting := sound.waiting
    have most := sound.most
    rw [sound.fragment_length, left]
    by_cases four : m.nextHop.length = 4 <;> simp only [header, longest, four, ↓reduceIte] at waiting most ⊢ <;> omega

theorem fragment4_octets (b : List UInt8) (offset length : Nat) :
    byteAt (fragment4 b offset length) 0 = 69 ∧ be16 (fragment4 b offset length) 6 =
      ((if 20 + offset + length < b.length then 8192 else 0) + offset / 8) % 65536 := by
  constructor
  · simp [fragment4, fragmentHeader4, byteAt, natBytes, List.range_succ]
  · simp [fragment4, fragmentHeader4, be16, beNat, byteAt, natBytes, List.range_succ]
    omega

theorem fragment6_octets (b : List UInt8) (identification offset length : Nat) :
    byteAt (fragment6 b identification offset length) 0 = 96 ∧
      byteAt (fragment6 b identification offset length) 6 = 44 ∧
      be16 (fragment6 b identification offset length) 42 =
        (offset / 8 * 8 + if 40 + offset + length < b.length then 1 else 0) % 65536 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [fragment6, byteAt, natBytes, List.range_succ]
  · simp [fragment6, byteAt, natBytes, List.range_succ]
  · simp [fragment6, be16, beNat, byteAt, natBytes, List.range_succ]
    omega

/-- A fragment ends its message exactly when it is the last. -/
theorem Fragmented.ends (cut : m.Fragmented) : endsMessage m.fragment = decide (m.left ≤ m.piece) := by
  have waiting := cut.waiting
  have most := cut.most
  have last : m.header + m.gone + min m.left m.piece < m.bytes.length ↔ ¬ m.left ≤ m.piece := by
    simp only [left]
    omega
  rcases cut.datagram with ⟨four, _⟩ | ⟨six, _⟩
  · obtain ⟨version, word⟩ := fragment4_octets m.bytes m.gone (min m.left m.piece)
    simp only [header, longest, four, ↓reduceIte] at last waiting most
    rw [Witness.be16_eq] at word
    have low := Witness.byteAt_lt (fragment4 m.bytes m.gone (min m.left m.piece)) (6 + 1)
    simp only [endsMessage, fragment, four, ↓reduceIte, version, v4MF]
    by_cases more : m.left ≤ m.piece <;> simp only [last, more, not_true, not_false_iff, ↓reduceIte] at word ⊢ <;>
      simp <;> omega
  · obtain ⟨version, next, word⟩ := fragment6_octets m.bytes m.identification m.gone (min m.left m.piece)
    have not4 : m.nextHop.length ≠ 4 := by omega
    simp only [header, longest, not4, ↓reduceIte] at last waiting most
    simp only [endsMessage, fragment, not4, ↓reduceIte, version, v6NextHeader, next, Host.fragMore, word]
    by_cases more : m.left ≤ m.piece <;> simp only [last, more, not_true, not_false_iff, ↓reduceIte] <;>
      simp <;> omega

theorem frames_ends {m : OwedMessage} (cut : m.Fragmented)
    (some_ : m.piece ≠ 0) : (m.frames.filter endsMessage).length = 1 := by
  rw [frames_fragmented some_, List.filter_cons, cut.ends]
  by_cases last : m.left ≤ m.piece
  · simp [last]
  · simp only [last, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact frames_ends (cut.rest last) some_
termination_by m.left
decreasing_by rw [rest_left]; omega

theorem Sound.after (sound : m.Sound) : ∀ next ∈ m.after, next.Sound := by
  unfold OwedMessage.after
  split
  next => simp
  next more =>
    rw [not_or] at more
    have way := sound.way
    rw [ite_eq_right more.1] at way
    simp only [List.mem_singleton, forall_eq]
    exact ⟨(ite_eq_right more.1).symm ▸ way.rest more.2, sound.service, sound.own⟩

/-- A message is counted once, however many frames it leaves in. -/
theorem Sound.ends (sound : m.Sound) : (m.frames.filter endsMessage).length = 1 := by
  replace sound := sound.way
  split at sound
  next whole => simp [frames_whole whole, sound]
  next cut => exact frames_ends sound cut

/-- Every frame a message leaves in goes next at some time, when more of the message is gone. -/
theorem Sound.frame {m : OwedMessage} (sound : m.Sound) : ∀ f ∈ m.frames,
    ∃ now : OwedMessage, now.Sound ∧ now.toFrame = m.toFrame ∧ now.piece = m.piece ∧ f = now.first := by
  intro f there
  rw [frames_cons] at there
  rcases List.mem_cons.mp there with rfl | later
  · exact ⟨m, sound, rfl, rfl, rfl⟩
  · obtain ⟨next, inside, there⟩ := List.mem_flatMap.mp later
    have goes := sound.after next inside
    unfold OwedMessage.after at inside
    split at inside
    · simp at inside
    · obtain rfl := List.mem_singleton.mp inside
      exact goes.frame f there
termination_by m.left
decreasing_by rw [rest_left]; omega

end IpLayerQueue.OwedMessage
