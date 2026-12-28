import FictionetLayerIp.Groups.icmp_Message_last
import IpLayer.Lemmas.Queue.Frames
import IpLayer.Lemmas.Queue.Head

/-! # The last frame of an owed message, and those before it (`icmp::Message::last`)

All the frames that a message still leaves in are as long as the next one, but the last may be shorter. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerQueue

namespace OwedMessage

variable {m : OwedMessage}

/-- The message with nothing left but its last frame. -/
def last (m : OwedMessage) : OwedMessage := { m with gone := m.gone + (m.left - 1) / m.piece * m.piece }

private theorem last_same (one : m.piece = 0 ∨ m.left ≤ m.piece) : m.last = m := by
  have none_ : (m.left - 1) / m.piece * m.piece = 0 := by
    rcases Nat.eq_zero_or_pos m.piece with zero | some_
    · rw [zero, Nat.mul_zero]
    · rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul]
  rw [last, none_, Nat.add_zero]

/-- A frame before the last: it goes next once more of the message `m` is gone, and carries a whole piece. -/
private structure Before (m : OwedMessage) (f : StackBoundary.Frame) (now : OwedMessage) : Prop where
  sound : now.Sound
  message : now.toFrame = m.toFrame
  piece : now.piece = m.piece
  cut : m.piece ≠ 0
  more : m.piece < now.left
  first : f = now.first

private theorem Before.length {f : StackBoundary.Frame} {now : OwedMessage} (before : Before m f now) :
    f.bytes.length = (if m.nextHop.length = 4 then 20 else 48) + m.piece := by
  have cut : now.piece ≠ 0 := before.piece ▸ before.cut
  have sound := before.sound
  rw [Sound, ite_eq_right cut] at sound
  rw [before.first, OwedMessage.first, ite_eq_right cut, sound.fragment_length, before.message, before.piece,
    min_eq_right before.more.le]

private theorem Sound.frames_before {m : OwedMessage} (sound : m.Sound) : ∃ before, m.frames = before ++ m.last.frames ∧
    m.last.frames = [m.last.first] ∧ m.last.Sound ∧ ∀ f ∈ before, ∃ now, Before m f now := by
  by_cases one : m.piece = 0 ∨ m.left ≤ m.piece
  · have same := last_same one
    exact ⟨[], by rw [same, List.nil_append], by rw [same, frames_cons, OwedMessage.after, ite_eq_left one]; rfl,
      same.symm ▸ sound, by simp⟩
  · have next := sound.after m.rest (by rw [OwedMessage.after, ite_eq_right one]; exact List.mem_singleton.mpr rfl)
    obtain ⟨before, frames, one_, end_, each⟩ := next.frames_before
    rw [not_or, Nat.not_le] at one
    have same : m.rest.last = m.last := by
      have turn : (m.left - 1) / m.piece = (m.left - m.piece - 1) / m.piece + 1 := by
        rw [← Nat.add_div_right _ (Nat.pos_of_ne_zero one.1)]
        congr 1
        omega
      show ({ m with gone := m.gone + m.piece + (m.rest.left - 1) / m.piece * m.piece } : OwedMessage) = m.last
      rw [rest_left, last, turn, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm m.piece]
    rw [same] at frames one_ end_
    refine ⟨m.first :: before, ?_, one_, end_, List.forall_mem_cons.mpr
      ⟨⟨m, sound, rfl, rfl, one.1, one.2, rfl⟩, fun f there => (each f there).imp fun _ goes => { goes with }⟩⟩
    rw [frames_cons, OwedMessage.after, ite_eq_right (by omega)]
    simp [frames]
termination_by m.left
decreasing_by rw [rest_left]; omega

/-- The frames of a message are some that are as long as the next one, and the last. -/
theorem Sound.frames_last {m : OwedMessage} (sound : m.Sound) : ∃ before, m.frames = before ++ m.last.frames ∧
    m.last.frames = [m.last.first] ∧ m.last.Sound ∧ ∀ f ∈ before, f.bytes.length = m.first.bytes.length ∧
      ∃ now : OwedMessage, now.Sound ∧ now.toFrame = m.toFrame ∧ f = now.first := by
  obtain ⟨before, frames, one_, end_, each⟩ := sound.frames_before
  refine ⟨before, frames, one_, end_, fun f there => ?_⟩
  obtain ⟨now, goes⟩ := each f there
  have first : m.first ∈ before := by
    cases before with
    | nil => cases there
    | cons g before =>
      rw [frames_cons, List.cons_append, List.cons.injEq] at frames
      exact frames.1 ▸ List.mem_cons_self
  obtain ⟨_, goes'⟩ := each _ first
  exact ⟨goes.length.trans goes'.length.symm, now, goes.sound, goes.message, goes.first⟩

end OwedMessage

/-- `Message::last` leaves the last frame of the message in a place. -/
theorem last_spec {r : icmp.Message} {bs : Slice U8} {size k : Nat} (sound : (messageAt r bs size k).Sound)
    (long : (messageAt r bs size k).bytes.length = r.len.val) :
    ∃ r', icmp.Message.last r = ok r' ∧ r'.len = r.len ∧ messageAt r' bs size k = (messageAt r bs size k).last := by
  unfold icmp.Message.last
  by_cases whole : r.piece = 0#usize
  · have zero : (messageAt r bs size k).piece = 0 := congrArg UScalar.val whole
    exact ⟨r, by simp [whole], rfl, (OwedMessage.last_same (.inl zero)).symm⟩
  · have some_ : (messageAt r bs size k).piece ≠ 0 := fun zero => whole (UScalar.eq_of_val_eq zero)
    rw [OwedMessage.Sound, ite_eq_right some_] at sound
    obtain ⟨header, _, _, run, value, -⟩ := next_fragment_spec sound long
    have waiting := sound.waiting
    rw [long, ← value] at waiting
    have gone : (messageAt r bs size k).gone = r.gone.val := rfl
    obtain ⟨data, sub, data_val⟩ := ok_of_spec (Usize.sub_spec (x := r.len) (y := header) (by scalar_tac))
    obtain ⟨left, sub', left_val⟩ := ok_of_spec (Usize.sub_spec (x := data) (y := r.gone) (by scalar_tac))
    obtain ⟨fewer, sub'', fewer_val⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    obtain ⟨turns, div, turns_val⟩ := UScalar.div_spec fewer (y := r.piece) some_
    have most : turns.val * r.piece.val ≤ fewer.val := by rw [turns_val]; exact Nat.div_mul_le_self _ _
    obtain ⟨more, mul, more_val⟩ := ok_of_spec (UScalar.mul_spec (x := turns) (y := r.piece) (by scalar_tac))
    obtain ⟨sum, add, sum_val⟩ := ok_of_spec (Usize.add_spec (x := r.gone) (y := more) (by scalar_tac))
    refine ⟨{ r with gone := sum }, by
      simp only [whole, ↓reduceIte, run, bind_ok, uncurry_apply_pair, sub, sub', sub'', div, mul, add], rfl, ?_⟩
    have left_ : (messageAt r bs size k).left = left.val := by rw [OwedMessage.left, long, ← value, gone]; omega
    have moved : sum.val = r.gone.val + (left.val - 1) / r.piece.val * r.piece.val := by
      rw [sum_val, more_val, turns_val, fewer_val.1]; rfl
    simp only [messageAt, OwedMessage.last] at left_ ⊢
    rw [left_, moved]
    rfl

end IpLayerQueue
