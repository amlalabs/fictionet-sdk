import IpLayer.Inv.Owes

/-! # What a queue owes ends with the end of a message

So frames at its end none of which ends a message are no frames (`Owes.suffix_nil`): a queue that got no message got
no frame. -/

open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip
open Host.Whole (endsMessage)

set_option autoImplicit false

namespace IpLayerQueue

theorem OwedMessage.Fragmented.last {m : OwedMessage} (cut : m.Fragmented) (some_ : m.piece ≠ 0) :
    ∃ before f, m.frames = before ++ [f] ∧ endsMessage f = true := by
  rw [frames_fragmented some_]
  by_cases last : m.left ≤ m.piece
  · exact ⟨[], m.fragment, by simp [last], by simp [cut.ends, last]⟩
  · obtain ⟨before, f, same, ends⟩ := (cut.rest last).last some_
    exact ⟨m.fragment :: before, f, by simp [last, same], ends⟩
termination_by m.left
decreasing_by rw [rest_left]; omega

theorem OwedMessage.Sound.last {m : OwedMessage} (sound : m.Sound) :
    ∃ before f, m.frames = before ++ [f] ∧ endsMessage f = true := by
  replace sound := sound.way
  split at sound
  case isTrue whole => exact ⟨[], _, frames_whole whole, sound.1⟩
  case isFalse some_ => exact sound.last some_

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {before more : List StackBoundary.Frame}

theorem Owes.suffix_nil (owes : Owes mem q (before ++ more)) (none_ : (more.filter endsMessage).length = 0) :
    more = [] := by
  obtain ⟨held, holds, same⟩ := owes
  rcases List.eq_nil_or_concat more with rfl | ⟨more, f, rfl⟩
  · rfl
  rcases List.eq_nil_or_concat held with rfl | ⟨held, m, rfl⟩
  · simp at same
  obtain ⟨frames, last, is_, ends⟩ := (holds.sound m (by simp)).last
  rw [List.concat_eq_append, List.concat_eq_append, List.flatMap_append, List.flatMap_singleton, is_,
    ← List.append_assoc, ← List.append_assoc] at same
  obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp same
  simp [ends] at none_

end IpLayerQueue
