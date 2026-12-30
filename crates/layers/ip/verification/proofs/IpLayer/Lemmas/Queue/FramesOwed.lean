import IpLayer.Top.FramesOwed

/-! # A message leaves in at most 8192 frames -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs gs : List StackBoundary.Frame}

/-- Every fragment but the last takes eight octets of the message or more. -/
theorem OwedMessage.Fragmented.frames_le {m : OwedMessage} (cut : m.Fragmented) (some_ : m.piece ≠ 0) :
    m.frames.length ≤ m.left / 8 + 1 := by
  have blocks := cut.piece8
  rw [frames_fragmented some_]
  by_cases last : m.left ≤ m.piece
  · simp [last]
  · have := (cut.rest last).frames_le some_
    simp only [last, ↓reduceIte, List.length_cons]
    rw [rest_left] at this
    omega
termination_by m.left
decreasing_by rw [rest_left]; omega

/-- A message leaves in no more frames than the longest datagram has blocks of eight octets. -/
theorem OwedMessage.Sound.frames_le {m : OwedMessage} (sound : m.Sound) : m.frames.length ≤ 8192 := by
  replace sound := sound.way
  split at sound
  case isTrue whole => simp [frames_whole whole]
  case isFalse some_ =>
    refine (sound.frames_le some_).trans ?_
    have most := sound.most
    by_cases four : m.nextHop.length = 4 <;> simp only [left, header, longest, four, ↓reduceIte] at most ⊢ <;> omega

/-- The frames owed are at most 8192 for each message. -/
theorem Owes.frames_le (owes : Owes mem q fs) : fs.length ≤ q.len.val * 8192 := by
  obtain ⟨held, holds, rfl⟩ := owes
  rw [List.length_flatMap, ← holds.held_len, ← List.length_map (f := fun m => m.frames.length), ← smul_eq_mul]
  refine List.sum_le_length_nsmul _ _ fun n there => ?_
  obtain ⟨m, inside, rfl⟩ := List.mem_map.mp there
  exact (holds.sound m inside).frames_le

end IpLayerQueue
