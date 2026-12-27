import IpLayer.Inv.Owes

/-! # How many frames the queue owes

The arenas say what the queue owes (`Owes.unique`), so the number of frames is a number of the queue alone
(`framesOwed`), whatever the state of the rules. A message leaves in at most 8192 frames
(`Owes.frames_le`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {fs gs : List StackBoundary.Frame}

/-- A queue owes one list of frames. -/
theorem Owes.unique (one : Owes mem q fs) (two : Owes mem q gs) : fs = gs := by
  obtain ⟨held, holds, rfl⟩ := one
  obtain ⟨held', holds', rfl⟩ := two
  obtain ⟨ms, bs, slices⟩ := holds.slices
  obtain ⟨ms', bs', slices'⟩ := holds'.slices
  obtain rfl := Library.ok_inj (slices.queue_ref.symm.trans slices'.queue_ref)
  obtain rfl := Library.ok_inj (slices.bytes_ref.symm.trans slices'.bytes_ref)
  refine congrArg (·.flatMap OwedMessage.frames)
    (List.ext_getElem (holds.held_len.trans holds'.held_len.symm) fun i low low' => ?_)
  obtain ⟨m, read, _, same⟩ := slices.slots i low
  obtain ⟨m', read', _, same'⟩ := slices'.slots i low'
  obtain rfl := Option.some.inj (read.symm.trans read')
  exact same.trans same'.symm

open scoped Classical in
/-- The number of frames the queue owes. -/
noncomputable def framesOwed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  if owes : ∃ fs, Owes mem q fs then owes.choose.length else 0

theorem Owes.framesOwed (owes : Owes mem q fs) : framesOwed mem q = fs.length := by
  have some_ : ∃ fs, Owes mem q fs := ⟨fs, owes⟩
  rw [IpLayerQueue.framesOwed, dite_eq_left some_, some_.choose_spec.unique owes]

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
  unfold Sound at sound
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
