import IpLayer.Lemmas.Queue.FramesOwed
import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Lemmas.Queue.TakeAt

/-! # The messages that IP owes, by their places

`MessageAt`: what stands at a place of the queue, and whether a part of it has left. `Icmp::begun` and `Icmp::bytes_at` read it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame} {f : StackBoundary.Frame} {begun : Bool}

/-- The message `f` is owed at the place `i`, counted from the first. It has begun to leave, in fragments, if `begun`. -/
def MessageAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Nat)
    (f : StackBoundary.Frame) (begun : Bool) : Prop :=
  ∃ held m, Holds mem q held ∧ held[i]? = some m ∧ m.toFrame = f ∧ decide (m.gone ≠ 0) = begun

theorem MessageAt.split {i : Nat} (at_ : MessageAt mem q i f begun) : ∃ older m newer, Holds mem q (older ++ m :: newer) ∧
    i = older.length ∧ m.toFrame = f ∧ decide (m.gone ≠ 0) = begun := by
  obtain ⟨held, _, holds, there, same, begun⟩ := at_
  obtain ⟨short, rfl⟩ := List.getElem?_eq_some_iff.mp there
  exact ⟨held.take i, _, held.drop (i + 1), by rwa [← List.drop_eq_getElem_cons short, List.take_append_drop],
    by rw [List.length_take]; omega, same, begun⟩

theorem MessageAt.begun_run {i : Usize} (at_ : MessageAt mem q i.val f begun) :
    icmp.Icmp.begun mem q i = ok begun := by
  obtain ⟨_, _, _, holds, place, -, rfl⟩ := at_.split
  exact begun_spec place holds

theorem MessageAt.bytes_run {i : Usize} (at_ : MessageAt mem q i.val f begun) :
    ∃ bytes, icmp.Icmp.bytes_at mem q i = ok bytes ∧ wire bytes.val = f.bytes := by
  obtain ⟨_, _, _, holds, place, rfl, -⟩ := at_.split
  exact bytes_at_spec place holds

/-- It is no longer than the longest reply. -/
theorem MessageAt.short {i : Nat} (at_ : MessageAt mem q i f begun) : f.bytes.length ≤ longest q := by
  obtain ⟨_, m, holds, there, rfl, -⟩ := at_
  exact holds.packed.longest _ (List.mem_map_of_mem (List.mem_of_getElem? there))

/-- The host wrote it: its header is whole. -/
theorem MessageAt.version {i : Nat} (at_ : MessageAt mem q i f begun) :
    20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 ∨ 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6 := by
  obtain ⟨_, m, holds, there, rfl, -⟩ := at_
  exact (holds.sound m (List.mem_of_getElem? there)).own.version

/-- A message stands at each place before the end. -/
theorem message_at (owes : Owes mem q owed) {i : Nat} (inside : i < q.len.val) : ∃ f begun, MessageAt mem q i f begun := by
  obtain ⟨held, holds, -⟩ := owes
  exact ⟨_, _, held, _, holds, List.getElem?_eq_getElem (holds.held_len.symm ▸ inside), rfl, rfl⟩

/-- Behind the rest of a begun datagram, each frame owed goes where a message goes that has not begun to leave. -/
theorem owed_destinations (owes : Owes mem q owed) {P : List UInt8 → Prop}
    (each : ∀ i < q.len.val, ∀ f, MessageAt mem q i f false → P (frameKey f).destination) :
    ∀ f ∈ owed.dropWhile laterFragment, P (frameKey f).destination := by
  obtain ⟨held, holds, rfl⟩ := owes
  refine OwedMessage.fresh_frames holds.sound holds.begun fun m there start => ?_
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem there
  exact each i (holds.held_len ▸ inside) _ ⟨held, _, holds, List.getElem?_eq_getElem inside, rfl, by simp [start]⟩

/-- And such a message leaves a frame there. -/
theorem MessageAt.leaves_frame {i : Nat} (at_ : MessageAt mem q i f false) (owes : Owes mem q owed) :
    ∃ g ∈ owed.dropWhile laterFragment, frameKey g = frameKey f := by
  obtain ⟨held, m, holds, there, rfl, start⟩ := at_
  obtain rfl := owes.unique ⟨held, holds, rfl⟩
  have there := List.mem_of_getElem? there
  exact ⟨_, OwedMessage.first_fresh holds.sound there (by simpa using start), (holds.sound m there).frame_key _
    (by rw [OwedMessage.frames_cons]; exact .head _)⟩

end IpLayerTop
