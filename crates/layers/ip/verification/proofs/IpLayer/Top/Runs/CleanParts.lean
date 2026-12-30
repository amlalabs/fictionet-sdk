import IpLayer.Lemmas.Queue.FragmentOctets
import IpLayer.Lemmas.Queue.Frames
import IpLayer.Inv.Owes

/-! # The fragments that the host owes have sound headers -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerQueue

set_option autoImplicit false

namespace IpLayerTop

/-- An IPv4 message owed that has more fragments behind it has a sound header, no wrong option, and no route still to go. -/
def CleanParts (owed : List StackBoundary.Frame) : Prop :=
  ∀ f ∈ owed, byteAt f.bytes 0 / 16 = 4 → v4MF f.bytes = true → WellFormed4 f.bytes ∧ Clean4 f.bytes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame}

theorem _root_.IpLayerQueue.Owes.clean_parts (owes : Owes mem q owed) : CleanParts owed := by
  obtain ⟨held, holds, rfl⟩ := owes
  intro f inside version more
  obtain ⟨m, there, inside⟩ := List.mem_flatMap.mp inside
  obtain ⟨now, sound, -, -, rfl⟩ := (holds.sound m there).frame f inside
  have way := sound.way
  unfold OwedMessage.first at version more ⊢
  split at way
  · rename_i whole
    rw [ite_eq_left whole] at version more
    simp [endsMessage, version, more] at way
  · rename_i cut
    rw [ite_eq_right cut] at version more ⊢
    have waiting := way.waiting
    have small := way.small
    obtain ⟨four, -⟩ | ⟨six, -⟩ := way.datagram
    · have most := way.most4 four
      simp only [OwedMessage.fragment, OwedMessage.header, OwedMessage.left, four, ↓reduceIte] at waiting ⊢
      exact OwedMessage.fragment4_formed _ _ _ (by omega) (by omega)
    · rw [OwedMessage.fragment, ite_eq_right (by omega), (OwedMessage.fragment6_octets _ _ _ _).1] at version
      cases version

end IpLayerTop
