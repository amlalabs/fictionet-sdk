import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Queue.Frames
import IpLayer.Inv.Owes

/-! # The protocol of the IPv4 messages owed

IP owes only messages of its own, of ICMP or of IGMP, and a fragment has the protocol of its datagram. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerQueue
open FictionetSpec.Ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame}

theorem _root_.IpLayerQueue.Owes.protocol4 (owes : Owes mem q owed) :
    ∀ f ∈ owed, byteAt f.bytes 0 / 16 = 4 → v4Protocol f.bytes = 1 ∨ v4Protocol f.bytes = 2 := by
  obtain ⟨held, holds, rfl⟩ := owes
  intro f inside four
  obtain ⟨m, there, inside⟩ := List.mem_flatMap.mp inside
  obtain ⟨now, sound, -, -, rfl⟩ := (holds.sound m there).frame f inside
  have way := sound.way
  unfold OwedMessage.first at four ⊢
  split at way
  · rename_i whole
    rw [ite_eq_left whole] at four ⊢
    exact sound.own.protocol4 four
  · rename_i cut
    rw [ite_eq_right cut] at four ⊢
    have waiting := way.waiting
    have small := way.small
    obtain ⟨hop, formed, -⟩ | ⟨hop, -⟩ := way.datagram
    · have most := way.most4 hop
      simp only [OwedMessage.fragment, hop, ↓reduceIte]
      rw [(OwedMessage.fragment4_place _ (by omega)).protocol]
      exact sound.own.protocol4 formed.2.1
    · rw [OwedMessage.fragment, ite_eq_right (by omega), (OwedMessage.fragment6_octets _ _ _ _).1] at four
      cases four

end IpLayerTop
