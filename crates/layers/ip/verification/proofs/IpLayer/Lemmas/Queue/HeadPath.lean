import Ipv6Write
import IpLayer.Lemmas.Queue.FragmentOctets
import IpLayer.Lemmas.Queue.Head
import IpLayer.Lemmas.Queue.Pop

/-! # The path of the packet that goes next

A fragment goes by the addresses of its message, so the path read in the octets of the message is the
fragment's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {m : OwedMessage} {held : List OwedMessage}

/-- What `drop_unfitting` reads in the octets of the first message `m`: the IPv6 header, which names the destination of
every packet the message leaves in, if they are IPv6 packets. -/
structure HeadPath (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (m : OwedMessage) (bytes : Slice U8) (header : Option fictionet_proto_ip.ipv6.Fixed) : Prop where
  first : icmp.Icmp.first_bytes mem q = ok bytes
  fixed : fictionet_proto_ip.ipv6.fixed bytes = ok header
  none_ : header = none → ∀ now : OwedMessage, now.Sound → now.toFrame = m.toFrame →
    ¬ (40 ≤ now.first.bytes.length ∧ byteAt now.first.bytes 0 / 16 = 6)
  some_ : ∀ h, header = some h → ∀ now : OwedMessage, now.Sound → now.toFrame = m.toFrame →
    40 ≤ now.first.bytes.length ∧ byteAt now.first.bytes 0 / 16 = 6 ∧
      destination6 now.first.bytes = natBytes 16 h.destination.val

theorem HeadPlace.path {ms : Slice icmp.Message} {bs : Slice U8} {r : icmp.Message} (place : HeadPlace mem q m ms bs r)
    (holds : Holds mem q held) (slices : HoldsSlices mem q held ms bs) : ∃ bytes header,
      HeadPath mem q m bytes header := by
  obtain ⟨bytes, first, octets⟩ := place.first_bytes holds slices
  obtain ⟨header, fixed, read⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C bytes)
  rw [← wire_eq, octets] at read
  have six : 40 ≤ m.bytes.length → v6Version m.bytes = 6 → ∃ h, header = some h := fun whole version => by
    cases header with
    | some h => exact ⟨h, rfl⟩
    | none => exact read.elim (fun short => absurd whole (Nat.not_le.mpr short.1)) fun bad => absurd version bad.2.2
  refine ⟨bytes, header, first, fixed, fun none_ now sound same => ?_, ?_⟩
  · rw [show m.bytes = now.bytes from congrArg (·.bytes) same.symm] at six
    rintro ⟨whole, version⟩
    unfold OwedMessage.Sound at sound
    unfold OwedMessage.first at whole version
    split at sound
    · rw [ite_eq_left ‹_›] at whole version
      obtain ⟨h, some_⟩ := six whole version
      cases none_.symm.trans some_
    · rw [ite_eq_right ‹_›] at version
      have waiting := sound.waiting
      rcases sound.datagram with ⟨four, -⟩ | ⟨long, version, -⟩
      · simp only [OwedMessage.fragment, four, ↓reduceIte, (OwedMessage.fragment4_octets _ _ _).1] at version
        omega
      · simp only [OwedMessage.header, long, Nat.reduceEqDiff, ↓reduceIte] at waiting
        obtain ⟨h, some_⟩ := six (by omega) version
        cases none_.symm.trans some_
  · rintro h rfl now sound same
    rw [show m.bytes = now.bytes from congrArg (·.bytes) same.symm] at read
    unfold OwedMessage.Sound at sound
    unfold OwedMessage.first
    split at sound
    · rw [ite_eq_left ‹_›]
      exact ⟨read.1, read.2.1, by rw [IpLayerV6.destination6_eq _ read.1, read.2.2.2.2.2.2]⟩
    · rw [ite_eq_right ‹_›, sound.fragment_length]
      rcases sound.datagram with ⟨-, whole, -⟩ | ⟨long, -⟩
      · exact absurd (whole.2.1.symm.trans read.2.1) (by decide)
      · have not4 : now.nextHop.length ≠ 4 := by omega
        simp only [OwedMessage.fragment, not4, ↓reduceIte, (OwedMessage.fragment6_octets _ _ _ _).1,
            OwedMessage.fragment6_destination,
          read.2.2.2.2.2.2, and_true]
        omega

end IpLayerQueue
