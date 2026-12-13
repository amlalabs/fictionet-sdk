import FictionetInterfaceDatagrams.Groups.ErroredSharedASliceU8_message
import FictionetInterfaceDatagrams.Groups.IcmpMessage_read_fields
import Library
import DatagramsInterface.Effect.Octet

/-! # The ICMP fields supplied by the carrier -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The ICMP type, code and type-specific bytes the carrier supplied. -/
def erroredMessageOf (self : Errored (Slice U8)) : IcmpMessage :=
  self.icmp

/-- The generated projection returns the recorded ICMP message. -/
theorem errored_message_eq (self : Errored (Slice U8)) :
    ErroredSharedASliceU8.message self = ok (erroredMessageOf self) := rfl

/-- Each raw ICMP field is read from its available octet or uses the default. -/
theorem icmp_message_fields_readable (packet : Slice U8) (position : Usize) :
    ∃ message, IcmpMessage.read_fields packet position = ok message := by
  have readOctet (at_ : Usize) : octet packet at_ ⦃ _ => True ⦄ := by
    unfold octet
    by_cases inside : at_ < Slice.len packet
    · simp only [inside, ↓reduceIte]
      step with Slice.index_usize_spec packet at_ (by scalar_tac)
    · simp [inside, WP.spec_ok]
  have parsed : IcmpMessage.read_fields packet position ⦃ _ => True ⦄ := by
    unfold IcmpMessage.read_fields
    simp only [lift, bind_ok]
    repeat step with readOctet
  obtain ⟨message, actual, _⟩ := Library.ok_of_spec parsed
  exact ⟨message, actual⟩

/-- The recorded ICMP kind is the first octet at the carrier's message offset. -/
theorem icmp_message_fields_read_kind (packet : Slice U8) (position : Usize)
    (message : IcmpMessage) (read : IcmpMessage.read_fields packet position = ok message) :
    message.kind = packet.val.getD position.val 0#u8 := by
  unfold IcmpMessage.read_fields at read
  simp only [octet_eq, lift, bind_ok, Result.ok.injEq] at read
  rw [← read]

end DatagramsEffect
