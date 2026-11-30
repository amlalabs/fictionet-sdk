import Ip.Spec.WireSpec
import StackBoundary
import WirePrelude

section

namespace FictionetSpec.Ip
namespace RfcExamples
set_option maxRecDepth 4096
end RfcExamples
/-- Every ICMP encoding a sender meeting `Icmp4EncoderContract` returns is
received by a receiver meeting `Icmp4ReceiverContract` as the same message,
including its entire quotation. The receiver may not silently lose an
error. -/
theorem icmp4_roundtrip {decode : Bytes → Except Icmp4Error Icmp4Message}
    {encode : Icmp4Message → Option Bytes} (receiver : Icmp4ReceiverContract decode)
    (sender : Icmp4EncoderContract encode) {x b}
    (encoded : encode x = some b) : decode b = .ok x := by
  obtain ⟨noErrors, meaning, _⟩ := sender.1 x b encoded
  obtain ⟨decoded, accepted⟩ := receiver.accepts_valid b noErrors
  have same := (receiver.accepts_with_meaning b decoded accepted).symm.trans meaning
  cases Option.some.inj same
  exact accepted

theorem icmp6_roundtrip {decode : BitVec 128 → BitVec 128 → Bytes → Except Icmp6Error Icmp6Message}
    {encode : BitVec 128 → BitVec 128 → Icmp6Message → Option Bytes}
    (receiver : Icmp6ReceiverContract decode) (sender : Icmp6EncoderContract encode) {s d x b}
    (encoded : encode s d x = some b) : decode s d b = .ok x := by
  obtain ⟨noErrors, meaning, _⟩ := sender.1 s d x b encoded
  obtain ⟨decoded, accepted⟩ := receiver.accepts_valid s d b noErrors
  have same := (receiver.accepts_with_meaning s d b decoded accepted).symm.trans meaning
  cases Option.some.inj same
  exact accepted

end FictionetSpec.Ip

end
