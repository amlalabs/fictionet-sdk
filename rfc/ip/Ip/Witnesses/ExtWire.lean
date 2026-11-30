import Ip.Witnesses.Fixtures

section

namespace FictionetSpec.Ip
namespace RfcExamples
set_option maxRecDepth 4096

/-- RFC 4303 section 2.6: a dummy can carry opaque payload bytes while
retaining the ESP fixed header and plaintext trailer. The tag bytes here are
opaque; cryptographic validity belongs to the SA provider. -/
example :
    EspPlaintextEncodes false 0 4 true ⟨[42, 43], [], 59⟩ [42, 43, 0, 59] ∧
    EspEncodes ⟨256, 1, [42, 43, 0, 59, 0, 0, 0, 0]⟩
      [0, 0, 1, 0, 0, 0, 0, 1, 42, 43, 0, 59, 0, 0, 0, 0] := by
  unfold EspPlaintextEncodes EspEncodes
  decide +kernel

end RfcExamples
end FictionetSpec.Ip

end
