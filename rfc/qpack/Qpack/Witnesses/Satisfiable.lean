import Qpack.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Qpack.Properties.Exchange
open Qpack
/-- The sections are the octets of Appendix B.1, B.2 and B.4. -/
example : s0 = [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74,
    0x6d, 0x6c] := by decide +kernel
example : s4 = [0x03, 0x81, 0x10, 0x11] := by decide +kernel
example : s8 = [0x05, 0x00, 0x80, 0xc1, 0x81] := by decide +kernel

end Qpack.Properties.Exchange
namespace Qpack.Properties.DoNothing
open Qpack
end Qpack.Properties.DoNothing

end
