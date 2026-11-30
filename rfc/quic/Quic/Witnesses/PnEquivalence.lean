import Quic.Facts.PnEquivalence
import Quic.Witnesses.Fixtures
import SerialArithmetic
import WirePrelude
import WireVarint

section

namespace QuicSpec
/-- A.3 example: largest 0xa82f30ea, 16-bit value 0x9b32 decodes to
0xa82f9b32. -/
example : PnDecode (0xa82f30ea + 1) 2 0x9b32 0xa82f9b32 := by unfold PnDecode; decide

-- At exhaustion the raw candidate is rejected by the range check, rather
-- than reinterpreted as an old packet one window below it.
example : PnDecode (2 ^ 62) 1 0 (2 ^ 62) := by unfold PnDecode; decide
example : ¬ PnDecode (2 ^ 62) 1 0 (2 ^ 62 - 256) := by unfold PnDecode; decide

end QuicSpec

end

section

namespace QuicSpec.Before
end QuicSpec.Before
namespace QuicSpec.PnEquivalence
#print axioms pnDecode_eq
#print axioms pnDecode_iff

end QuicSpec.PnEquivalence

end
