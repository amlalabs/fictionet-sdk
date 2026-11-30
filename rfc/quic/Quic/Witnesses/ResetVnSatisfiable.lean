import Quic.Witnesses.Fixtures

section

namespace QuicSpec.ResetVnSatisfiable
open QuicSpec QuicSpec.PacketWire QuicSpec.Satisfiable
theorem length_reset : reset.length = 40 := by decide

#print axioms reset_sent
#print axioms reset_received
#print axioms reset_must_drain
#print axioms vn_sent
#print axioms vn_abandon
#print axioms vn_must_abandon

end QuicSpec.ResetVnSatisfiable

end
