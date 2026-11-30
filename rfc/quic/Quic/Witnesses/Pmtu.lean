import Quic.Facts.Pmtu
import Quic.Witnesses.Fixtures

section

namespace QuicSpec.PmtuProofs
open QuicSpec
#print axioms icmp_satisfiable
#print axioms icmp_low_ignored
#print axioms icmp_never_raises
#print axioms ports_required
#print axioms cease_sending
#print axioms close_still_sent

end QuicSpec.PmtuProofs

end
