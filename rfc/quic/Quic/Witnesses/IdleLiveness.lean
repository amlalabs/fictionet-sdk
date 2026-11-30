import Quic.Facts.IdleLiveness
import Quic.Witnesses.Fixtures

section

namespace QuicSpec.IdleLiveness
open QuicSpec QuicSpec.Connection QuicSpec.Machines
#print axioms idle_closes
#print axioms idle_discards
#print axioms stay_open_fails
#print axioms example_discards

end QuicSpec.IdleLiveness

end
