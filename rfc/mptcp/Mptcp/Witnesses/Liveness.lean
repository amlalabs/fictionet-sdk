import Mptcp.Facts.Liveness
import Mptcp.Witnesses.Fixtures

section

set_option autoImplicit false
namespace MptcpSpec.Liveness
open MptcpSpec MptcpSpec.Reactions
#print axioms join_establishes
#print axioms fastClose_ends

end MptcpSpec.Liveness

end
