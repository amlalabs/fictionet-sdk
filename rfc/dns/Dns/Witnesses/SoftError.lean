import Dns.Witnesses.Fixtures

section

namespace Dns.SoftErrorWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable
#print axioms workUsed_ok
#print axioms l5_ok
#print axioms pastDeadline_ok
#print axioms allFailed_ok
#print axioms ednsRefused_ok
#print axioms tcOverTcp_ok
#print axioms oneShot_rejected
#print axioms unreachable_ok
#print axioms unreachable_rejected

end Dns.SoftErrorWitnesses

end
