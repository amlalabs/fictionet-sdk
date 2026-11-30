import Dns.Witnesses.Fixtures

section

namespace Dns.PortWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable
#print axioms configured_port_ok
#print axioms other_port_rejected
#print axioms lookup_l1p
#print axioms l1w_rejected
#print axioms unconfigured_rejected

end Dns.PortWitnesses

end
