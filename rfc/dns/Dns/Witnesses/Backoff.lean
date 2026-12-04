import Dns.Witnesses.Fixtures

section

namespace Dns.BackoffWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable
#print axioms fallback_ok
#print axioms fallback_old_rejected
#print axioms resend_rejected

end Dns.BackoffWitnesses

end
