import Dns.Witnesses.Fixtures

section

namespace Dns.DoNothing
open Dns.Run Dns.Resolver Dns.Satisfiable
#print axioms silent_run
#print axioms untaken_pipeline
#print axioms silent_l5
#print axioms tcIgnored_fails
#print axioms noNegativeCache_fails
#print axioms blocking_middlebox

end Dns.DoNothing

end
