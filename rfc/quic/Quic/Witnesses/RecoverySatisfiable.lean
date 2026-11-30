import Quic.Witnesses.Fixtures

section

namespace QuicSpec.RecoverySatisfiable
open QuicSpec QuicSpec.Recovery
#print axioms pto_satisfiable
#print axioms pto_unset_fails
#print axioms persistent_satisfiable
#print axioms persistent_step
#print axioms persistent_needs_establishing
#print axioms estimator_duration
#print axioms persistent_response_satisfiable
#print axioms persistent_unreduced_fails
#print axioms burst_satisfiable
#print axioms burst_fails
#print axioms spin_satisfiable
#print axioms spin_wrong_fails
#print axioms newreno_choice
#print axioms ignoring_choice_fails

end QuicSpec.RecoverySatisfiable

end
