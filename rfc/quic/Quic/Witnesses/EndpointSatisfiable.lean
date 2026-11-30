import Quic.Witnesses.Fixtures

section

namespace QuicSpec.EndpointSatisfiable
open QuicSpec QuicSpec.Endpoint
open QuicSpec.Migration (Address)
#print axioms endpoint_satisfiable
#print axioms zero_length_fails
#print axioms cids_fails
#print axioms retirement_fails
#print axioms load_balancing_fails
#print axioms kind_fails
#print axioms client_tokens_fails
#print axioms future_fails
#print axioms new_tokens_fails
#print axioms check_fails
#print axioms scheme_fails

end QuicSpec.EndpointSatisfiable

end
