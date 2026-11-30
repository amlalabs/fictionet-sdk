import Udp.Witnesses.Fixtures

section

namespace Udp.Host
open Udp
variable {Message : Type}
#print axioms model_step
#print axioms step_total
#print axioms arrival_outcome
#print axioms arrival_delivers
#print axioms receive_returns
#print axioms icmp_passes_up
#print axioms send_sends
#print axioms bind_binds
#print axioms model_bind_selects
#print axioms query_answers
#print axioms idle_not_host
#print axioms idle_fails_receive
#print axioms idle_fails_icmp
#print axioms idle_fails_send
#print axioms idle_fails_bind
#print axioms idle_fails_query
#print axioms lost_when_waiting
#print axioms exSend6_sent
#print axioms stuck_without_specDest
#print axioms icmp_check_needed
#print axioms delivered_after_bind
#print axioms held_returned
#print axioms delivered_and_returned_premise

end Udp.Host

end
