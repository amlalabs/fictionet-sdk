import Ip.Witnesses.Fixtures

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditClaudeWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness
#print axioms loopWire_plain
#print axioms loopDatagram_options
#print axioms loopWire_meaning
#print axioms loopWire_encodes
#print axioms loop_hostMaySend
#print axioms loop_built
#print axioms loop_firstHop
#print axioms tsFull_mustReject_default

#print axioms init_udp_broadcast_may_send
#print axioms init_unicast_refused
#print axioms init_host_number_source_refused
#print axioms init_non_udp_refused
#print axioms uninitialized_zero_source_refused
#print axioms acquiring_takes_unicast_offer
#print axioms not_acquiring_discards_unicast_offer
#print axioms acquiring_discards_link_broadcast_unicast
#print axioms acquiring_discards_non_udp
#print axioms acquiring_discards_fragment

#print axioms dad_ns_from_unspec_initializes
#print axioms rs_from_unspec_initializes
#print axioms tcp_from_unspec_not_built
#print axioms icmp_unicast_from_unspec_not_built
#print axioms ns_hop_limit_from_unspec_not_built
#print axioms ns_without_init_not_built

end FictionetSpec.Ip.AuditClaudeWitnesses

end
