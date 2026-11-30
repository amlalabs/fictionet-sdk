import Udp.Witnesses.Fixtures

section

namespace Udp.Host.AuditR3
open Udp Udp.Host
#print axioms r3_c2_pos_too_big_passed_up
#print axioms r3_c2_neg_too_big_not_passed_up_rejected
#print axioms r3_c2_pos_send_fits_ip_mmsS
#print axioms r3_c2_neg_send_over_ip_mmsS
#print axioms r3_c3_pos_keepalive_computed_checksum
#print axioms r3_c3_neg_keepalive_zero_checksum_rejected
#print axioms r3_m2_pos_padded_v4_and_routed_v6_fit
#print axioms r3_m2_neg_padding_and_routing_header_overflows
#print axioms r3_m3_pos_unicast_icmp_allowed
#print axioms r3_m3_neg_net0_icmp_forbidden
#print axioms r3_m1_query_follows_ip
#print axioms r3_m2_overlaps_family

end Udp.Host.AuditR3

end
