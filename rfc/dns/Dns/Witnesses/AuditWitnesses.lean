import Dns.Witnesses.Fixtures

section

namespace Dns.AuditWitnesses
open Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
#print axioms crit01_pos_ent
#print axioms crit01_neg_existing_and_ent
#print axioms crit01_pos_wildcard_cname
#print axioms crit01_neg_wildcard
#print axioms crit02_pos_dname
#print axioms crit02_neg_absent_noerr
#print axioms crit03_pos_ent_wildcard
#print axioms crit03_neg_ent_wildcard_nx
#print axioms crit04_pos_qr
#print axioms crit04_neg_reflected_query
#print axioms crit05_pos_dnssec_authority
#print axioms crit05_neg_no_do
#print axioms crit06_pos_non_edns_formerr
#print axioms crit06_neg_non_edns_noerr_and_silent
#print axioms crit07_pos_capped
#print axioms crit07_neg_exceeds_cap
#print axioms crit08_pos_lookup
#print axioms crit08_neg_inverted_and_empty
#print axioms mod01_pos_formerr
#print axioms mod01_neg_oversized_formerr
#print axioms mod02_pos_non_in_unknown
#print axioms mod02_neg_in_srv_and_https
#print axioms mod03_pos_notauth_tsig
#print axioms mod03_neg_tsig_caa_nsec
#print axioms mod04_pos_aa_covers
#print axioms mod04_neg_bailiwick_and_rrsig
#print axioms mod05_pos_msb_clamped
#print axioms mod05_neg_msb_unclamped
#print axioms mod06_pos_qr_and_do
#print axioms mod06_neg_qr_and_do
#print axioms mod07_pos_lookup_result
#print axioms mod07_neg_lookup_result
#print axioms mod08_pos_rtt_and_ancestor
#print axioms mod08_neg_rtt_and_ancestor
#print axioms mod09_pos_opt_strip
#print axioms mod09_neg_opt_flip_do

#print axioms n1_pos_cname_nxdomain
#print axioms n1_neg_cname_absent_noerr
#print axioms n2_neg_dname_nx_and_nodata
#print axioms n3_pos_served_ok
#print axioms n3_neg_lie_and_status
#print axioms n4_pos_cname_followed
#print axioms n4_neg_alias_nodata
#print axioms n5_pos_parent_cut_ds
#print axioms n5_neg_parent_cut_ns
#print axioms n6_pos_nonEdns_overflow
#print axioms n6_neg_nonEdns_silent
#print axioms n7_pos_retransmitted_lookup
#print axioms n7_neg_one_shot_and_fast_retry
#print axioms n8_pos_referral_temp_fail_and_nodata
#print axioms n8_neg_referral_not_dataNotFound
#print axioms n9_pos_failure_cache
#print axioms n9_neg_future_cached
#print axioms n10_pos_compatible_with_5452
#print axioms n10_neg_rejects_valid_match
#print axioms n11_pos_full_range
#print axioms n11_neg_fixed_port
#print axioms n12_pos_exact_decremented
#print axioms n12_neg_ttl_zero
#print axioms n13_pos_closed_tcp_silent
#print axioms n13_neg_fresh_id_flood_and_closed_tcp_reply
#print axioms n17_pos_relay_upstream_caa_nsec
#print axioms n17_neg_load_bad_caa_nsec
#print axioms n18_pos_non_pseudo_bitmap
#print axioms n18_neg_tkey_rejected

#print axioms answerName_noFollow
#print axioms q1_pos_cname_any_stop
#print axioms q1_neg_cname_nx_any_nodata


#print axioms wc_src_equiv
#print axioms wc_src_of
#print axioms wc_stop
#print axioms q1_pos_wildcard_cname_any_stop
#print axioms q1_neg_wildcard_cname_nx_any_nodata


#print axioms dnameSubstitute_yx_congr
#print axioms qyx_pos_two_hop
#print axioms qyx_neg_unjustified

end Dns.AuditWitnesses

end
