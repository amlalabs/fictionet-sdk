import Dns.Witnesses.Fixtures

section

namespace Dns.AuditClaudeWitnesses
open Dns Dns.Run Dns.Resolver Dns.Satisfiable Dns.Encode Dns.AuditWitnesses
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
attribute [local simp] Message.records Message.additionalRRs Message.opt? Message.rcode isTsigOrSig0 Rcode.baseLimit RRType.isQueryOnly RRClass.any Rcode.formErr Rcode.badVers Rcode.noError Rcode.nxDomain Rcode.notImp StandardQuestionOverflow RRType.axfr Opt.dnssecOk RRType.a RRType.ns RRType.cname RRType.soa RRType.mx RRType.aaaa RRType.md RRType.mf RRType.mb RRType.mg RRType.mr RRType.any RRType.mailb RRType.maila Opcode.query
#print axioms gone_absent
#print axioms rejected_by_zoneAnswerComplete
#print axioms rejected_by_zoneWildcardRules
#print axioms soa_required
#print axioms dnameZoneStructure
#print axioms dname_match
#print axioms nx_accepted
#print axioms nodata_accepted
#print axioms no_dname_no_cname
#print axioms zs
#print axioms alias_nodata_accepted
#print axioms cname_missing
#print axioms dec_rLie
#print axioms lit_rLie
#print axioms sr_rLie
#print axioms enc_rLie
#print axioms rt_rLie
#print axioms dec_rStatus
#print axioms lit_rStatus
#print axioms sr_rStatus
#print axioms enc_rStatus
#print axioms rt_rStatus
#print axioms served_lie
#print axioms served_status
#print axioms lie_breaks_zone_rules
#print axioms ds_usable
#print axioms aa_forbidden
#print axioms clientSessionIdle_literal
#print axioms standardQuestionError_trivial
#print axioms nonEdns_silent_on_overflow
#print axioms one_shot_lookup_ok
#print axioms failure_cached_for_a_million_seconds
#print axioms tfna_closed
#print axioms retryExhaustion_is_just_stopped
#print axioms udp_conjunct_engine_free
#print axioms tcp_conjunct_engine_free
#print axioms decT_rRef
#print axioms referral_not_nodata
#print axioms referral_forces_dataNotFound
#print axioms tab_lRef
#print axioms lookup_referral_dataNotFound
#print axioms fixed_port_is_unpredictable
#print axioms negServes_ttl_zero
#print axioms recommended_contradicts_5452
#print axioms tkey_passes_tsig_fails
#print axioms decode_nsec_tkey
#print axioms senderRules_nsec_tkey
#print axioms encodes_nsec_tkey
#print axioms decode_upstream
#print axioms relay_forbidden
#print axioms relay_nsec_forbidden
#print axioms rcode_lt
#print axioms overflow_conclusion_vacuous
#print axioms udp_branch_fixed
#print axioms tcp_branch_fixed

end Dns.AuditClaudeWitnesses

end
