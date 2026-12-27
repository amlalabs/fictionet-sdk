import IpHostAuditR3Witnesses.Shared
import IpHostAuditR3Witnesses.Reassembly
import IpHostAuditR3Witnesses.FragIcmp
import IpHostAuditR3Witnesses.FragmentOfFragments
import IpHostAuditR3Witnesses.Answer4
import IpHostAuditR3Witnesses.OutFrag4
import IpHostAuditR3Witnesses.Send6AndMisc

/-!
# Positive and negative witnesses for `RfcFormIpHost`

For each rule of `RfcFormIpHost.lean` covered here, this module provides:
* a **positive witness** (a concrete valid RFC scenario proved to satisfy `Step`
  / `whole`, ruling out deadlock or unsatisfiability), and
* a **negative witness** (a concrete RFC-violating scenario matching the
  a counterexample proved to be rejected, ruling out vacuity).
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.AuditR3Witnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole

/-! ## Axioms of key positive and negative witnesses -/

#print axioms hole_positive_frag4_held_and_releaseHeld
#print axioms hole_negative_releaseHeld_without_upper_release_rejected
#print axioms hole_negative_releaseHeld_wrong_key_rejected

/-- A Fragmentation Needed report quoting a local UDP datagram to the peer.
The report lowers the observed IPv4 MTU from 1500 to 1200. -/
private def fragNeededForPeer : List UInt8 :=
  let quote := withChecksum
    ([0x45, 0, 0x05, 0x78, 0, 0, 0x40, 0, 64, 17, 0, 0] ++ hostIp4 ++ peerIp4) 10
  let message := withChecksum ([3, 4, 0, 0, 0, 0, 0x04, 0xb0] ++ quote) 2
  withChecksum
    ([0x45, 0, 0, 48, 0, 0, 0, 0, 64, 1, 0, 0] ++ peerIp4 ++ hostIp4) 10 ++ message

private def ip4SizeQuery : PathKey := ⟨false, hostIp4, peerIp4, 0⟩

private def observedFragNeeded : State :=
  { initState with pmtu4 := initState.pmtu4.observeIcmp testCfg 0 fragNeededForPeer .unicast }

theorem ipv4_query_answers_the_learned_path_size :
    Step testCfg testCh observedFragNeeded (.maxSizes ip4SizeQuery 1480 1180) observedFragNeeded :=
  ⟨by unfold MaxSizesWithPmtu4 MaxSizes4; decide +kernel, rfl⟩

theorem ipv4_query_rejects_the_stale_link_size :
    ¬ ∃ q', Step testCfg testCh observedFragNeeded (.maxSizes ip4SizeQuery 1480 1480) q' := by
  rintro ⟨q', h, _⟩
  exact (by unfold MaxSizesWithPmtu4 MaxSizes4; decide +kernel : ¬ MaxSizesWithPmtu4 testCfg observedFragNeeded.paths
    observedFragNeeded.pmtu4 ip4SizeQuery 1480 1480) h

theorem ipv4_query_checks_the_destination_tag_in_a_shared_slot :
    let k : PathKey := ⟨false, hostIp4, [192, 0, 2, 62], 0⟩
    Step testCfg testCh observedFragNeeded (.maxSizes k 1480 1480) observedFragNeeded :=
  ⟨by unfold MaxSizesWithPmtu4 MaxSizes4; decide +kernel, rfl⟩

#print axioms ipv4_query_answers_the_learned_path_size
#print axioms ipv4_query_rejects_the_stale_link_size
#print axioms ipv4_query_checks_the_destination_tag_in_a_shared_slot

#print axioms r3_c1_positive_frag4_first
#print axioms r3_c1_positive_frag6_first
#print axioms r3_c1_negative_frag4_corrupt_state_rejected
#print axioms r3_c1_negative_frag6_corrupt_state_rejected
#print axioms r3_c2_positive_valid_frag6
#print axioms r3_c2_negative_unfrag_tcp6_rejected
#print axioms r3_c3_positive_2frag_udp4_complete
#print axioms r3_c3_negative_stale_checksum_rejected
#print axioms r3_c3_negative_oversized_rejected_and_drops
#print axioms r3_c4_positive_frag_icmp4_echo_reply
#print axioms r3_c4_positive_frag_icmp6_echo_reply
#print axioms r3_c4_positive_ecn_notect_ce_silent_drop
#print axioms r3_c4_negative_frag_icmp4_swallow_rejected
#print axioms r3_c4_negative_reasm_nd6_rfc6980_rejected
#print axioms r3_c4_negative_ecn_notect_ce_complete_rejected
#print axioms r3_c5_positive_send6_df_bad_args
#print axioms r3_c5_positive_send6_df_no_route
#print axioms r3_c5_positive_send6_df_mtu6_below_pmtu
#print axioms r3_c5_negative_send6_df_fragmented_rejected
#print axioms r3_c6_positive_reduced_pmtu_echo_reply_and_out
#print axioms r3_c6_positive_mtu68_carries4reply_frag_and_out
#print axioms r3_c6_negative_unfrag600_rejected
#print axioms r3_c8_positive_ptb500_discard
#print axioms r3_c8_negative_ptb500_deliver_rejected
#print axioms r3_m2_positive_recv4_ts_false
#print axioms r3_m2_negative_recv4_ts_false_drop_rejected
#print axioms r3_m4_positive_outUnsent_valid
#print axioms r3_m4_negative_outUnsent_bad_hop_rejected

end FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
