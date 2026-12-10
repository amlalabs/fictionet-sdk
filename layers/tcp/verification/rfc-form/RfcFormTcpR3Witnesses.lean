import RfcFormTcpR3Fixtures
import RfcFormTcpR3Traces
import RfcFormTcpR3RecReadsInv
import RfcFormTcpR3FourTuple
import RfcFormTcpR3CrossInc
import RfcFormTcpR3Icmp
import RfcFormTcpR3Reopened
import RfcFormTcpR3Relisten
import RfcFormTcpR3TimeWaitSyn
import RfcFormTcpR3Handoff

/-! # TCP `rfc-form` positive and negative witnesses

Self-contained positive and negative witnesses exercising the whole-host and
cross-incarnation TCP specification obligations in `RfcFormTcp` and
`RfcFormTcpHost`:

1. `HostForm.HostRules` (4-tuple uniqueness across distinct live
   connection records, including `.openActive` collision checks even when
   `x.pair = none`):
   - Positive: two distinct live records (`nm = 1`, `nm = 2`) owning different
     4-tuples (`p1 ≠ p2`), each starting with a genuine `.openActive` and valid
     wire `<SYN>`, satisfy FULL `(HostForm.form ...).Allowed` (both `RecReads`
     with full `EndpointTrace` and `HostRules`).
   - Negative (1): two distinct live records (`nm = 1 ≠ nm = 2`) opening and
     sending `<SYN>` for the same 4-tuple `p1` fail `(HostForm.form ...).Allowed`
     (for ALL `cs`).
   - Negative (2): record `nm = 2` issuing `.openActive` for `p1` (with
     `x.pair = some p1`) while `nm = 1` holds a live TCB for `p1` fails
     `(HostForm.form ...).Allowed` (for ALL `cs`).
   - Negative (3): record `nm = 2` issuing `.openActive` for `p1` with
     `x.pair = none` while `nm = 1` holds a live TCB for `p1` STILL fails both
     `HostRules` and `(HostForm.form ...).Allowed` (for ALL `cs`).

2. Timestamps across incarnations (genuine two-incarnation logs where incarnation 1
   validly ends via passive OPEN + CLOSE + `.userClose`, and `localAddress`
   consistency on `.closed` / `.discarded`):
   - Positive (1): genuine 2-incarnation log with non-decreasing timestamps
     (`t = 100` then `t = 150`) satisfies FULL `(TcpProtoSpec.form ...).Allowed`.
   - Negative (1): genuine 2-incarnation log with decreasing timestamps
     (`t = 100` then `t = 50`) satisfies ALL 7 non-timestamp clauses of `Reads`
     (including `Linked`, `Reopens`, last-log clause, `Ev.Ok`, and full
     `EndpointTrace` for BOTH incarnations), and fails ONLY `Pairwise`, hence
     `¬ (TcpProtoSpec.form ...).Allowed` (for ALL `cs`) and
     `¬ (HostForm.form ...).Allowed` (for ALL `cs`).
   - Positive & Negative (2): `.closed` and `.discarded` host events with
     matching vs mismatched `localAddress` (`a.s.ip.localAddress = a.destination`
     and `s.ip.localAddress = dst`).

3. `M6` (RFC 9293 §3.9.2.2 MUST-54 ICMP demultiplexing in `HostForm.EvOk`):
   - Positive: an IPv4 ICMP error quoting `p1`'s IP addresses and TCP ports
     (`protocol = 6`) delivered to live TCB `p1` satisfies `HostForm.EvOk`.
   - Negatives: wrong quoted TCP ports (`p2` delivered to `p1`, both with
     `x.pair = some p1` and `x.pair = none`), wrong quoted IP addresses, wrong
     protocol (`17`), and delivery to a record without a live TCB all violate
     `HostForm.EvOk`.

4. `M3` (RFC 9293 §3.10.7.1 / §3.6.1 MAY-2 `(c.start == .reopened)` wiring in
   `RfcFormTcp.Reads` and `HostForm.Inc.Ok`):
   - Negative: a fresh log `[.entry (.received peerSyn recvMore1)]` with no
     `OPEN` is rejected by `(TcpProtoSpec.form ...).Allowed` for EVERY `cs` and
     EVERY configuration.
   - Positive: a `.reopened` incarnation (`c.start == .reopened = true`) passes
     `SynRequiresOpenOk`, `connectionLive = true`, and `UserCallsStateOk` for a
     subsequent `SEND`, whereas a `.fresh` incarnation fails all three.
-/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

#print axioms v21_resumed_reopened_pos_neg
#print axioms s2_stateOf_active_open_pos_neg
#print axioms passive_hard_icmp_close_returns_to_listen
#print axioms toListen_returns_beside_another_listener
#print axioms r3c9_pos_two_connections_allowed
#print axioms r3c9_neg_duplicate_four_tuple_not_allowed
#print axioms r3c9_neg_openActive_collision_not_allowed
#print axioms r3c9_m1_neg_openActive_pair_none_violates_hostRules
#print axioms r3c9_m1_neg_openActive_pair_none_not_allowed
#print axioms r3m5_pos_two_inc_allowed
#print axioms r3m5_neg_two_inc_only_pairwise_fails
#print axioms r3m5_neg_host_decreasing_timestamps_not_allowed
#print axioms r3m5_pos_closed_localAddress_evOk
#print axioms r3m5_pos_discarded_localAddress_evOk
#print axioms r3m5_pos_hostRules_monotonic_and_localAddress
#print axioms r3m5_neg_closed_localAddress_mismatch_violates_evOk
#print axioms r3m5_neg_discarded_localAddress_mismatch_violates_evOk
#print axioms m6_pos_icmp_demux_evOk
#print axioms m6_neg_icmp_wrong_ports_violates_evOk
#print axioms m6_neg_icmp_wrong_ip_violates_evOk
#print axioms m6_neg_icmp_wrong_proto_violates_evOk
#print axioms m6_neg_icmp_no_live_tcb_violates_evOk
#print axioms m3_neg_fresh_syn_without_open_not_allowed
#print axioms m3_pos_reopened_flag_allows_syn_and_live
#print axioms tw_stale_syn_host_pos
#print axioms tw_stale_syn_host_neg_false_when_listener_on
#print axioms tw_stale_syn_host_no_listener_fallback
#print axioms tw_noSendRoom_non_handoff_branch
#print axioms tw_handoff_isn_clamp_necessary_and_allowed
#print axioms ordinary_passive_open_isn_formula_binds
#print axioms tw_handoff_mismatch_and_scoping_no_exemption

end R3Witnesses
end TcpProtoSpec
