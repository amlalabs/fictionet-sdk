import TcpLayerTopHandshakeIcmpSpecsErrored
import TcpLayerTopHandshakeIcmpSpecsQuoted
import TcpLayerTopHandshakeIcmpSpecsPathMtu
import TcpLayerTopHandshakeIcmpSpecsReading
import TcpLayerTopHandshakeIcmpSpecsFlightAbort
import TcpLayerTopHandshakeIcmpSpecsUpsert
import TcpLayerTopHandshakeIcmpSpecsHostReads

/-! # Phase 1 ICMP per-function `*_spec` lemmas, quoted-header bridge, and 2-event `HostReads`

Small, self-contained specs for `Tcp.report` and `icmp.Conn.icmp_error`:
* `errored_bytes_spec`, `errored_original_header_spec_full`, `errored_ipv6_spec`,
  `errored_message_spec`
* `quoted_ends_spec`, `icmp_quoted_pair_and_seq` (exact bridge to `icmpQuotedPair`
  and `IcmpError.quotedSeq`)
* `tcp_connection_spec` (exact spec of `Tcp.connection`)
* `path_mtu_spec`, `icmp_reading_spec`, `icmp_error_spec`, `seqInFlight_of_lift_seq`,
  `abort_syn_sent_spec`
* `upsertReport_icmp_spec` (coalescing `.icmp` report slot in `pendingReports`)
* `hostReads_append2_existing_conn` (2-event extension of a live incarnation in `HostReads`)
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeIcmpSpecsErrored`: Usize casts and the octet and ErroredSharedASliceU8 specs of the quoted header
- `TcpLayerTopHandshakeIcmpSpecsQuoted`: quoted_ends_spec, the icmpQuotedPair and quotedSeq bridge and the quote's disposition
- `TcpLayerTopHandshakeIcmpSpecsPathMtu`: path_mtu_spec: the Path MTU window, the floor and the legacy plateau
- `TcpLayerTopHandshakeIcmpSpecsReading`: icmp_reading_spec, the Path MTU feedback and icmp_error_spec
- `TcpLayerTopHandshakeIcmpSpecsFlightAbort`: seqInFlight from lift_seq, the hard close and abort_syn_sent_spec
- `TcpLayerTopHandshakeIcmpSpecsUpsert`: the upsertReport coalescing spec for .icmp
- `TcpLayerTopHandshakeIcmpSpecsHostReads`: the two-event HostReads extension for a live incarnation
-/
