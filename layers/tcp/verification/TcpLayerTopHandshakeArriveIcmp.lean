import TcpLayerTopHandshakeArriveIcmpQuoted
import TcpLayerTopHandshakeArriveIcmpHelpers
import TcpLayerTopHandshakeArriveIcmpObservers
import TcpLayerTopHandshakeArriveIcmpQuietTrace
import TcpLayerTopHandshakeArriveIcmpHostReads
import TcpLayerTopHandshakeArriveIcmpNote
import TcpLayerTopHandshakeArriveIcmpMatchedQuiet
import TcpLayerTopHandshakeArriveIcmpReportOn
import TcpLayerTopHandshakeArriveIcmpPathMtu

/-! # Phase 1 (`Handshake`): Complete `ArriveObl` for ICMP errors (`.Upward (.Error p e)`)

Proves the matched branches of `Tcp.report` and `icmp.Conn.icmp_error` for
`ArriveObl mem laws config key s l h now (.Upward (.Error p e))`:
* Matched row that keeps the error without a report: Source Quench, a quoted
  sequence outside SND.UNA..SND.NXT, or an in-flight hard or soft error with
  `settings.reports = .Off` (`arrive_icmp_matched_quiet`), via the selected
  record's own `[.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩)]`,
* Matched row with `settings.reports = .On` (soft or non-opening hard, in-flight) via
  `[.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩), .queueReport nm t r]`
  (`arrive_icmp_report_on`),
* Matched `TooBig` lowering `congestion.mss` on an established row while the RFC
  path limit stays (`arrive_icmp_path_mtu_cong`, given the matched record's RFC
  path feedback and SMSS cap as `hpath`), via
  `[.host (.conn nm .icmp), .host (.conn nm .congestion)]`.
Unmatched errors are `arrive_icmp_unmatched_with`; the opening close and the dispatcher
are in `TcpLayerTopHandshakeArriveIcmpEnd`.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeArriveIcmpQuoted`: Tcp.report's quoted four-tuple and sequence number as icmpQuotedPair and quotedSeq
- `TcpLayerTopHandshakeArriveIcmpHelpers`: entry times, caSum, IncReopens and HostCalls helpers for two appended entries
- `TcpLayerTopHandshakeArriveIcmpObservers`: trace observers after a lone matched .icmp entry
- `TcpLayerTopHandshakeArriveIcmpQuietTrace`: EndpointTraceUntimed and no pending obligations after a quiet ICMP entry
- `TcpLayerTopHandshakeArriveIcmpHostReads`: the host's readings after an ICMP entry on an existing connection
- `TcpLayerTopHandshakeArriveIcmpNote`: the row records over a matched ICMP note
- `TcpLayerTopHandshakeArriveIcmpMatchedQuiet`: case 1/3: a matched ICMP error the row keeps without a report
- `TcpLayerTopHandshakeArriveIcmpReportOn`: case 4: a matched ICMP error with reports on
- `TcpLayerTopHandshakeArriveIcmpPathMtu`: case 2b: a matched TooBig lowering congestion.mss on an established row
-/
