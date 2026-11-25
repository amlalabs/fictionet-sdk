import TcpLayerTopHandshakeSynSentAgreedRttStall

/-! # SYN-SENT `Agreed` independence: R1, R2, timeouts and keep-alives

Before the peer's SYN is processed (RFC 9293 §3.10.7.3), no received segment
of the log was processed (`NoProc (proj tr)`), and these rules of the
endpoint log read the same for any two `Agreed` values:

* `r1Ok_agreed_noProc` (RFC 9293 §3.8.3 (b), (e)),
* `r2Ok_agreed_noProc` (RFC 9293 §3.8.3 (c), §3.8.6.1 MUST-37),
* `timeoutCloseOk_agreed_noProc` (RFC 9293 §§3.8.3, 3.8.4, 3.9.1.1),
* `keepAliveOk_agreed_noProc` (RFC 9293 §3.8.4),
* `userTimeoutOk_agreed_noProc` (RFC 9293 §3.10.8).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedRttPrefix
open TcpLayerTopHandshakeSynSentAgreedRttFns
open TcpLayerTopHandshakeSynSentAgreedRttStall

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedRttClose

variable {Message : Type} (a a' : Agreed)

/-- RFC 9293 §3.8.3 (b), (e): negative advice and the report once R1 is
reached, for any `Agreed` before a segment is processed. -/
theorem r1Ok_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : R1Ok cfg a tr) : R1Ok cfg a' tr := by
  unfold R1Ok at H ⊢
  simpa only [take_streamSend a a' h, take_reached a a' h, take_thresholds a a' h,
    take_probesAnswered a a' h, sameStall_noProc a a' h] using H

/-- RFC 9293 §3.8.3 (c): no transmission past R2, and the close when the
timer next expires, for any `Agreed` before a segment is processed. -/
theorem r2Ok_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : R2Ok cfg a tr) : R2Ok cfg a' tr := by
  unfold R2Ok at H ⊢
  simpa only [take_streamSend a a' h, take_sndState a a' h, take_thresholds a a' h,
    take_effectiveTransmissions a a' h, take_reached a a' h, take_probesAnswered a a' h,
    take_earliestOutstanding a a' h] using H

/-- RFC 9293 §§3.8.3, 3.8.4, 3.9.1.1: a timeout closes the connection only for
R2, the user timeout or keep-alives, for any `Agreed` before a segment is
processed. -/
theorem timeoutCloseOk_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : TimeoutCloseOk cfg a tr) : TimeoutCloseOk cfg a' tr := by
  unfold TimeoutCloseOk at H ⊢
  simpa only [take_probesAnswered a a' h, take_earliestOutstanding a a' h,
    take_thresholds a a' h, take_reached a a' h, take_awaitingSynAck a a' h,
    take_transmissions a a' h, take_stalledSince a a' h, take_keepAlivesUnanswered a a' h,
    take_lastKeepAliveTime a a' h, take_rtoAfter a a' h] using H

/-- RFC 9293 §3.8.4: keep-alives only when on, idle, and spaced by the RTO,
for any `Agreed` before a segment is processed. -/
theorem keepAliveOk_agreed_noProc (cfg : EndpointConfig) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : KeepAliveOk cfg a tr) : KeepAliveOk cfg a' tr := by
  unfold KeepAliveOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> first | trivial | simpa only [sndState_agreed_noProc a a' (proj r) h1,
    lastKeepAliveTime_noProc a a' h1, rtoAfter_noProc a a' cfg.rto h1] using H'

/-- RFC 9293 §3.10.8: the user timeout aborts the connection and reports it,
for any `Agreed` before a segment is processed. -/
theorem userTimeoutOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : UserTimeoutOk a tr) : UserTimeoutOk a' tr := by
  unfold UserTimeoutOk at H ⊢
  simpa only [take_userTimeoutExpiredAt a a' h] using H

end TcpLayerTopHandshakeSynSentAgreedRttClose
