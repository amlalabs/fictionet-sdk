import TcpLayerTopHandshakeSynSentAgreedRttStall

/-! # SYN-SENT `Agreed` independence: the RTT and RTO rules

Before the peer's SYN is processed (RFC 9293 §3.10.7.3), no received segment
of the log was processed (`NoProc (proj tr)`), and the RFC 6298 rules of the
endpoint log read the same for any two `Agreed` values:

* `rttClearOk_agreed_noProc` (RFC 6298 §5, clearing SRTT and RTTVAR),
* `retransmitTimingOk_agreed_noProc` (RFC 6298 §5, RFC 5681 §§3.2, 4.3,
  RFC 6675 §4),
* `timeoutResendOk_agreed_noProc` (RFC 2018 §5.1, RFC 6298 §5.4),
* `rttSamplesOk_agreed_noProc` (RFC 6298 §3, Karn's algorithm; RFC 7323 §4.1),
* `rttPerRttOk_agreed_noProc` (RFC 6298 §3, one measurement per RTT).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedRttPrefix
open TcpLayerTopHandshakeSynSentAgreedRttFns
open TcpLayerTopHandshakeSynSentAgreedRttStall

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedRttRules

variable {Message : Type} (a a' : Agreed)

theorem take_lossEpisode {tr : List (Entry Message)} (h : NoProc (proj tr)) (n : Nat) :
    lossEpisode a (tr.take n) = lossEpisode a' (tr.take n) :=
  lossEpisode_noProc a a' (noProc_take h n)

/-- RFC 6298 §5: clearing SRTT and RTTVAR "after backing off the timer
multiple times" reads the same RTO state for any `Agreed` before a segment is
processed. -/
theorem rttClearOk_agreed_noProc (p : RtoProfile) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : RttClearOk p a tr) : RttClearOk p a' tr := by
  unfold RttClearOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> first | trivial | simpa only [rtoAfter_noProc a a' p h1] using H'

/-- RFC 6298 §5: "a segment is never retransmitted too early", with the
exemptions of RFC 5681 §§3.2, 4.3 and RFC 6675 §4, for any `Agreed` before a
segment is processed. -/
theorem retransmitTimingOk_agreed_noProc (p : RtoProfile) {tr : List (Entry Message)}
    (h : NoProc (proj tr)) (H : RetransmitTimingOk p a tr) : RetransmitTimingOk p a' tr := by
  unfold RetransmitTimingOk at H ⊢
  intro pe hpe
  have H' := H pe hpe
  obtain ⟨r, e⟩ := pe
  have h1 : NoProc (proj r) := noProc_pe1 h hpe
  cases e <;> first | trivial | simpa only [fastRetransmit_noProc a a' h1,
    retransmits_noProc a a' h1, lossEpisode_noProc a a' h1, episodeRetransmitted_noProc a a' h1,
    sackIsLost_noProc a a' h1, sndState_agreed_noProc a a' (proj r) h1, dupAcks_noProc a a' h1,
    take_lossEpisode a a' h1, take_acksNew a a' h1, take_sndState a a' h1,
    lastSend_noProc a a' p h1, isProbe_noProc a a' h1, take_streamSend a a' h1] using H'

/-- RFC 2018 §5.1: after a timeout "the data sender MUST ignore prior SACK
information in determining which data to retransmit", for any `Agreed`
before a segment is processed. -/
theorem timeoutResendOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : TimeoutResendOk a tr) : TimeoutResendOk a' tr := by
  unfold TimeoutResendOk at H ⊢
  simpa only [take_earliestOutstanding a a' h, take_sndState a a' h, take_retransmits a a' h,
    take_streamSend a a' h] using H

/-- RFC 6298 §3: RTT samples by Karn's algorithm (or from timestamps, RFC
7323 §4.1), for any `Agreed` before a segment is processed. -/
theorem rttSamplesOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : RttSamplesOk a tr) : RttSamplesOk a' tr := by
  unfold RttSamplesOk at H ⊢
  simpa only [take_acksNew a a' h, take_streamSend a a' h, take_sndState a a' h,
    take_sndState_snoc a a' h, take_sentOnce a a' h, take_tsOkNow a a' h] using H

/-- RFC 6298 §3: "at least one RTT measurement per RTT", for any `Agreed`
before a segment is processed. -/
theorem rttPerRttOk_agreed_noProc {tr : List (Entry Message)} (h : NoProc (proj tr))
    (H : RttPerRttOk a tr) : RttPerRttOk a' tr := by
  unfold RttPerRttOk at H ⊢
  simpa only [take_streamSend a a' h, take_sndState a a' h, take_sentOnce a a' h,
    take_tsOkNow a a' h, take_retransmits a a' h] using H

end TcpLayerTopHandshakeSynSentAgreedRttRules
