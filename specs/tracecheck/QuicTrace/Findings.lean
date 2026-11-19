import QuicTrace.Traces.Local

namespace QuicTrace.Findings
open QuicTrace.Traces.Local

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- curl with ngtcp2 puts the CRYPTO frame at offset 17 before the one at
offset 0 in its first Initial. RFC 9000 sections 7.5, 12.4 and 17.2.2 set no
frame order inside a packet, and the spec's `ClientFirstInitialOk` (fixed after
this capture first failed it) accepts it: the capture now meets every check. -/
theorem curl_first_crypto_offset : failures curl = [] := by decide +kernel

theorem curl_first_initial : OpeningOk curl := by decide +kernel

end QuicTrace.Findings
