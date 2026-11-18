import QuicTrace.Traces.Local

namespace QuicTrace.Findings
open QuicTrace.Traces.Local

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem curl_first_crypto_offset : failures curl = [.firstInitial (some 17)] := by decide +kernel

theorem curl_first_initial : ¬ OpeningOk curl := by decide +kernel

end QuicTrace.Findings
