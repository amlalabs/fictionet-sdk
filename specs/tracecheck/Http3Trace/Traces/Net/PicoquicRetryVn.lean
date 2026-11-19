import Http3Trace.Diagnose
import QuicTrace.Traces.Net.PicoquicRetryVn

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.PicoquicRetryVn.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.PicoquicRetryVn

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.PicoquicRetryVn.trace := by decide +kernel

end Http3Trace.Traces.Net.PicoquicRetryVn
