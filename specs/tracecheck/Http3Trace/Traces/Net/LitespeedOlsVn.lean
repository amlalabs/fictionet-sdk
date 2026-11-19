import Http3Trace.Diagnose
import QuicTrace.Traces.Net.LitespeedOlsVn

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.LitespeedOlsVn.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.LitespeedOlsVn

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.LitespeedOlsVn.trace := by decide +kernel

end Http3Trace.Traces.Net.LitespeedOlsVn
