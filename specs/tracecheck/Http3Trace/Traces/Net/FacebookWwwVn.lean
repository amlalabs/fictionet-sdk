import Http3Trace.Diagnose
import QuicTrace.Traces.Net.FacebookWwwVn

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.FacebookWwwVn.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.FacebookWwwVn

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.FacebookWwwVn.trace := by decide +kernel

end Http3Trace.Traces.Net.FacebookWwwVn
