import Http3Trace.Diagnose
import QuicTrace.Traces.Net.Http3IsResume

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.Http3IsResume.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.Http3IsResume

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.Http3IsResume.trace := by decide +kernel

end Http3Trace.Traces.Net.Http3IsResume
