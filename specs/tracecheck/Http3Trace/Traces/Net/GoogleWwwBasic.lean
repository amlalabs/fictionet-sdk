import Http3Trace.Diagnose
import QuicTrace.Traces.Net.GoogleWwwBasic

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.GoogleWwwBasic.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.GoogleWwwBasic

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.GoogleWwwBasic.trace := by decide +kernel

end Http3Trace.Traces.Net.GoogleWwwBasic
