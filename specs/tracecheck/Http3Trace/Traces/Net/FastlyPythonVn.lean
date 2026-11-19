import Http3Trace.Diagnose
import QuicTrace.Traces.Net.FastlyPythonVn

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.FastlyPythonVn.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.FastlyPythonVn

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.FastlyPythonVn.trace := by decide +kernel

end Http3Trace.Traces.Net.FastlyPythonVn
