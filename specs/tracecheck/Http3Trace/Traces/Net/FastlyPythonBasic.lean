import Http3Trace.Diagnose
import QuicTrace.Traces.Net.FastlyPythonBasic

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.FastlyPythonBasic.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.FastlyPythonBasic

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.FastlyPythonBasic.trace := by decide +kernel

end Http3Trace.Traces.Net.FastlyPythonBasic
