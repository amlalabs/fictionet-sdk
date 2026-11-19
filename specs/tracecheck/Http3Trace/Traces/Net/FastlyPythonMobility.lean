import Http3Trace.Diagnose
import QuicTrace.Traces.Net.FastlyPythonMobility

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.FastlyPythonMobility.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.FastlyPythonMobility

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : ¬ Conforms QuicTrace.Traces.Net.FastlyPythonMobility.trace := by decide +kernel
theorem rejected : failures QuicTrace.Traces.Net.FastlyPythonMobility.trace = [Http3Trace.Failure.streamScope false 4] := by decide +kernel

end Http3Trace.Traces.Net.FastlyPythonMobility
