import Http3Trace.Diagnose
import QuicTrace.Traces.Net.AioquicRetryResume

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.AioquicRetryResume.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.AioquicRetryResume

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : ¬ Conforms QuicTrace.Traces.Net.AioquicRetryResume.trace := by decide +kernel
theorem rejected : failures QuicTrace.Traces.Net.AioquicRetryResume.trace = [Http3Trace.Failure.streamScope false 0] := by decide +kernel

end Http3Trace.Traces.Net.AioquicRetryResume
