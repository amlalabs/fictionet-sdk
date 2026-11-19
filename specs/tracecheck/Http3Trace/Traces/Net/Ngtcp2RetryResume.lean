import Http3Trace.Diagnose
import QuicTrace.Traces.Net.Ngtcp2RetryResume

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.Ngtcp2RetryResume.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.Ngtcp2RetryResume

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : ¬ Conforms QuicTrace.Traces.Net.Ngtcp2RetryResume.trace := by decide +kernel
theorem rejected : failures QuicTrace.Traces.Net.Ngtcp2RetryResume.trace = [Http3Trace.Failure.streamScope false 0] := by decide +kernel

end Http3Trace.Traces.Net.Ngtcp2RetryResume
