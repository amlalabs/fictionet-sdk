import Http3Trace.Diagnose
import QuicTrace.Traces.Net.Ngtcp2RetryMobility

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.Ngtcp2RetryMobility.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.Ngtcp2RetryMobility

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : ¬ Conforms QuicTrace.Traces.Net.Ngtcp2RetryMobility.trace := by decide +kernel
theorem rejected : failures QuicTrace.Traces.Net.Ngtcp2RetryMobility.trace = [Http3Trace.Failure.streamFrames true 0, Http3Trace.Failure.streamFrames true 4] := by decide +kernel

end Http3Trace.Traces.Net.Ngtcp2RetryMobility
