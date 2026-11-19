import Http3Trace.Diagnose
import QuicTrace.Traces.Net.Cloudflare1111Mobility

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.Cloudflare1111Mobility.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.Cloudflare1111Mobility

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : ¬ Conforms QuicTrace.Traces.Net.Cloudflare1111Mobility.trace := by decide +kernel
theorem rejected : failures QuicTrace.Traces.Net.Cloudflare1111Mobility.trace = [Http3Trace.Failure.streamScope false 4] := by decide +kernel

end Http3Trace.Traces.Net.Cloudflare1111Mobility
