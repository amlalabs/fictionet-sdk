import Http3Trace.Diagnose
import QuicTrace.Traces.Net.CloudflareQuicBasic

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.CloudflareQuicBasic.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.CloudflareQuicBasic

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.CloudflareQuicBasic.trace := by decide +kernel

end Http3Trace.Traces.Net.CloudflareQuicBasic
