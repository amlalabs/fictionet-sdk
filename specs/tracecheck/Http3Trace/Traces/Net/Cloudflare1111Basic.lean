import Http3Trace.Diagnose
import QuicTrace.Traces.Net.Cloudflare1111Basic

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.Cloudflare1111Basic.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.Cloudflare1111Basic

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.Cloudflare1111Basic.trace := by decide +kernel

end Http3Trace.Traces.Net.Cloudflare1111Basic
