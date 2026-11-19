import Http3Trace.Diagnose
import QuicTrace.Traces.Net.CloudflareDnsBasic

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.CloudflareDnsBasic.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.CloudflareDnsBasic

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.CloudflareDnsBasic.trace := by decide +kernel

end Http3Trace.Traces.Net.CloudflareDnsBasic
