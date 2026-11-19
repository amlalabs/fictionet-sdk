import Http3Trace.Diagnose
import QuicTrace.Traces.Net.NginxQuicVn

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.NginxQuicVn.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.NginxQuicVn

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.NginxQuicVn.trace := by decide +kernel

end Http3Trace.Traces.Net.NginxQuicVn
