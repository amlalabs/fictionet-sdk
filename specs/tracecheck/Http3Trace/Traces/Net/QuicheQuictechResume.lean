import Http3Trace.Diagnose
import QuicTrace.Traces.Net.QuicheQuictechResume

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.QuicheQuictechResume.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.QuicheQuictechResume

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.QuicheQuictechResume.trace := by decide +kernel

end Http3Trace.Traces.Net.QuicheQuictechResume
