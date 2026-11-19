import Http3Trace.Diagnose
import QuicTrace.Traces.Net.H2oExamp1eMobility

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.H2oExamp1eMobility.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.H2oExamp1eMobility

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.H2oExamp1eMobility.trace := by decide +kernel

end Http3Trace.Traces.Net.H2oExamp1eMobility
