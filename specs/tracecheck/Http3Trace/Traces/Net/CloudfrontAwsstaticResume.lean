import Http3Trace.Diagnose
import QuicTrace.Traces.Net.CloudfrontAwsstaticResume

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.CloudfrontAwsstaticResume.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.CloudfrontAwsstaticResume

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.CloudfrontAwsstaticResume.trace := by decide +kernel

end Http3Trace.Traces.Net.CloudfrontAwsstaticResume
