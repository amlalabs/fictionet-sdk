import Http3Trace.Diagnose
import QuicTrace.Traces.Net.GoogleYoutubeResume

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.GoogleYoutubeResume.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.GoogleYoutubeResume

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.GoogleYoutubeResume.trace := by decide +kernel

end Http3Trace.Traces.Net.GoogleYoutubeResume
