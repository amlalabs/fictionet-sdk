import Http3Trace.Diagnose
import QuicTrace.Traces.Net.GoogleYoutubeVn

/-! HTTP/3 over the QUIC capture `QuicTrace.Traces.Net.GoogleYoutubeVn.trace`; tools/http3_to_lean.py. -/

namespace Http3Trace.Traces.Net.GoogleYoutubeVn

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem verdict : Conforms QuicTrace.Traces.Net.GoogleYoutubeVn.trace := by decide +kernel

end Http3Trace.Traces.Net.GoogleYoutubeVn
