import TlsTrace.Traces.OpenSSL

namespace TlsTrace.Findings
open TlsTrace.Traces.OpenSSL

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem example_com_compressed_certificate :
    failures exampleCom = [.unknownHandshake 3 25] := by decide +kernel

theorem google_missing_close_alert :
    failures google = [.missingCloseAlert true] := by decide +kernel

end TlsTrace.Findings
