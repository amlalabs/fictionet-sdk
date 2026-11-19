import TlsTrace.Traces.OpenSSL

namespace TlsTrace.Negative
open TlsTrace.Traces.OpenSSL

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def wrongRecordLength : List Record :=
  localOpenSSL.modify 0 fun r => { r with header := r.header.set 4 0 }

theorem wrong_record_length : ¬ Conforms wrongRecordLength := by decide +kernel
theorem wrong_record_length_clause : failures wrongRecordLength = [.recordShape 0] := by
  decide +kernel

def missingServerClose : List Record := localOpenSSL.eraseIdx 13

theorem missing_server_close : ¬ Conforms missingServerClose := by decide +kernel
theorem missing_server_close_clause : failures missingServerClose = [.missingCloseAlert true] := by
  decide +kernel

def missingServerCertificate : List Record := localOpenSSL.eraseIdx 4

theorem missing_server_certificate : ¬ Conforms missingServerCertificate := by decide +kernel
theorem missing_server_certificate_clause : failures missingServerCertificate =
    [.handshakeOrder 4 15] := by decide +kernel

end TlsTrace.Negative
