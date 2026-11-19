import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsAbort

/-! IP verdicts for the Abort connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def abortDebianOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.abortDebianOrgPackets }

theorem abortDebianOrg_conforms : Conforms abortDebianOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
