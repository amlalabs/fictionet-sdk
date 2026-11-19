import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsAbort

/-! TCP verdicts for the Abort connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def abortDebianOrg : Capture :=
  { net := .ipv4 172818434 2149515326
    clientPort := 55358
    serverPort := 80
    tap := .client
    packets := ofIpv4 abortDebianOrgPackets }

theorem abortDebianOrg_verdict : ¬ Conforms abortDebianOrg := by decide +kernel

end TcpTrace.Traces.Internet
