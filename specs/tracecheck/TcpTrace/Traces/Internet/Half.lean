import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsHalf

/-! TCP verdicts for the Half connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def halfExampleCom : Capture :=
  { net := .ipv4 172818434 1746147226
    clientPort := 58546
    serverPort := 80
    tap := .client
    packets := ofIpv4 halfExampleComPackets }

theorem halfExampleCom_verdict : Conforms halfExampleCom := by decide +kernel

def halfGnuOrg : Capture :=
  { net := .ipv4 172818434 3509828724
    clientPort := 45218
    serverPort := 80
    tap := .client
    packets := ofIpv4 halfGnuOrgPackets }

theorem halfGnuOrg_verdict : Conforms halfGnuOrg := by decide +kernel

def halfNginxOrg : Capture :=
  { net := .ipv4 172818434 59990982
    clientPort := 49790
    serverPort := 80
    tap := .client
    packets := ofIpv4 halfNginxOrgPackets }

theorem halfNginxOrg_verdict : Conforms halfNginxOrg := by decide +kernel

def halfIanaOrg : Capture :=
  { net := .ipv4 172818434 1746016488
    clientPort := 50204
    serverPort := 80
    tap := .client
    packets := ofIpv4 halfIanaOrgPackets }

theorem halfIanaOrg_verdict : Conforms halfIanaOrg := by decide +kernel

end TcpTrace.Traces.Internet
