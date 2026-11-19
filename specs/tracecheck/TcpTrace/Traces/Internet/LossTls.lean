import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsLossTls

/-! TCP verdicts for the LossTls connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lossTlsCloudflareCom : Capture :=
  { net := .ipv4 172818434 1745910880
    clientPort := 56582
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossTlsCloudflareComPackets }

theorem lossTlsCloudflareCom_verdict : Conforms lossTlsCloudflareCom := by decide +kernel

def lossTlsGoogleCom : Capture :=
  { net := .ipv4 172818434 2398853239
    clientPort := 53428
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossTlsGoogleComPackets }

theorem lossTlsGoogleCom_verdict : Conforms lossTlsGoogleCom := by decide +kernel

def lossTlsGithubCom : Capture :=
  { net := .ipv4 172818434 2354213124
    clientPort := 57328
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossTlsGithubComPackets }

theorem lossTlsGithubCom_verdict : Conforms lossTlsGithubCom := by decide +kernel

def lossTlsWikipediaOrg : Capture :=
  { net := .ipv4 172818434 3494943456
    clientPort := 58650
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossTlsWikipediaOrgPackets }

theorem lossTlsWikipediaOrg_verdict : Conforms lossTlsWikipediaOrg := by decide +kernel

end TcpTrace.Traces.Internet
