import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsTls

/-! TCP verdicts for the Tls connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def tlsCloudflareCom : Capture :=
  { net := .ipv4 172818434 1745910624
    clientPort := 44262
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsCloudflareComPackets }

theorem tlsCloudflareCom_verdict : Conforms tlsCloudflareCom := by decide +kernel

def tlsGoogleCom : Capture :=
  { net := .ipv4 172818434 2398853751
    clientPort := 46100
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsGoogleComPackets }

theorem tlsGoogleCom_verdict : Conforms tlsGoogleCom := by decide +kernel

def tlsGithubCom : Capture :=
  { net := .ipv4 172818434 2354212867
    clientPort := 53902
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsGithubComPackets }

theorem tlsGithubCom_verdict : Conforms tlsGithubCom := by decide +kernel

def tlsWikipediaOrg : Capture :=
  { net := .ipv4 172818434 3494943456
    clientPort := 44438
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsWikipediaOrgPackets }

theorem tlsWikipediaOrg_verdict : Conforms tlsWikipediaOrg := by decide +kernel

def tlsMozillaOrg : Capture :=
  { net := .ipv4 172818434 2539995923
    clientPort := 43870
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsMozillaOrgPackets }

theorem tlsMozillaOrg_verdict : Conforms tlsMozillaOrg := by decide +kernel

def tlsFastlyCom : Capture :=
  { net := .ipv4 172818434 2539979065
    clientPort := 45268
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsFastlyComPackets }

theorem tlsFastlyCom_verdict : Conforms tlsFastlyCom := by decide +kernel

def tlsPythonOrg : Capture :=
  { net := .ipv4 172818434 2539978975
    clientPort := 52820
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsPythonOrgPackets }

theorem tlsPythonOrg_verdict : Conforms tlsPythonOrg := by decide +kernel

def tlsDebianOrg : Capture :=
  { net := .ipv4 172818434 2149515326
    clientPort := 53144
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsDebianOrgPackets }

theorem tlsDebianOrg_verdict : Conforms tlsDebianOrg := by decide +kernel

def tlsLetsencryptOrg : Capture :=
  { net := .ipv4 172818434 315644061
    clientPort := 38922
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsLetsencryptOrgPackets }

theorem tlsLetsencryptOrg_verdict : Conforms tlsLetsencryptOrg := by decide +kernel

def tlsRustLangOrg : Capture :=
  { net := .ipv4 172818434 3116854937
    clientPort := 41030
    serverPort := 443
    tap := .client
    packets := ofIpv4 tlsRustLangOrgPackets }

theorem tlsRustLangOrg_verdict : Conforms tlsRustLangOrg := by decide +kernel

end TcpTrace.Traces.Internet
