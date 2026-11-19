import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsTls

/-! IP verdicts for the Tls connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def tlsCloudflareCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsCloudflareComPackets }

theorem tlsCloudflareCom_conforms : Conforms tlsCloudflareCom :=
  conforms_of_problems (by decide +kernel)

def tlsGoogleCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsGoogleComPackets }

theorem tlsGoogleCom_conforms : Conforms tlsGoogleCom :=
  conforms_of_problems (by decide +kernel)

def tlsGithubCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsGithubComPackets }

theorem tlsGithubCom_conforms : Conforms tlsGithubCom :=
  conforms_of_problems (by decide +kernel)

def tlsWikipediaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsWikipediaOrgPackets }

theorem tlsWikipediaOrg_conforms : Conforms tlsWikipediaOrg :=
  conforms_of_problems (by decide +kernel)

def tlsMozillaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsMozillaOrgPackets }

theorem tlsMozillaOrg_conforms : Conforms tlsMozillaOrg :=
  conforms_of_problems (by decide +kernel)

def tlsFastlyCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsFastlyComPackets }

theorem tlsFastlyCom_conforms : Conforms tlsFastlyCom :=
  conforms_of_problems (by decide +kernel)

def tlsPythonOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsPythonOrgPackets }

theorem tlsPythonOrg_conforms : Conforms tlsPythonOrg :=
  conforms_of_problems (by decide +kernel)

def tlsDebianOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsDebianOrgPackets }

theorem tlsDebianOrg_conforms : Conforms tlsDebianOrg :=
  conforms_of_problems (by decide +kernel)

def tlsLetsencryptOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsLetsencryptOrgPackets }

theorem tlsLetsencryptOrg_conforms : Conforms tlsLetsencryptOrg :=
  conforms_of_problems (by decide +kernel)

def tlsRustLangOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.tlsRustLangOrgPackets }

theorem tlsRustLangOrg_conforms : Conforms tlsRustLangOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
