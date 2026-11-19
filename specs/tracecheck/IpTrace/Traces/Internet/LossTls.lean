import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsLossTls

/-! IP verdicts for the LossTls connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lossTlsCloudflareCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossTlsCloudflareComPackets }

theorem lossTlsCloudflareCom_conforms : Conforms lossTlsCloudflareCom :=
  conforms_of_problems (by decide +kernel)

def lossTlsGoogleCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossTlsGoogleComPackets }

theorem lossTlsGoogleCom_conforms : Conforms lossTlsGoogleCom :=
  conforms_of_problems (by decide +kernel)

def lossTlsGithubCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossTlsGithubComPackets }

theorem lossTlsGithubCom_conforms : Conforms lossTlsGithubCom :=
  conforms_of_problems (by decide +kernel)

def lossTlsWikipediaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossTlsWikipediaOrgPackets }

theorem lossTlsWikipediaOrg_conforms : Conforms lossTlsWikipediaOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
