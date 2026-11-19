import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsLossBulk

/-! IP verdicts for the LossBulk connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lossBulkSpeedCloudflareCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossBulkSpeedCloudflareComPackets }

theorem lossBulkSpeedCloudflareCom_conforms : Conforms lossBulkSpeedCloudflareCom :=
  conforms_of_problems (by decide +kernel)

def lossBulkCdnjsCloudflareCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossBulkCdnjsCloudflareComPackets }

theorem lossBulkCdnjsCloudflareCom_conforms : Conforms lossBulkCdnjsCloudflareCom :=
  conforms_of_problems (by decide +kernel)

def lossBulkCdnJsdelivrNet : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossBulkCdnJsdelivrNetPackets }

theorem lossBulkCdnJsdelivrNet_conforms : Conforms lossBulkCdnJsdelivrNet :=
  conforms_of_problems (by decide +kernel)

def lossBulkDebDebianOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossBulkDebDebianOrgPackets }

theorem lossBulkDebDebianOrg_conforms : Conforms lossBulkDebDebianOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
