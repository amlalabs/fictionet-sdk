import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsLossBulk

/-! TCP verdicts for the LossBulk connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lossBulkSpeedCloudflareCom : Capture :=
  { net := .ipv4 172818434 2890006746
    clientPort := 50276
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossBulkSpeedCloudflareComPackets }

theorem lossBulkSpeedCloudflareCom_verdict : Conforms lossBulkSpeedCloudflareCom := by decide +kernel

def lossBulkCdnjsCloudflareCom : Capture :=
  { net := .ipv4 172818434 1745950734
    clientPort := 38490
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossBulkCdnjsCloudflareComPackets }

theorem lossBulkCdnjsCloudflareCom_verdict : Conforms lossBulkCdnjsCloudflareCom := by decide +kernel

def lossBulkCdnJsdelivrNet : Capture :=
  { net := .ipv4 172818434 2540028389
    clientPort := 33564
    serverPort := 443
    tap := .client
    packets := ofIpv4 lossBulkCdnJsdelivrNetPackets }

theorem lossBulkCdnJsdelivrNet_verdict : Conforms lossBulkCdnJsdelivrNet := by decide +kernel

def lossBulkDebDebianOrg : Capture :=
  { net := .ipv4 172818434 2540028548
    clientPort := 43998
    serverPort := 80
    tap := .client
    packets := ofIpv4 lossBulkDebDebianOrgPackets }

theorem lossBulkDebDebianOrg_verdict : Conforms lossBulkDebDebianOrg := by decide +kernel

end TcpTrace.Traces.Internet
