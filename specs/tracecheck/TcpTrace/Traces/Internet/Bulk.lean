import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsBulk

/-! TCP verdicts for the Bulk connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bulkSpeedCloudflareCom : Capture :=
  { net := .ipv4 172818434 2728365276
    clientPort := 33000
    serverPort := 443
    tap := .client
    packets := ofIpv4 bulkSpeedCloudflareComPackets }

theorem bulkSpeedCloudflareCom_verdict : Conforms bulkSpeedCloudflareCom := by decide +kernel

def bulkCdnjsCloudflareCom : Capture :=
  { net := .ipv4 172818434 1745950990
    clientPort := 53836
    serverPort := 443
    tap := .client
    packets := ofIpv4 bulkCdnjsCloudflareComPackets }

theorem bulkCdnjsCloudflareCom_verdict : Conforms bulkCdnjsCloudflareCom := by decide +kernel

def bulkCdnJsdelivrNet : Capture :=
  { net := .ipv4 172818434 2540012005
    clientPort := 35422
    serverPort := 443
    tap := .client
    packets := ofIpv4 bulkCdnJsdelivrNetPackets }

theorem bulkCdnJsdelivrNet_verdict : Conforms bulkCdnJsdelivrNet := by decide +kernel

def bulkDebDebianOrg : Capture :=
  { net := .ipv4 172818434 2539979396
    clientPort := 40446
    serverPort := 80
    tap := .client
    packets := ofIpv4 bulkDebDebianOrgPackets }

theorem bulkDebDebianOrg_verdict : Conforms bulkDebDebianOrg := by decide +kernel

def bulkFtpGnuOrg : Capture :=
  { net := .ipv4 172818434 3509828628
    clientPort := 54276
    serverPort := 80
    tap := .client
    packets := ofIpv4 bulkFtpGnuOrgPackets }

theorem bulkFtpGnuOrg_verdict : Conforms bulkFtpGnuOrg := by decide +kernel

end TcpTrace.Traces.Internet
