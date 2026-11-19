import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsBulk

/-! IP verdicts for the Bulk connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bulkSpeedCloudflareCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.bulkSpeedCloudflareComPackets }

theorem bulkSpeedCloudflareCom_conforms : Conforms bulkSpeedCloudflareCom :=
  conforms_of_problems (by decide +kernel)

def bulkCdnjsCloudflareCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.bulkCdnjsCloudflareComPackets }

theorem bulkCdnjsCloudflareCom_conforms : Conforms bulkCdnjsCloudflareCom :=
  conforms_of_problems (by decide +kernel)

def bulkCdnJsdelivrNet : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.bulkCdnJsdelivrNetPackets }

theorem bulkCdnJsdelivrNet_conforms : Conforms bulkCdnJsdelivrNet :=
  conforms_of_problems (by decide +kernel)

def bulkDebDebianOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.bulkDebDebianOrgPackets }

theorem bulkDebDebianOrg_conforms : Conforms bulkDebDebianOrg :=
  conforms_of_problems (by decide +kernel)

def bulkFtpGnuOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.bulkFtpGnuOrgPackets }

theorem bulkFtpGnuOrg_conforms : Conforms bulkFtpGnuOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
