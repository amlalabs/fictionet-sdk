import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsHalf

/-! IP verdicts for the Half connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def halfExampleCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.halfExampleComPackets }

theorem halfExampleCom_conforms : Conforms halfExampleCom :=
  conforms_of_problems (by decide +kernel)

def halfGnuOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.halfGnuOrgPackets }

theorem halfGnuOrg_conforms : Conforms halfGnuOrg :=
  conforms_of_problems (by decide +kernel)

def halfNginxOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.halfNginxOrgPackets }

theorem halfNginxOrg_conforms : Conforms halfNginxOrg :=
  conforms_of_problems (by decide +kernel)

def halfIanaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.halfIanaOrgPackets }

theorem halfIanaOrg_conforms : Conforms halfIanaOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
