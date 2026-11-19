import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsLossHead

/-! IP verdicts for the LossHead connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lossHeadExampleCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossHeadExampleComPackets }

theorem lossHeadExampleCom_conforms : Conforms lossHeadExampleCom :=
  conforms_of_problems (by decide +kernel)

def lossHeadGnuOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossHeadGnuOrgPackets }

theorem lossHeadGnuOrg_conforms : Conforms lossHeadGnuOrg :=
  conforms_of_problems (by decide +kernel)

def lossHeadKernelOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossHeadKernelOrgPackets }

theorem lossHeadKernelOrg_conforms : Conforms lossHeadKernelOrg :=
  conforms_of_problems (by decide +kernel)

def lossHeadDebianOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossHeadDebianOrgPackets }

theorem lossHeadDebianOrg_conforms : Conforms lossHeadDebianOrg :=
  conforms_of_problems (by decide +kernel)

def lossHeadApacheOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.lossHeadApacheOrgPackets }

theorem lossHeadApacheOrg_conforms : Conforms lossHeadApacheOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
