import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsLossHead

/-! TCP verdicts for the LossHead connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lossHeadExampleCom : Capture :=
  { net := .ipv4 172818434 1746147226
    clientPort := 33004
    serverPort := 80
    tap := .client
    packets := ofIpv4 lossHeadExampleComPackets }

theorem lossHeadExampleCom_verdict : Conforms lossHeadExampleCom := by decide +kernel

def lossHeadGnuOrg : Capture :=
  { net := .ipv4 172818434 3509828724
    clientPort := 45444
    serverPort := 80
    tap := .client
    packets := ofIpv4 lossHeadGnuOrgPackets }

theorem lossHeadGnuOrg_verdict : Conforms lossHeadGnuOrg := by decide +kernel

def lossHeadKernelOrg : Capture :=
  { net := .ipv4 172818434 2540028215
    clientPort := 34112
    serverPort := 80
    tap := .client
    packets := ofIpv4 lossHeadKernelOrgPackets }

theorem lossHeadKernelOrg_verdict : Conforms lossHeadKernelOrg := by decide +kernel

def lossHeadDebianOrg : Capture :=
  { net := .ipv4 172818434 2362681032
    clientPort := 44998
    serverPort := 80
    tap := .client
    packets := ofIpv4 lossHeadDebianOrgPackets }

theorem lossHeadDebianOrg_verdict : Conforms lossHeadDebianOrg := by decide +kernel

def lossHeadApacheOrg : Capture :=
  { net := .ipv4 172818434 2539979396
    clientPort := 49476
    serverPort := 80
    tap := .client
    packets := ofIpv4 lossHeadApacheOrgPackets }

theorem lossHeadApacheOrg_verdict : Conforms lossHeadApacheOrg := by decide +kernel

end TcpTrace.Traces.Internet
