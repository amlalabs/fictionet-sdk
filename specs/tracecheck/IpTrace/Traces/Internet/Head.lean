import IpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsHead

/-! IP verdicts for the Head connections (tools/ip_to_lean.py). -/

namespace IpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def headExampleCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headExampleComPackets }

theorem headExampleCom_conforms : Conforms headExampleCom :=
  conforms_of_problems (by decide +kernel)

def headNeversslCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headNeversslComPackets }

theorem headNeversslCom_conforms : Conforms headNeversslCom :=
  conforms_of_problems (by decide +kernel)

def headGnuOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headGnuOrgPackets }

theorem headGnuOrg_conforms : Conforms headGnuOrg :=
  conforms_of_problems (by decide +kernel)

def headKernelOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headKernelOrgPackets }

theorem headKernelOrg_conforms : Conforms headKernelOrg :=
  conforms_of_problems (by decide +kernel)

def headDebianOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headDebianOrgPackets }

theorem headDebianOrg_conforms : Conforms headDebianOrg :=
  conforms_of_problems (by decide +kernel)

def headApacheOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headApacheOrgPackets }

theorem headApacheOrg_conforms : Conforms headApacheOrg :=
  conforms_of_problems (by decide +kernel)

def headPythonOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headPythonOrgPackets }

theorem headPythonOrg_conforms : Conforms headPythonOrg :=
  conforms_of_problems (by decide +kernel)

def headWikipediaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headWikipediaOrgPackets }

theorem headWikipediaOrg_conforms : Conforms headWikipediaOrg :=
  conforms_of_problems (by decide +kernel)

def headMozillaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headMozillaOrgPackets }

theorem headMozillaOrg_conforms : Conforms headMozillaOrg :=
  conforms_of_problems (by decide +kernel)

def headAmazonCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headAmazonComPackets }

theorem headAmazonCom_conforms : Conforms headAmazonCom :=
  conforms_of_problems (by decide +kernel)

def headMicrosoftCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headMicrosoftComPackets }

theorem headMicrosoftCom_conforms : Conforms headMicrosoftCom :=
  conforms_of_problems (by decide +kernel)

def headGithubCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headGithubComPackets }

theorem headGithubCom_conforms : Conforms headGithubCom :=
  conforms_of_problems (by decide +kernel)

def headYahooCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headYahooComPackets }

theorem headYahooCom_conforms : Conforms headYahooCom :=
  conforms_of_problems (by decide +kernel)

def headNginxOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headNginxOrgPackets }

theorem headNginxOrg_conforms : Conforms headNginxOrg :=
  conforms_of_problems (by decide +kernel)

def headOpenbsdOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headOpenbsdOrgPackets }

theorem headOpenbsdOrg_conforms : Conforms headOpenbsdOrg :=
  conforms_of_problems (by decide +kernel)

def headFreebsdOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headFreebsdOrgPackets }

theorem headFreebsdOrg_conforms : Conforms headFreebsdOrg :=
  conforms_of_problems (by decide +kernel)

def headArchlinuxOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headArchlinuxOrgPackets }

theorem headArchlinuxOrg_conforms : Conforms headArchlinuxOrg :=
  conforms_of_problems (by decide +kernel)

def headUbuntuCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headUbuntuComPackets }

theorem headUbuntuCom_conforms : Conforms headUbuntuCom :=
  conforms_of_problems (by decide +kernel)

def headFastlyCom : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headFastlyComPackets }

theorem headFastlyCom_conforms : Conforms headFastlyCom :=
  conforms_of_problems (by decide +kernel)

def headBbcCoUk : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headBbcCoUkPackets }

theorem headBbcCoUk_conforms : Conforms headBbcCoUk :=
  conforms_of_problems (by decide +kernel)

def headIanaOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headIanaOrgPackets }

theorem headIanaOrg_conforms : Conforms headIanaOrg :=
  conforms_of_problems (by decide +kernel)

def headIscOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headIscOrgPackets }

theorem headIscOrg_conforms : Conforms headIscOrg :=
  conforms_of_problems (by decide +kernel)

def headLwnNet : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headLwnNetPackets }

theorem headLwnNet_conforms : Conforms headLwnNet :=
  conforms_of_problems (by decide +kernel)

def headNlnetlabsNl : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headNlnetlabsNlPackets }

theorem headNlnetlabsNl_conforms : Conforms headNlnetlabsNl :=
  conforms_of_problems (by decide +kernel)

def headNetbsdOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headNetbsdOrgPackets }

theorem headNetbsdOrg_conforms : Conforms headNetbsdOrg :=
  conforms_of_problems (by decide +kernel)

def headPostgresqlOrg : Capture :=
  { host := 172818434
    broadcasts := [172818435, 172818432]
    packets := ofCaptured TcpTrace.Traces.Internet.headPostgresqlOrgPackets }

theorem headPostgresqlOrg_conforms : Conforms headPostgresqlOrg :=
  conforms_of_problems (by decide +kernel)

end IpTrace.Traces.Internet
