import TcpTrace.Diagnose
import TcpTrace.Traces.Internet.PacketsHead

/-! TCP verdicts for the Head connections (tools/tcp_to_lean.py --internet). -/

namespace TcpTrace.Traces.Internet

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def headExampleCom : Capture :=
  { net := .ipv4 172818434 2890044403
    clientPort := 48326
    serverPort := 80
    tap := .client
    packets := ofIpv4 headExampleComPackets }

theorem headExampleCom_verdict : Conforms headExampleCom := by decide +kernel

def headNeversslCom : Capture :=
  { net := .ipv4 172818434 585071661
    clientPort := 58478
    serverPort := 80
    tap := .client
    packets := ofIpv4 headNeversslComPackets }

theorem headNeversslCom_verdict : Conforms headNeversslCom := by decide +kernel

def headGnuOrg : Capture :=
  { net := .ipv4 172818434 3509828724
    clientPort := 55070
    serverPort := 80
    tap := .client
    packets := ofIpv4 headGnuOrgPackets }

theorem headGnuOrg_verdict : Conforms headGnuOrg := by decide +kernel

def headKernelOrg : Capture :=
  { net := .ipv4 172818434 2540011831
    clientPort := 44370
    serverPort := 80
    tap := .client
    packets := ofIpv4 headKernelOrgPackets }

theorem headKernelOrg_verdict : Conforms headKernelOrg := by decide +kernel

def headDebianOrg : Capture :=
  { net := .ipv4 172818434 2362681032
    clientPort := 47162
    serverPort := 80
    tap := .client
    packets := ofIpv4 headDebianOrgPackets }

theorem headDebianOrg_verdict : Conforms headDebianOrg := by decide +kernel

def headApacheOrg : Capture :=
  { net := .ipv4 172818434 2539979396
    clientPort := 59372
    serverPort := 80
    tap := .client
    packets := ofIpv4 headApacheOrgPackets }

theorem headApacheOrg_verdict : Conforms headApacheOrg := by decide +kernel

def headPythonOrg : Capture :=
  { net := .ipv4 172818434 2539978975
    clientPort := 46092
    serverPort := 80
    tap := .client
    packets := ofIpv4 headPythonOrgPackets }

theorem headPythonOrg_verdict : Conforms headPythonOrg := by decide +kernel

def headWikipediaOrg : Capture :=
  { net := .ipv4 172818434 3494943456
    clientPort := 59946
    serverPort := 80
    tap := .client
    packets := ofIpv4 headWikipediaOrgPackets }

theorem headWikipediaOrg_verdict : Conforms headWikipediaOrg := by decide +kernel

def headMozillaOrg : Capture :=
  { net := .ipv4 172818434 2539995923
    clientPort := 60128
    serverPort := 80
    tap := .client
    packets := ofIpv4 headMozillaOrgPackets }

theorem headMozillaOrg_verdict : Conforms headMozillaOrg := by decide +kernel

def headAmazonCom : Capture :=
  { net := .ipv4 172818434 312484761
    clientPort := 55916
    serverPort := 80
    tap := .client
    packets := ofIpv4 headAmazonComPackets }

theorem headAmazonCom_verdict : Conforms headAmazonCom := by decide +kernel

def headMicrosoftCom : Capture :=
  { net := .ipv4 172818434 400475750
    clientPort := 35192
    serverPort := 80
    tap := .client
    packets := ofIpv4 headMicrosoftComPackets }

theorem headMicrosoftCom_verdict : Conforms headMicrosoftCom := by decide +kernel

def headGithubCom : Capture :=
  { net := .ipv4 172818434 2354213379
    clientPort := 52954
    serverPort := 80
    tap := .client
    packets := ofIpv4 headGithubComPackets }

theorem headGithubCom_verdict : Conforms headGithubCom := by decide +kernel

def headYahooCom : Capture :=
  { net := .ipv4 172818434 1167282748
    clientPort := 40932
    serverPort := 80
    tap := .client
    packets := ofIpv4 headYahooComPackets }

theorem headYahooCom_verdict : Conforms headYahooCom := by decide +kernel

def headNginxOrg : Capture :=
  { net := .ipv4 172818434 59260213
    clientPort := 53910
    serverPort := 80
    tap := .client
    packets := ofIpv4 headNginxOrgPackets }

theorem headNginxOrg_verdict : Conforms headNginxOrg := by decide +kernel

def headOpenbsdOrg : Capture :=
  { net := .ipv4 172818434 3350835792
    clientPort := 44814
    serverPort := 80
    tap := .client
    packets := ofIpv4 headOpenbsdOrgPackets }

theorem headOpenbsdOrg_verdict : Conforms headOpenbsdOrg := by decide +kernel

def headFreebsdOrg : Capture :=
  { net := .ipv4 172818434 1613711437
    clientPort := 51860
    serverPort := 80
    tap := .client
    packets := ofIpv4 headFreebsdOrgPackets }

theorem headFreebsdOrg_verdict : Conforms headFreebsdOrg := by decide +kernel

def headArchlinuxOrg : Capture :=
  { net := .ipv4 172818434 3514704719
    clientPort := 59922
    serverPort := 80
    tap := .client
    packets := ofIpv4 headArchlinuxOrgPackets }

theorem headArchlinuxOrg_verdict : Conforms headArchlinuxOrg := by decide +kernel

def headUbuntuCom : Capture :=
  { net := .ipv4 172818434 3112025629
    clientPort := 58146
    serverPort := 80
    tap := .client
    packets := ofIpv4 headUbuntuComPackets }

theorem headUbuntuCom_verdict : Conforms headUbuntuCom := by decide +kernel

def headFastlyCom : Capture :=
  { net := .ipv4 172818434 2540011833
    clientPort := 54462
    serverPort := 80
    tap := .client
    packets := ofIpv4 headFastlyComPackets }

theorem headFastlyCom_verdict : Conforms headFastlyCom := by decide +kernel

def headBbcCoUk : Capture :=
  { net := .ipv4 172818434 2540011601
    clientPort := 39020
    serverPort := 80
    tap := .client
    packets := ofIpv4 headBbcCoUkPackets }

theorem headBbcCoUk_verdict : Conforms headBbcCoUk := by decide +kernel

def headIanaOrg : Capture :=
  { net := .ipv4 172818434 1746016488
    clientPort := 54758
    serverPort := 80
    tap := .client
    packets := ofIpv4 headIanaOrgPackets }

theorem headIanaOrg_verdict : Conforms headIanaOrg := by decide +kernel

def headIscOrg : Capture :=
  { net := .ipv4 172818434 2539979562
    clientPort := 44192
    serverPort := 80
    tap := .client
    packets := ofIpv4 headIscOrgPackets }

theorem headIscOrg_verdict : Conforms headIscOrg := by decide +kernel

def headLwnNet : Capture :=
  { net := .ipv4 172818434 2919230529
    clientPort := 47268
    serverPort := 80
    tap := .client
    packets := ofIpv4 headLwnNetPackets }

theorem headLwnNet_verdict : Conforms headLwnNet := by decide +kernel

def headNlnetlabsNl : Capture :=
  { net := .ipv4 172818434 2156678250
    clientPort := 45290
    serverPort := 80
    tap := .client
    packets := ofIpv4 headNlnetlabsNlPackets }

theorem headNlnetlabsNl_verdict : Conforms headNlnetlabsNl := by decide +kernel

def headNetbsdOrg : Capture :=
  { net := .ipv4 172818434 2539979014
    clientPort := 45794
    serverPort := 80
    tap := .client
    packets := ofIpv4 headNetbsdOrgPackets }

theorem headNetbsdOrg_verdict : Conforms headNetbsdOrg := by decide +kernel

def headPostgresqlOrg : Capture :=
  { net := .ipv4 172818434 3653539122
    clientPort := 60682
    serverPort := 80
    tap := .client
    packets := ofIpv4 headPostgresqlOrgPackets }

theorem headPostgresqlOrg_verdict : Conforms headPostgresqlOrg := by decide +kernel

end TcpTrace.Traces.Internet
