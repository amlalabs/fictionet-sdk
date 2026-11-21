import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoUdp from "../../../protocols/udp/verification"
require protoUdpSpec from "../../../rfc/udp"
require addressesRoutesSpec from "../../../core/verification/address-spec"
require ipSpec from "../../ip/verification"
require interfaceDatagramsWithPorts from "../../../interfaces/datagrams-with-ports/verification"

package udpProofs where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib UdpEngineSpec

@[default_target] lean_lib FictionetEngineUdp

@[default_target] lean_lib UdpRefines

@[default_target] lean_lib PortHash

@[default_target] lean_lib Engine

@[default_target] lean_lib UdpInitial

@[default_target] lean_lib Outputs

@[default_target] lean_lib Commands

@[default_target] lean_lib Checksum

@[default_target] lean_lib IpSteps

@[default_target] lean_lib ChecksumSpec

@[default_target] lean_lib Send

@[default_target] lean_lib Receive

@[default_target] lean_lib Validate

@[default_target] lean_lib ProtoBridge

@[default_target] lean_lib UdpDerived

@[default_target] lean_lib UdpMachine

@[default_target] lean_lib UdpSatisfiable

@[default_target] lean_lib UdpSpecDone

@[default_target] lean_lib UdpIpBoundary

@[default_target] lean_lib UdpObligations

@[default_target] lean_lib UdpWork

@[default_target] lean_lib UdpRustWork

@[default_target] lean_lib UdpRank

@[default_target] lean_lib UdpBacking

@[default_target] lean_lib UdpLayer

@[default_target] lean_lib UdpLayerRefines

@[default_target] lean_lib UdpAnswers

@[default_target] lean_lib ReadWith
