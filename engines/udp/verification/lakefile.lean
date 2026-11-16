import Lake
open Lake DSL

require protoUdpSpec from "../../../protocols/udp/verification/spec"

package udpProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib UdpEngineSpec
