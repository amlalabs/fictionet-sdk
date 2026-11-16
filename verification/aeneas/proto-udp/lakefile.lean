import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../core"
require codecProofs from "../codec"
require protoIp from "../proto-ip"
require protoMptcp from "../proto-mptcp"
require protoTcp from "../proto-tcp"

package protoUdp where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoUdp
@[default_target] lean_lib LinkProofs
