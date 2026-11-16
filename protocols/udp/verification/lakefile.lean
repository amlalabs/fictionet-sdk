import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoIp from "../../ip/verification"
require protoMptcp from "../../mptcp/verification"
require protoTcp from "../../tcp/verification"

package protoUdp where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoUdp
@[default_target] lean_lib LinkProofs
