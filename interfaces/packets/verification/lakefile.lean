import Lake
open Lake DSL

require coreProofs from "../../../core/verification"

package interfacePackets where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfacePackets
