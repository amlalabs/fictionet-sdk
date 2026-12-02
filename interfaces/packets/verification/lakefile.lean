import Lake
open Lake DSL

require coreProofs from "../../../core/verification"

package interfacePackets where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetInterfacePackets
