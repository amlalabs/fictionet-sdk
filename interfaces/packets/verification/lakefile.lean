import Lake
open Lake DSL

require core from "../../../base/core/verification"

package interfacePackets where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfacePackets where
  srcDir := "generated"
