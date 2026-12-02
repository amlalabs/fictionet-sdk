import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require interfacePackets from "../../packets/verification"

package interfaceDatagrams where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceDatagrams
