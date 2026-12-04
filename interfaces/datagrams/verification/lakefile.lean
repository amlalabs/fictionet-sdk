import Lake
open Lake DSL

require core from "../../../base/core/verification"
require interfacePackets from "../../packets/verification"

package interfaceDatagrams where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceDatagrams where
  srcDir := "generated"
