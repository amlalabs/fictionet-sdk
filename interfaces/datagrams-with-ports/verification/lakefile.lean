import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require interfaceDatagrams from "../../datagrams/verification"

package interfaceDatagramsWithPorts where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceDatagramsWithPorts
