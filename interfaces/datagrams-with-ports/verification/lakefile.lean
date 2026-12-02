import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require interfaceDatagrams from "../../datagrams/verification"

package interfaceDatagramsWithPorts where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetInterfaceDatagramsWithPorts
