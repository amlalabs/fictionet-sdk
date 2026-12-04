import Lake
open Lake DSL

require core from "../../../base/core/verification"
require interfaceDatagrams from "../../datagrams/verification"

package interfaceDatagramsWithPorts where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceDatagramsWithPorts where
  srcDir := "generated"
