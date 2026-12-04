import Lake
open Lake DSL

require core from "../../../base/core/verification"
require interfaceByteStream from "../../byte-stream/verification"
require interfaceDatagramsWithPorts from "../../datagrams-with-ports/verification"
require interfaceStreams from "../../streams/verification"

package interfaceSockets where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetInterfaceSockets where
  srcDir := "generated"
