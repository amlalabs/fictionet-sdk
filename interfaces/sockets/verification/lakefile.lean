import Lake
open Lake DSL

require coreProofs from "../../../core/verification"
require interfaceByteStream from "../../byte-stream/verification"
require interfaceDatagramsWithPorts from "../../datagrams-with-ports/verification"
require interfaceStreams from "../../streams/verification"

package interfaceSockets where
  leanOptions := #[⟨`warningAsError, false⟩]

@[default_target] lean_lib FictionetInterfaceSockets
