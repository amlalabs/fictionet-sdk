import Lake
open Lake DSL

-- The Aeneas translation (`cargo xtask aeneas layer-tcp`).
require core from "../../../base/core/verification"
require layerTcpRfcForm from "rfc-form"
require codec from "../../../base/codec/verification"
require interfaceDatagrams from "../../../interfaces/datagrams/verification"
require interfaceStreams from "../../../interfaces/streams/verification"
require interfaceByteStream from "../../../interfaces/byte-stream/verification"
require protoTcp from "../../../protocols/tcp/verification"
require rfcTcp from "../../../rfc/tcp"
require rfcSockets from "../../../rfc/sockets"

package layerTcp where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The hand-written proofs: every module under `TcpLayer/` (a new file needs no
-- lakefile edit).
@[default_target]
lean_lib TcpLayer where
  globs := #[.submodules `TcpLayer]

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetLayerTcp where
  srcDir := "generated"
